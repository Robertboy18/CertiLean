#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The import list of a Lean 4.35 .olean, its artifact manifest, Lean's module resolution and the
transitive import closure (used by evidence.py).

    python3 audit/bridge/certify/olean.py imports <file.olean>
    python3 audit/bridge/certify/olean.py manifest <file.olean>
    python3 audit/bridge/certify/olean.py closure <search path, `:`-separated> <module>...

`imports(path)` reads the `imports` field of the `ModuleData` that a .olean stores (Lean 4.35's
Environment.lean:109: `isModule`, then `imports : Array Import`, ...; Setup.lean:25: `Import` is
`module : Name` and three Bool flags), from the file's bytes: the header (`olean`, version 2, the
Lean version and githash, the base address at byte 80 and the root object at byte 88) and the
compacted object graph after it, each pointer an address relative to the base.  It follows only
the root constructor, the `Array Import`, each `Import` and its `Name` (`Name.str` cells and
strings; a `Name.num` or anything else is an error).  This list is the one Lean's `importModules`
follows when it loads the module, so it is the manifest of the module's dependencies: it is read
from the very bytes that evidence.py hashes, not from any program's printed output.

Names.  A `Name` is kept as its list of `Name.str` components, never as
Lean's dotted text (which is not reversible: `A.«B.C»` and `A.B.C` are different names).  The one
text form, in the logs and evidence blocks, is `encode`: each component's UTF-8 bytes, a byte
that is printable ASCII (0x21-0x7e) other than `%` and `.` as itself and every other byte as `%`
and two lowercase hex digits, the components joined by `.` (`A.«B.C»` is `A.B%2eC`; a name
without such bytes is its usual text).  `decode` is its inverse and refuses any text that is not
the encoding of a name (`%41` for `A`, a stray `%`, an empty component), so the text and the
components determine each other.  Paths are logged the same way by `encode_path` (`.` and `/`
kept).  The #eval of generate.py prints with the same rule.  Supported names: `check_name`
refuses (fails closed) a name with an empty component, a component `.` or `..`, or a component
containing `/` or NUL (Lean would resolve them to a path outside the module's own, or to the file
of another name), and olean.py refuses a `Name.num` component (Lean's modToFilePath panics on
it); every other name is supported.

`manifest(path)` is the artifact manifest of the module whose .olean is
`path`: every file that Lean 4.35's importModules reads for it, as lines `<part> <sha256>`.
importModulesCore (Environment.lean:2155) imports every module of the closure of a
non-`module` file at OLeanLevel.private (Import.lean:150, `processHeaderCore`), which sets
importAll, so it reads both the module data and the IR of every module (`needsData`, `needsIR`;
lean4export's `importModules imports {}` likewise, at the default level .private).  The data:
readModuleDataPartsOfMod (:2079) reads `<f>.olean` and, when its ModuleData.isModule (the scalar
byte after the root's five object fields), also `<f>.olean.server` and `<f>.olean.private`
(OLeanLevel.adjustFileName).  The IR: readIRPartsOfMod (:2094) reads `<f>.ir.sig` and `<f>.ir`
(FilePath.withExtension of the .olean) when `<f>.ir.sig` exists, and nothing otherwise.  So the
manifest is `.olean <sha256>`; then, when isModule, `.olean.server` and `.olean.private` (each
`<sha256>`, or `absent`: Lean fails to load the module); then `.ir.sig <sha256>` and `.ir
<sha256>` (or `.ir absent`), or the one line `.ir.sig absent` (an IR file created later changes
the manifest).  No other file of a module is read: the .ilean, .c, .hash and .trace files are
Lake's.  `digest(path)` is the sha256 of the manifest's lines (each ending in a newline), None
without a readable .olean; `present(path)` the files of the manifest that exist.

`resolve(search, module)` is Lean's `findOLean` (Lean/Util/Path.lean:61, `findWithExt`): the first
entry `p` of the search path where `p/<root>` is a directory or `p/<root>.olean` exists (`<root>`
the first component of the module name, `mod.getRoot.toString (escape := false)`), the file
`p/<c1>/.../<cn>.olean` of the components (`modToFilePath`, Path.lean:46: `go (str p h) = go p /
h`, then the extension; so `A.«B.C»` is `A/B.C.olean`; None when no entry has the root; the file
itself may not exist).  `module` is the encoded text; an unsupported name raises OleanError.
`search_path(lean_path, sysroot)` is the search path of `initSearchPath sysroot` (Path.lean:108):
the entries of LEAN_PATH (split at `:`, empty entries kept, as `SearchPath.parse`), then
`<sysroot>/lib/lean`.

`closure(search, roots, cache)` resolves each root and, through `imports`, every module it
imports, transitively (each module once, in the order of a depth-first post-order: a module after
its imports, as `importModules` adds them): [(module, path)], or raises OleanError on a module
that does not resolve, an unreadable .olean or an import cycle (`cache`, {real path: imports},
shared between calls).  An empty search path entry raises OleanError (Lean would resolve it
against the working directory).
"""
import hashlib
import os
import struct
import sys

HEADER = 96            # bytes before the object graph: magic .. githash, base, root
LEAN_ARRAY, LEAN_STRING = 246, 249
IS_MODULE = 8 + 5 * 8  # ModuleData.isModule: the scalar after the object header and five fields
NAME_SAFE = frozenset(range(0x21, 0x7f)) - {ord("%"), ord(".")}
PATH_SAFE = NAME_SAFE | {ord(".")}


class OleanError(Exception):
    pass


def name_of(data, base, ptr, path, depth=0):
    """The components of the `Name` object at address `ptr` (a list of strings)."""
    if ptr == 1:                       # lean_box(0): Name.anonymous
        return []
    if depth > 256:
        raise OleanError(f"{path}: a Name nested deeper than 256 components")
    off = obj(data, base, ptr, path)
    tag, other = data[off + 7], data[off + 6]
    if tag != 1 or other != 2:
        raise OleanError(f"{path}: an import name with a cell other than Name.str (tag {tag})")
    pre, s = struct.unpack_from("<QQ", data, off + 8)
    return name_of(data, base, pre, path, depth + 1) + [string_of(data, base, s, path)]


def obj(data, base, ptr, path):
    off = ptr - base
    if ptr & 7 or off < HEADER or off + 8 > len(data):
        raise OleanError(f"{path}: a pointer {ptr:#x} outside the file")
    return off


def string_of(data, base, ptr, path):
    off = obj(data, base, ptr, path)
    if data[off + 7] != LEAN_STRING:
        raise OleanError(f"{path}: a name component that is not a string")
    size = struct.unpack_from("<Q", data, off + 8)[0]
    if size < 1 or off + 32 + size > len(data) or data[off + 32 + size - 1] != 0:
        raise OleanError(f"{path}: a malformed string")
    return data[off + 32:off + 32 + size - 1].decode("utf-8")


def read(path):
    """(data, base, offset of the root object) of the .olean at `path`, its root a ModuleData."""
    try:
        with open(path, "rb") as fh:
            data = fh.read()
    except OSError as e:
        raise OleanError(f"{path}: {e.strerror}")
    if len(data) < HEADER or data[:5] != b"olean" or data[5] != 2:
        raise OleanError(f"{path}: not a version-2 .olean (Lean 4.35)")
    base, root = struct.unpack_from("<QQ", data, 80)
    off = obj(data, base, root, path)
    if data[off + 7] != 0 or data[off + 6] != 5 or off + IS_MODULE + 1 > len(data):
        raise OleanError(f"{path}: its root is not a ModuleData (5 object fields and isModule)")
    return data, base, off


def import_names(path):
    """The modules that the .olean at `path` imports, in its order: each a list of components."""
    data, base, off = read(path)
    arr = obj(data, base, struct.unpack_from("<Q", data, off + 8)[0], path)
    if data[arr + 7] != LEAN_ARRAY:
        raise OleanError(f"{path}: its ModuleData.imports is not an array")
    n = struct.unpack_from("<Q", data, arr + 8)[0]
    if arr + 24 + 8 * n > len(data):
        raise OleanError(f"{path}: its import array runs past the file")
    out = []
    for k in range(n):
        imp = obj(data, base, struct.unpack_from("<Q", data, arr + 24 + 8 * k)[0], path)
        if data[imp + 7] != 0 or data[imp + 6] != 1:
            raise OleanError(f"{path}: import {k} is not an Import (one object field)")
        parts = name_of(data, base, struct.unpack_from("<Q", data, imp + 8)[0], path)
        if not parts:
            raise OleanError(f"{path}: import {k} has the anonymous name")
        out.append(parts)
    return out


def imports(path):
    """The modules that the .olean at `path` imports, in its order (each `encode`d)."""
    return [encode(parts) for parts in import_names(path)]


def is_module(path):
    """ModuleData.isModule of the .olean at `path` (a `module` file: its data split in three parts)."""
    data, _, off = read(path)
    if data[off + IS_MODULE] not in (0, 1):
        raise OleanError(f"{path}: its ModuleData.isModule is not a Bool")
    return data[off + IS_MODULE] == 1


def stem(path):
    """The .olean path without its extension: FilePath.withExtension's base for `.ir` and `.ir.sig`."""
    if not path.endswith(".olean"):
        raise OleanError(f"{path}: not a .olean path")
    return path[:-len(".olean")]


def artifacts(path):
    """[(part, file)]: the files that importModules reads for the module whose .olean is `path`
    (raises OleanError on an unreadable .olean): .olean; .olean.server and .olean.private when
    isModule; .ir.sig, and .ir when .ir.sig exists."""
    out = [(".olean", path)]
    if is_module(path):
        out += [(".olean.server", path + ".server"), (".olean.private", path + ".private")]
    sig = stem(path) + ".ir.sig"
    out.append((".ir.sig", sig))
    if os.path.exists(sig):
        out.append((".ir", stem(path) + ".ir"))
    return out


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def manifest(path):
    """The artifact manifest of the module whose .olean is `path`: lines `<part> <sha256>` or
    `<part> absent` (raises OleanError without a readable .olean)."""
    if not os.path.exists(path):
        raise OleanError(f"{path}: no such file")
    return [f"{part} {sha256_file(f) if os.path.exists(f) else 'absent'}" for part, f in artifacts(path)]


def digest(path):
    """The sha256 of the manifest's lines, or None without a readable .olean."""
    try:
        lines = manifest(path)
    except OleanError:
        return None
    return hashlib.sha256("".join(ln + "\n" for ln in lines).encode()).hexdigest()


def describe(path):
    """The manifest's parts, as words (`.olean, .olean.server, .olean.private, .ir.sig, .ir` or
    `.olean, no IR`), or None without a readable .olean."""
    try:
        lines = manifest(path)
    except OleanError:
        return None
    have = [ln.split(" ")[0] for ln in lines if not ln.endswith(" absent")]
    lost = [ln.split(" ")[0] for ln in lines if ln.endswith(" absent")]
    return ", ".join(have) + ("" if ".ir.sig" in have else ", no IR") + \
        ("".join(f", {p} absent" for p in lost if p != ".ir.sig"))


def present(path):
    """The files of the manifest of `path` that exist ([] without a readable .olean)."""
    try:
        return [f for _, f in artifacts(path) if os.path.exists(f)]
    except OleanError:
        return [path] if os.path.exists(path) else []


def encode_bytes(text, safe):
    return "".join(chr(b) if b in safe else f"%{b:02x}" for b in text.encode("utf-8"))


def decode_bytes(text, safe, what):
    out, k = bytearray(), 0
    while k < len(text):
        c = text[k]
        if c == "%" and len(text) >= k + 3 and all(x in "0123456789abcdef" for x in text[k + 1:k + 3]):
            out.append(int(text[k + 1:k + 3], 16))
            k += 3
        elif ord(c) in safe:
            out.append(ord(c))
            k += 1
        else:
            raise OleanError(f"{text!r} is not an encoded {what} (the byte {c!r})")
    try:
        raw = out.decode("utf-8")
    except UnicodeDecodeError:
        raise OleanError(f"{text!r} is not an encoded {what} (not UTF-8)")
    if encode_bytes(raw, safe) != text:
        raise OleanError(f"{text!r} is not an encoded {what} (not in its one form)")
    return raw


def encode(parts):
    """The text form of a name (its list of components)."""
    return ".".join(encode_bytes(c, NAME_SAFE) for c in parts)


def decode(text):
    """The components of the name whose text form is `text` (raises OleanError otherwise)."""
    parts = [decode_bytes(e, NAME_SAFE, "name") for e in text.split(".")]
    if not parts or "" in parts:
        raise OleanError(f"{text!r} is not an encoded name (an empty component)")
    return parts


def encode_path(path):
    return encode_bytes(path, PATH_SAFE)


def decode_path(text):
    return decode_bytes(text, PATH_SAFE, "path")


def check_name(text):
    """None when the encoded name `text` is supported, else the reason it is refused."""
    try:
        parts = decode(text)
    except OleanError as e:
        return str(e)
    bad = [c for c in parts if c in (".", "..") or "/" in c or "\0" in c]
    if bad:
        return (f"the module name {text} has the component {bad[0]!r} (unsupported: a component `.`, `..` or with `/` "
                "or NUL resolves outside its own path)")
    return None


def lit(text):
    """The encoded name `text` as a Lean name literal without the backtick (lean4export's argument,
    Syntax.decodeNameLit): a component `[A-Za-z_][A-Za-z0-9_']*` as itself, any other as «c»."""
    out = []
    for c in decode(text):
        if c and (c[0].isascii() and (c[0].isalpha() or c[0] == "_")) and all(
                x.isascii() and (x.isalnum() or x in "_'") for x in c):
            out.append(c)
        elif "»" in c:
            raise OleanError(f"the module name {text} has a component with `»` (no Lean name literal)")
        else:
            out.append(f"«{c}»")
    return ".".join(out)


def parse_ident(text):
    """The components of a Lean identifier as written in an `import` line (`.`-separated, a
    component in «» taken verbatim)."""
    parts, cur, quoted = [], "", False
    for ch in text:
        if quoted:
            if ch == "»":
                quoted = False
            else:
                cur += ch
        elif ch == "«":
            quoted = True
        elif ch == ".":
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    return parts + [cur]


def split_imports(text):
    """The module names that the text after `import` on one line lists, as written: separated by
    whitespace outside «», a quoted component running to its matching `»` (`A.«B C» D` is
    the two names `A.«B C»` and `D`, not `A.«B`, `C»` and `D`). An unmatched `«` runs to the end
    of the text (the name is then in no closure, and the caller reports it)."""
    names, cur, quoted = [], "", False
    for ch in text:
        if quoted:
            cur += ch
            quoted = ch != "»"
        elif ch.isspace():
            if cur:
                names.append(cur)
            cur = ""
        else:
            cur += ch
            quoted = ch == "«"
    return names + ([cur] if cur else [])


def path_of(base, module, ext=".olean"):
    """modToFilePath: `base/<c1>/.../<cn>` and `ext`, of the encoded name `module`."""
    why = check_name(module)
    if why:
        raise OleanError(why)
    return os.path.join(base, *decode(module)) + ext


def name_of_path(rel):
    """The encoded name whose modToFilePath under a search path entry is `rel` (relative,
    `<c1>/.../<cn>.olean`), or None."""
    if not rel.endswith(".olean") or rel.startswith(".." + os.sep) or rel == "..":
        return None
    parts = rel[:-len(".olean")].split(os.sep)
    if "" in parts:
        return None
    text = encode(parts)
    return text if check_name(text) is None else None


def search_path(lean_path, sysroot):
    """The search path of `initSearchPath sysroot` with LEAN_PATH `lean_path` (None: unset)."""
    entries = lean_path.split(":") if lean_path is not None else []
    return entries + [os.path.join(sysroot, "lib", "lean")]


def resolve(search, module):
    """Lean's findOLean: the .olean path of the encoded name `module` over `search`, or None
    (OleanError on an unsupported name or an empty search path entry)."""
    why = check_name(module)
    if why:
        raise OleanError(why)
    top = decode(module)[0]
    for p in search:
        if not p:
            raise OleanError("an empty search path entry (refused: its resolution is relative to the working directory)")
        if os.path.isdir(os.path.join(p, top)) or os.path.exists(os.path.join(p, top) + ".olean"):
            return path_of(p, module)
    return None


def closure(search, roots, cache=None):
    """[(module, path)]: the roots and their transitive imports, resolved over `search`, each
    module after its imports; `cache` ({real path: imports}) is shared between calls."""
    cache = {} if cache is None else cache

    def imports_at(path):
        real = os.path.realpath(path)
        if real not in cache:
            cache[real] = imports(path)
        return cache[real]

    out, state = [], {}
    for r in roots:
        stack = [(r, None)]
        while stack:
            m, it = stack.pop()
            if it is None:
                if state.get(m) == "done":
                    continue
                if state.get(m) == "open":
                    raise OleanError(f"an import cycle through {m}")
                path = resolve(search, m)
                if path is None:
                    raise OleanError(f"the module {m} resolves in no search path entry")
                if not os.path.exists(path):
                    raise OleanError(f"the module {m} resolves to {path}, which does not exist")
                state[m] = "open"
                it = (path, iter(imports_at(path)))
            path, rest = it
            nxt = next(rest, None)
            if nxt is None:
                state[m] = "done"
                out.append((m, path))
                continue
            stack.append((m, it))
            if state.get(nxt) == "open":
                raise OleanError(f"an import cycle through {nxt}")
            if state.get(nxt) != "done":
                stack.append((nxt, None))
    return out


def main(argv):
    try:
        if len(argv) == 2 and argv[0] == "imports":
            print("\n".join(imports(argv[1])))
            return 0
        if len(argv) == 2 and argv[0] == "manifest":
            print("\n".join(manifest(argv[1])))
            print(f"digest {digest(argv[1])}")
            return 0
        if len(argv) >= 3 and argv[0] == "closure":
            for m, p in closure(argv[1].split(":"), argv[2:]):
                print(m, p)
            return 0
    except OleanError as e:
        print(f"olean: {e}")
        return 1
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
