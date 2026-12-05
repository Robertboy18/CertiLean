#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""The expected int of a certify row on the command line:

    expected.py <text>

The shell consumers of the certify table (audit/bridge/frontend/c5.sh, which states the row's
theorem at the int, and audit/bridge/frontend/tests/c5-wrong-row.sh) read the int of a row
through this script, so that the one signed-result policy is release.py's (`expected_int`,
`rocq_int`, `unsigned_word`): the canonical signed decimal in [-2^31, 2^31 - 1] that `certify
--bridge` prints (the signed 32-bit value of the entry's word, LeanCodegenCertify/Bridge.lean),
written `Integers.Int.repr (-1)` in Rocq at a negative value.

Output: `<the int in Rocq's syntax> <the unsigned word>` (`(-1) 4294967295`) and exit 0, or the
reason the int is refused and exit 1 (usage: exit 2).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from release import expected_int, rocq_int, unsigned_word  # noqa: E402


def main(argv):
    if len(argv) != 1:
        print("usage: expected.py <text>")
        return 2
    value, why = expected_int(argv[0])
    if why:
        print(why)
        return 1
    print(f"{rocq_int(value)} {unsigned_word(value)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
