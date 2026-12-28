/* A single GitHub Pages fallback preserves bookmarks from the flat site. */
(() => {
  "use strict";
  const file = location.pathname.split("/").pop();
  const match = /^(api|progress|names)-([\w-]+(?:\.[\w-]+)*)\.html$/.exec(file);
  const directories = {api: "api", progress: "coverage", names: "names"};
  let target;
  if (match) target = directories[match[1]] + "/" + match[2].replaceAll(".", "/") + ".html";
  else if (file === "changes.html") target = "progress.html";
  else return;
  location.replace(target + location.search + location.hash);
})();
