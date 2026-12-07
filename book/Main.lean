-- 한국어판의 저장소 링크와 배포용 메타데이터를 추가했다.
import VersoManual
import VersoServe.Static
import TPiL

open Verso.Genre Manual
open Verso Code External

open Verso.Output.Html in
def plausible := {{
    <script async src="https://plausible.io/js/pa-RTua_4FfKHhfAvAc3liZd.js"></script>
    <script>{{Verso.Output.Html.text false r#"
      window.plausible=window.plausible||function(){(plausible.q=plausible.q||[]).push(arguments)},plausible.init=plausible.init||function(i){plausible.o=i||{}};
      plausible.init()
    "#}}</script>
  }}

def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  extraFiles := [("static", "static")]
  extraFilesHtml := [("../LICENSE", "LICENSE.txt")]
  extraCss := Std.HashSet.ofList [
    r#"main .titlepage .authors > .author { display: block; }
       main .titlepage .authors > .author::after { content: none; }"#,
    "/static/theme.css",
    "/static/fonts/source-serif/source-serif-text.css",
    "/static/fonts/source-code-pro/source-code-pro.css",
    "/static/fonts/source-sans/source-sans-3.css",
    "/static/fonts/noto-sans-mono/noto-sans-mono.css"
  ]
  extraHead := #[plausible]
  logo := some "/static/lean_logo.svg"
  sourceLink := some "https://github.com/joonion/tp-lean-ko/tree/korean"
  issueLink := some "https://github.com/joonion/tp-lean-ko/issues"

private def siteUrl := "https://tp-lean-ko.joonion.com/"

/-- Adds the canonical URL to each generated page and collects the book pages for the sitemap. -/
private partial def addPageMetadata
    (dir : System.FilePath) (path : String) : IO (List String) := do
  let page := dir / "index.html"
  let url := siteUrl ++ path
  let mut urls := []
  if ← page.pathExists then
    let html ← IO.FS.readFile page
    let metadata :=
      s!"<link rel=\"canonical\" href=\"{url}\"><meta property=\"og:url\" content=\"{url}\">"
    IO.FS.writeFile page (html.replace "<head>" ("<head>" ++ metadata))
    if path != "find/" && path != "search/" then
      urls := [url]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      let childPath := path ++ VersoServe.percentEncode entry.fileName ++ "/"
      urls := (← addPageMetadata entry.path childPath) ++ urls
  return urls

private def publishMetadata : ExtraStep := fun mode renderConfig _ _ =>
  match mode with
  | .multi => do
    let output := renderConfig.destination / "html-multi"
    let urls ← addPageMetadata output ""
    let entries := urls.mergeSort (· ≤ ·) |>.map fun url => s!"  <url><loc>{url}</loc></url>"
    IO.FS.writeFile (output / "sitemap.xml") <|
      "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
      "<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n" ++
      String.intercalate "\n" entries ++ "\n</urlset>\n"
    IO.FS.writeFile (output / "robots.txt") s!"User-agent: *\nAllow: /\nSitemap: {siteUrl}sitemap.xml\n"
    IO.FS.writeFile (output / "404.html") (include_str "404.html")
  | .single => pure ()

def main := manualMain (%doc TPiL) (config := config) (extraSteps := [publishMetadata])
