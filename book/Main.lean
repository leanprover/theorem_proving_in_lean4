-- 한국어판의 저장소 링크와 배포용 메타데이터를 추가했다.
import VersoManual
import VersoServe.Static
import TPiL

open Verso.Genre Manual
open Verso Code External

private def analytics := html%{
  <script id="book-analytics">{Lean.Html.raw r#"
    if (location.hostname === "tp-lean-ko.joonion.com") {
      window.dataLayer = window.dataLayer || [];
      window.dataLayer.push({"gtm.start": Date.now(), event: "gtm.js"});
      const tag = document.createElement("script");
      tag.async = true;
      tag.src = "https://www.googletagmanager.com/gtm.js?id=GTM-MLPJL5VL";
      document.head.appendChild(tag);
    }
  "#}</script>
}

def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  extraFiles := [("static", "static")]
  extraFilesHtml := [("../LICENSE", "LICENSE.txt")]
  extraCss := Std.HashSet.ofList [
    r#"main .titlepage .authors > .author { display: block; }
       main .titlepage .authors > .author::after { content: none; }"#
  ]
  extraHead := #[analytics, html%{
    <link rel="stylesheet" href="static/theme.css"/>
    <link rel="stylesheet" href="static/typography.css"/>
  }]
  logo := some "/static/lean_logo.svg"
  sourceLink := some "https://github.com/joonion/tp-lean-ko/tree/korean"
  issueLink := some "https://github.com/joonion/tp-lean-ko/issues"

private def siteUrl := "https://tp-lean-ko.joonion.com/"

private def description : String → Option String
  | "" => some "『Theorem Proving in Lean 4』 한국어판. 의존 타입과 명제에서 귀납법과 택틱까지, Lean 4 예제로 정리를 쓰고 증명하는 방법을 배운다."
  | "Introduction" => some "컴퓨터가 수학 증명을 검사하는 원리를 살펴보고, 대화형 정리 증명기 Lean과 이 교재의 학습 방식을 알아본다."
  | "Dependent-Type-Theory" => some "Lean의 타입과 유니버스, 함수 추상화와 의존 함수 타입을 예제로 익히고, 항의 타입과 값을 확인한다."
  | "Propositions-and-Proofs" => some "명제를 타입으로, 증명을 항으로 표현한다. Lean에서 논리 연결사를 사용하고 구성적 논리와 고전 논리로 명제를 증명한다."
  | "Quantifiers-and-Equality" => some "전칭 양화사와 존재 양화사로 명제를 표현하고, 등식의 성질과 calc를 사용해 여러 단계의 계산을 하나의 증명으로 연결한다."
  | "Tactics" => some "Lean의 택틱 모드에서 목표와 가정을 읽고, 기본 택틱과 재작성, 단순화, 택틱 결합자를 사용해 증명을 구성한다."
  | "Interacting-with-Lean" => some "Lean의 메시지를 읽고 모듈을 불러온다. 섹션, 이름 공간, 표기법, 암시적 인수와 옵션으로 선언을 관리하는 방법을 익힌다."
  | "Inductive-Types" => some "생성자로 자연수와 자료 구조, 명제를 정의한다. Lean이 귀납적 타입과 귀납적 타입족에 제공하는 원리를 예제로 살펴본다."
  | "Induction-and-Recursion" => some "패턴 매칭으로 함수를 정의하고 귀납법으로 성질을 증명한다. 구조적 재귀, 정초 재귀, 상호 재귀의 쓰임을 비교한다."
  | "Structures-and-Records" => some "여러 필드를 하나의 구조체로 묶고 레코드 표기법으로 값을 만들고 수정한다. 구조체 상속으로 기존 필드를 재사용한다."
  | "Type-Classes" => some "타입 클래스와 인스턴스를 선언하고 Lean이 인스턴스를 추론하는 과정을 살펴본다. 수 리터럴, 결정가능한 명제와 강제 변환에 적용한다."
  | "The-Conversion-Tactic-Mode" => some "conv 모드에서 등식의 한쪽이나 항 내부의 특정 위치로 이동해 재작성한다. 패턴 매칭으로 바꿀 부분을 선택하는 방법을 익힌다."
  | "Axioms-and-Computation" => some "명제 외연성, 함수 외연성, 몫 타입과 선택 공리가 Lean의 증명과 계산에 어떤 영향을 주는지 살펴본다."
  | _ => none

private def writePageHead (page : System.FilePath) (metadata : Lean.Html)
    (titleSuffix : String := "") : IO Unit := do
  let html ← IO.FS.readFile page
  let [head, body] := html.splitOn "</head>"
    | throw <| IO.userError s!"Missing head in {page}"
  let head := head.replace "<html>" "<html lang=\"ko\">"
    |>.replace "</title>" ((Lean.Html.text titleSuffix).render ++ "</title>")
  IO.FS.writeFile page (head ++ metadata.render ++ "</head>" ++ body)

private def publishPage (output : System.FilePath) (slug title bookTitle : String) : IO String := do
  let some summary := description slug
    | throw <| IO.userError s!"Missing search description for {slug}"
  let url := siteUrl ++ (if slug.isEmpty then "" else VersoServe.percentEncode slug ++ "/")
  let suffix := if slug.isEmpty then "" else " | " ++ bookTitle
  writePageHead (output / slug / "index.html") (html%{
    <link rel="canonical" href={url}/>
    <meta name="description" content={summary}/>
    <meta property="og:url" content={url}/>
    <meta property="og:title" content={title ++ suffix}/>
    <meta property="og:description" content={summary}/>
    <meta property="og:site_name" content={bookTitle}/>
    <meta property="og:locale" content="ko_KR"/>
  }) suffix
  return url

private def publishMetadata : ExtraStep := fun mode renderConfig _ book => do
  match mode with
  | .multi => do
    let output := renderConfig.destination / "html-multi"
    let mut urls := [← publishPage output "" book.titleString book.titleString]
    for chapter in book.subParts do
      let some slug := chapter.metadata.bind (·.file)
        | throw <| IO.userError s!"Missing public chapter path for {chapter.titleString}"
      urls := (← publishPage output slug chapter.titleString book.titleString) :: urls
    for slug in ["find", "search"] do
      writePageHead (output / slug / "index.html") (html%{<meta name="robots" content="noindex"/>})
    let entries := urls.mergeSort (· ≤ ·) |>.map fun url => s!"  <url><loc>{url}</loc></url>"
    IO.FS.writeFile (output / "sitemap.xml") <|
      "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
      "<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n" ++
      String.intercalate "\n" entries ++ "\n</urlset>\n"
    IO.FS.writeFile (output / "robots.txt") s!"User-agent: *\nAllow: /\nSitemap: {siteUrl}sitemap.xml\n"
    IO.FS.writeFile (output / "404.html") (include_str "404.html")
  | .single => pure ()

def main := manualMain (%doc TPiL) (config := config) (extraSteps := [publishMetadata])
