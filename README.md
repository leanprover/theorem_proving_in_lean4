# Lean 4로 배우는 정리 증명

**Theorem Proving in Lean 4** — 한국어 번역판

이 프로젝트는 Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich가 집필하고 Lean 커뮤니티가 기여한 『Theorem Proving in Lean 4』의 한국어 번역 프로젝트이다.

한국어를 사용하는 독자들이 Lean 4로 정리를 형식화하고 증명하는 방법을 체계적으로 학습할 수 있도록 원서를 한국어로 번역하고 온라인 교재로 제공하는 것을 목적으로 한다.

## 원저작물

- 원저자 — Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich
- 기여 — Lean 커뮤니티
- [원서](https://lean-lang.org/theorem_proving_in_lean4/)
- [원본 저장소](https://github.com/leanprover/theorem_proving_in_lean4)

## 한국어 번역판

- 번역자 — [주니온 (@joonion)](https://github.com/joonion)
- [번역서](https://tp-lean-ko.joonion.com/)
- [단축 주소](https://joonion.com/tp-lean-ko)
- [번역본 저장소](https://github.com/joonion/tp-lean-ko)

## 저작권 및 라이선스

원서는 Apache License 2.0으로 공개되었다. 한국어 번역 본문도 같은 라이선스로 공개한다. [라이선스 전문](LICENSE)

이 프로젝트는 독립적으로 진행하는 비공식 한국어 번역 프로젝트이다.

## 로컬 빌드 및 미리보기

Lean 도구 모음, Python 3와 `jq`가 설치된 환경에서 저장소 루트의 스크립트를 실행한다.

```sh
./build.sh
./start-server.sh
```

빌드 결과는 `book/_out/html-multi`에 생성된다. 미리보기 서버가 출력한 주소를 브라우저에서 열면 책을 읽을 수 있다.

표지와 장별 검색 설명은 `book/Main.lean`에서 관리한다. `./build.sh`는 빌드 후 목차와 사이트맵을 대조하고 각 페이지의 검색·공유 메타데이터와 분석 태그를 검사한다. 방문 통계는 운영 호스트 `tp-lean-ko.joonion.com`에서만 공용 Google Tag Manager 컨테이너(`GTM-MLPJL5VL`)를 통해 수집하도록 설정했다.

## 번역 환경 및 생성형 AI 활용

이 온라인 교재는 Lean 4와 Verso를 활용하여 제작되었다. 한국어 번역에는 ChatGPT와 Codex를 활용하며, 번역자가 감수하였다.
