-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual

import TPiL.Examples

open TPiL

open Verso.Genre Manual
open Verso Code External

#doc (Manual) "들어가며" =>
%%%
tag := "Intro"
file := "Introduction"
htmlSplit := .never
%%%

# 컴퓨터와 정리 증명
%%%
tag := "computers-and-theorem-proving"
%%%

*형식 검증*(formal verification)은 수학적으로 엄밀하게 표현한 주장이 성립함을 논리적·계산적 방법으로 확인하는 일이다. 이 주장은 일반적인 수학 정리일 수도 있고, 하드웨어나 소프트웨어, 네트워크 프로토콜, 기계 시스템이나 하이브리드 시스템이 각각의 *명세*(specification)를 만족한다는 주장일 수도 있다. 실제로 수학적 주장을 검증하는 일과 시스템의 정확성을 검증하는 일은 뚜렷이 구분되지 않는다. 형식 검증에서는 하드웨어와 소프트웨어 시스템을 수학적으로 기술해야 하므로, 시스템이 올바르게 동작한다는 주장을 확인하는 일은 정리 증명의 한 형태가 된다. 반대로 수학 정리의 증명에 긴 계산이 필요할 때는, 정리가 참임을 검증하려면 그 계산이 의도대로 이루어졌는지 확인해야 한다.

수학적 주장의 근거를 제시하는 가장 확실한 방법은 *증명*(proof)을 제시하는 것이다. 20세기 논리학의 발전에 힘입어, 전통적으로 쓰이는 증명 방법의 대부분, 어쩌면 전부를 여러 기초 체계 가운데 하나에서 소수의 *공리*(axiom)와 규칙으로 환원할 수 있음을 알게 되었다. 이렇게 환원하면 컴퓨터는 두 가지 방식으로 주장을 확인하는 데 도움을 줄 수 있다. 하나는 증명을 찾아내는 것이고, 다른 하나는 증명이라고 제시된 것이 올바른지 검증하는 것이다.

*자동 정리 증명*(automated theorem proving)은 증명을 ‘찾는’ 일에 초점을 맞춘다. *해소법 정리 증명기*(resolution theorem prover), *타블로 정리 증명기*(tableau theorem prover), 빠른 *충족 가능성 해결기*(satisfiability solver) 등을 사용하면 명제 논리와 일차 논리의 논리식이 타당한지 확인할 수 있다. 특정 언어나 영역을 대상으로 탐색 절차와 *결정 절차*(decision procedure)를 제공하는 시스템도 있다. 정수나 실수의 선형 또는 비선형 식을 다루는 시스템이 그 예다. SMT(*이론을 고려한 충족 가능성*(satisfiability modulo theories)) 같은 방식은 여러 영역에 적용할 수 있는 탐색 방법과 각 영역에 특화된 절차를 결합한다. *컴퓨터 대수 시스템*(computer algebra system)과 특수 목적 수학 소프트웨어 패키지를 사용하면 수학적 계산을 하거나, 수학적 상한과 하한을 구하거나, 수학적 대상을 찾을 수 있다. 계산도 증명으로 볼 수 있으며, 이러한 시스템 역시 수학적 주장이 성립함을 보이는 데 도움을 준다.

자동 추론 시스템은 더 많은 문제를 효율적으로 풀기 위해 종종 *건전성*(soundness) 보장을 포기한다. 이런 시스템에는 버그가 있을 수 있고, 시스템이 내놓은 결과가 정확하다고 보장하기도 어렵다. 한편 *대화형 정리 증명*(interactive theorem proving)은 ‘검증’에 초점을 맞춘다. 모든 주장을 적절한 공리 체계 안에서 증명해야 한다. 이는 엄격한 기준이다. 추론 규칙을 적용하거나 계산을 한 단계 진행할 때마다 앞서 확립한 정의와 정리를 근거로 정당화해야 하며, 그 근거는 기본 공리와 규칙까지 거슬러 올라갈 수 있어야 한다. 실제로 이런 시스템 대부분은 필요한 세부 사항을 모두 정교화한 *증명 객체*(proof object)를 제공한다. 이 객체는 다른 시스템으로 옮겨 독립적으로 검사할 수 있다. 이런 증명을 구성하려면 보통 사용자가 훨씬 많은 정보를 입력하고 시스템과 더 자주 상호작용해야 하지만, 그만큼 더 깊이 있고 복잡한 증명을 얻을 수 있다.

Lean 정리 증명기는 사용자와 상호작용하면서 세부 사항을 모두 명시한 *공리적 증명*(axiomatic proof)을 구성할 수 있는 체계 안에 자동화 도구와 방법을 결합한다. 이를 통해 대화형 정리 증명과 자동 정리 증명을 이어 주는 것이 Lean의 목표다. Lean은 수학적 추론과 복잡한 시스템에 관한 추론을 모두 지원하고, 두 영역에서 나온 주장을 검증하고자 한다.

Lean의 바탕이 되는 논리는 계산으로 해석할 수 있으며, Lean을 프로그래밍 언어로 볼 수도 있다. 구체적으로 Lean에서는 의미가 엄밀하게 정의된 프로그램을 작성하고, 그 프로그램이 계산하는 함수에 관해 추론할 수 있다. Lean은 *메타프로그래밍*(metaprogramming) 언어로도 쓸 수 있다. 즉, Lean 자체를 사용해 자동화 기능을 구현하고 Lean의 기능을 확장할 수 있다. 이런 측면은 무료 온라인 교재 [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)에서 설명한다. 이 책에서도 Lean의 계산과 관련된 측면을 다룬다.

# Lean 소개
%%%
tag := "about-lean"
%%%

Lean 프로젝트는 Leonardo de Moura가 2013년 Microsoft Research Redmond에서 시작했다. 지금도 이어지는 장기 프로젝트이며, 자동화의 잠재력은 상당 부분 시간을 두고 실현될 것이다. Lean은 허용 범위가 넓은 오픈 소스 라이선스인 [Apache 2.0 라이선스](https://github.com/leanprover/lean4/blob/master/LICENSE)로 공개되어 있다. 누구나 코드와 수학 라이브러리를 자유롭게 사용하고 확장할 수 있다.

컴퓨터에 Lean을 설치하려면 [빠른 시작 안내](https://lean-lang.org/install/)를 참고하자. Lean의 소스 코드와 빌드 방법은 [https://github.com/leanprover/lean4/](https://github.com/leanprover/lean4/)에서 확인할 수 있다.

이 교재는 Lean의 현재 버전인 Lean 4를 설명한다.

# 이 책에 대하여
%%%
tag := "about-this-book"
%%%

이 책에서는 Lean으로 증명을 작성하고 검증하는 법을 배운다. 여기에 필요한 배경 지식의 상당 부분은 Lean에만 해당하는 내용이 아니다. 먼저 Lean의 바탕이 되는 논리 체계인 *의존 타입 이론*(dependent type theory)의 한 형태를 배운다. 이 체계는 통상적인 수학 정리를 거의 모두 증명할 수 있을 만큼 강력하며, 그 증명을 자연스러운 방식으로 표현할 수 있다. 더 구체적으로 말하면 Lean의 바탕은 귀납적 타입을 갖춘 *구성 계산법*(Calculus of Constructions)의 한 형태다. Lean에서는 의존 타입 이론을 바탕으로 수학적 대상을 정의하고 수학적 주장을 표현할 수 있다. 같은 언어로 그 주장의 증명도 작성할 수 있다.

공리적 증명의 세부 사항을 모두 적으면 매우 복잡해진다. 그래서 정리 증명에서 중요한 과제는 그 세부 사항을 컴퓨터가 가능한 한 많이 채우게 하는 것이다. {ref "dependent-type-theory"}[의존 타입 이론]을 배우면서 이를 돕는 여러 방법을 살펴본다. 항을 *재작성*(rewriting)하거나 Lean의 자동화 기능으로 항과 식을 단순화하는 방법이 그 예다. *정교화*(elaboration)는 생략된 정보를 보충해 Lean이 검사할 수 있는 항을 만드는 과정이고, *타입 추론*(type inference)은 식과 문맥을 바탕으로 타입을 알아내는 과정이다. 이런 방법을 이용하면 대수적 추론을 유연하게 표현할 수 있다.

마지막으로 Lean과 상호작용하는 데 쓰는 언어와 복잡한 이론 및 데이터를 관리하는 방법 등 Lean 고유의 기능을 배운다.

책 곳곳에서 아래와 같은 Lean 코드 예제를 볼 수 있다.

```lean
theorem and_commutative (p q : Prop) : p ∧ q → q ∧ p :=
  fun hpq : p ∧ q =>
  have hp : p := And.left hpq
  have hq : q := And.right hpq
  show q ∧ p from And.intro hq hp
```

이 책의 모든 코드 예제 옆에는 “Copy to clipboard” 버튼이 있다. 이 버튼을 누르면 코드가 올바르게 컴파일되는 데 필요한 주변 문맥까지 함께 복사된다. 복사한 코드를 [VS Code](https://code.visualstudio.com/)에 붙여 넣고 수정해 보자. 코드를 입력하는 동안 Lean이 계속 결과를 검사하고 피드백을 보여 준다.

이어지는 장을 읽으면서 예제를 직접 실행하고 코드를 바꾸어 보기를 권한다. VS Code에서 “Lean 4: Docs: Show Documentation Resources” 명령을 실행한 뒤, 열린 탭에서 “Theorem Proving in Lean 4”를 선택하면 이 책을 열 수 있다.

# 감사의 말
%%%
tag := "acknowledgments"
%%%

이 교재는 GitHub에서 공개적으로 관리한다. 많은 분이 오류를 바로잡고 개선안을 제안하고 예제와 본문을 보태 주셨다.

Ulrik Buchholz, Kevin Buzzard, Mario Carneiro, Nathan Carter, Eduardo Cavazos, Amine Chaieb, Joe Corneli, William DeMeo, Marcus Klaas de Vries, Ben Dyer, Gabriel Ebner, Anthony Hart, Simon Hudon, Sean Leather, Assia Mahboubi, Gihan Marasingha, Patrick Massot, Christopher John Mazey, Sebastian Ullrich, Floris van Doorn, Daniel Velleman, Théo Zimmerman, Paul Chisholm, Chris Lovett, Siddhartha Gadgil의 기여에 감사드린다. 전체 기여자의 최신 목록은 [lean prover](https://github.com/leanprover/)와 [lean community](https://github.com/leanprover-community/)에서 확인할 수 있다.
