-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre Manual
open TPiL



set_option pp.rawOnError true

#doc (Manual) "명제와 증명" =>
%%%
tag := "propositions-and-proofs"
file := "Propositions-and-Proofs"
htmlSplit := .never
%%%

지금까지 Lean에서 대상과 함수를 정의하는 몇 가지 방법을 살펴보았다. 이 장에서는 의존 타입 이론의 언어로 수학적 주장과 그 증명도 작성하는 법을 배우기 시작한다.

# 타입으로서의 명제
%%%
tag := "propositions-as-types"
%%%

의존 타입 이론으로 정의한 대상에 관한 주장을 증명하는 한 가지 방법은 정의에 쓰는 언어 위에 주장과 증명에 쓰는 언어를 따로 얹는 것이다. 하지만 언어를 여러 개 둘 이유는 없다. 의존 타입 이론은 유연하고 표현력이 뛰어나서, 같은 체계 안에서 주장과 증명도 표현할 수 있다.

예를 들어 *명제*(proposition)를 나타내는 새 타입 {lean}`Prop`을 도입하고, 기존 명제에서 새 명제를 만드는 생성자를 둘 수 있다.

```lean
def Implies (p q : Prop) : Prop := p → q
------
#check And     -- message: And (a b : Prop) : Prop

#check Or      -- message: Or (a b : Prop) : Prop

#check Not     -- message: Not (a : Prop) : Prop

#check Implies -- message: Implies (p q : Prop) : Prop

variable (p q r : Prop)

#check And p q                      -- message: p ∧ q : Prop

#check Or (And p q) r               -- message: p ∧ q ∨ r : Prop

#check Implies (And p q) (And q p)  -- message: Implies (p ∧ q) (q ∧ p) : Prop
```


```setup
variable (p : Prop)
structure Proof (p : Prop) : Type where
  proof : p
variable (t : p) (q r : Prop)
def Implies (p q : Prop) : Prop := p → q
universe u
variable (t1 t2 : p) {α : Type u} {β : Type v}
```

그다음 각 원소 {lean}`p : Prop`에 대해 {lean}`p`의 증명들을 모은 또 다른 타입 {lean}`Proof p`를 도입할 수 있다. ‘공리’는 이 타입의 상수가 된다.


```lean
def Implies (p q : Prop) : Prop := p → q
structure Proof (p : Prop) : Type where
  proof : p
------
#check Proof   -- message: Proof (p : Prop) : Type

axiom and_commut (p q : Prop) : Proof (Implies (And p q) (And q p))

variable (p q : Prop)

#check and_commut p q     -- message: and_commut p q : Proof (Implies (p ∧ q) (q ∧ p))
```



공리와 더불어 기존 증명에서 새 증명을 만드는 규칙도 필요하다. 예를 들어 여러 명제 논리의 증명 체계에는 *전건 긍정*(modus ponens) 규칙이 있다.

> {lean}`Implies p q`의 증명과 {lean}`p`의 증명이 주어지면 {lean}`q`의 증명을 얻는다.

이를 다음과 같이 표현할 수 있다.

```lean
def Implies (p q : Prop) : Prop := p → q
structure Proof (p : Prop) : Type where
  proof : p
------
axiom modus_ponens (p q : Prop) :
  Proof (Implies p q) → Proof p →
  Proof q
```

명제 논리의 *자연 연역*(natural deduction) 체계에서는 보통 다음 규칙도 쓴다.

> {lean}`p`를 가정해서 {lean}`q`를 증명했다고 하자. 그러면 그 가정을 해제하여 {lean}`Implies p q`의 증명을 얻을 수 있다.

이 규칙은 다음과 같이 표현할 수 있다.

```lean
def Implies (p q : Prop) : Prop := p → q
structure Proof (p : Prop) : Type where
  proof : p
------
axiom implies_intro (p q : Prop) :
  (Proof p → Proof q) → Proof (Implies p q)
```

이 접근법을 쓰면 주장과 증명을 구성할 방법이 생긴다. 식 {lean}`t`가 주장 {lean}`p`의 올바른 증명인지 판단하려면, {lean}`t`의 타입이 {lean}`Proof p`인지 확인하면 된다.

여기서 몇 가지를 단순화할 수 있다. 우선 {lean}`Proof p`를 {lean}`p` 자체와 동일시하면 {lean}`Proof`를 되풀이해 쓸 필요가 없다. 즉, {lean}`p : Prop`가 주어질 때마다 {lean}`p`를 타입으로, 구체적으로는 그 명제의 증명들의 타입으로 해석할 수 있다. 그러면 {lean}`t : p`는 {lean}`t`가 {lean}`p`의 증명이라는 주장으로 읽을 수 있다.

이렇게 동일시하면 *함의*(implication)의 규칙에 따라 {lean}`Implies p q`와 {lean}`p → q` 사이를 양방향으로 오갈 수 있다. 즉, 명제 {lean}`p`와 {lean}`q` 사이의 함의는 {lean}`p`의 임의의 원소를 {lean}`q`의 원소로 보내는 함수에 해당한다. 따라서 별도의 논리 연산자 {lean}`Implies`를 도입할 필요가 없다. 의존 타입 이론에서 함수 타입을 만드는 일반적인 표기 {lean}`p → q`를 함의로 쓸 수 있다.

구성 계산법이 이 방식을 따르므로 Lean도 이를 따른다. 자연 연역 증명 체계에서 함의의 규칙이 함수 추상화와 함수 적용의 규칙에 정확히 대응하는 것은 {deftech (key := "Curry-Howard isomorphism")}[*커리–하워드 동형*](Curry-Howard isomorphism)의 한 예다. 이를 {deftech (key := "propositions-as-types")}[*타입으로서의 명제*](propositions-as-types) 관점이라고도 한다. 실제로 {lean}`Prop`는 앞 장에서 설명한 타입 계층의 맨 아래인 {lean}`Sort 0`의 *구문 설탕*(syntactic sugar)이다. 또한 {lean}`Type u`는 {lean}`Sort (u+1)`의 구문 설탕이다. {lean}`Prop`에는 몇 가지 특별한 성질이 있지만, 다른 타입 유니버스와 마찬가지로 화살표로 타입을 만드는 연산에 대해 닫혀 있다. 즉, {lean}`p q : Prop`가 주어지면 {lean}`p → q : Prop`가 성립한다.

명제를 타입으로 보는 관점은 적어도 두 가지다. 논리와 수학을 구성적으로 보는 사람들 가운데는 이 방식이 명제의 의미를 충실히 표현한다고 보는 이들이 있다. 명제 {lean}`p`는 일종의 데이터 타입, 곧 무엇이 증명을 이루는 데이터인지 나타내는 명세다. 그러면 {lean}`p`의 증명은 그 타입의 대상 {lean}`t : p`다.

구성적 관점을 취하지 않는 사람은 이를 간단한 부호화 기법으로 볼 수 있다. 각 명제 {lean}`p`에 타입을 하나 대응시킨다. {lean}`p`가 거짓이면 이 타입은 비어 있고, {lean}`p`가 참이면 원소가 하나 있다. 그 원소를 {lit}`*`라고 하자. 후자의 경우 {lean}`p`에 대응하는 타입에 *원소가 있다*(inhabited)고 한다. 함수 적용과 추상화의 규칙을 이용하면 {lean}`Prop`의 어느 원소에 대응하는 타입에 원소가 있는지 손쉽게 추적할 수 있다. 원소 {lean}`t : p`를 구성할 수 있으면 {lean}`p`가 참임을 알 수 있다. {lean}`p`의 원소를 ‘{lean}`p`가 참이라는 사실’로 생각해도 된다. {lean}`p → q`의 증명은 ‘{lean}`p`가 참이라는 사실’에서 ‘{lean}`q`가 참이라는 사실’을 얻는다.

실제로 임의의 명제 {lean}`p : Prop`에 대해 Lean의 커널은 두 원소 {lean}`t1 t2 : p`를 항상 정의적으로 같은 것으로 취급한다. {lit}`(fun x => t) s`와 {lit}`t[s/x]`를 정의적으로 같은 것으로 취급하는 것과 비슷하다. 이 성질을 {deftech (key := "proof irrelevance")}[*증명 무관성*](proof irrelevance)이라고 하며, 앞 문단의 해석과도 들어맞는다. 의존 타입 이론의 언어에서 증명 {lean}`t : p`를 일반적인 대상으로 다룰 수 있지만, 증명이 담는 정보는 {lean}`p`가 참이라는 사실뿐이다.

{tech (key := "propositions-as-types")}[타입으로서의 명제]를 바라보는 이 두 관점에는 근본적인 차이가 있다. 구성적 관점에서 증명은 의존 타입 이론의 적절한 식이 _나타내는_ 추상적인 수학적 대상이다. 한편 앞에서 설명한 부호화 관점에서는 식 자체가 특별한 무언가를 나타내지는 않는다. 식을 작성하고 그 타입이 올바른지 검사할 수 있다는 사실이 해당 명제가 참임을 보장한다. 다시 말해 식 _자체_가 증명이다.

앞으로의 설명에서는 두 표현 방식을 번갈아 쓴다. 어떤 식이 명제의 증명을 ‘구성한다’, ‘만든다’, ‘반환한다’고 할 때도 있고, 그 식이 증명 ‘이다’라고 할 때도 있다. 컴퓨터과학자가 프로그램이 어떤 함수를 ‘계산한다’고 말하기도 하고, 프로그램 자체가 그 함수인 것처럼 말하기도 하면서 구문과 의미의 구별을 흐리는 것과 비슷하다.

어느 관점을 취하든, 수학적 주장을 의존 타입 이론의 언어로 형식화하려면 항 {lean}`p : Prop`를 제시해야 한다. 그 주장을 _증명하려면_ 항 {lean}`t : p`를 제시해야 한다. *증명 보조기*(proof assistant)인 Lean은 이런 항 {lean}`t`를 구성하도록 돕고, 항이 올바르게 구성되었으며 타입도 맞는지 검사한다.

# 명제를 타입으로 다루기
%%%
tag := "working-with-propositions-as-types"
%%%

{tech (key := "propositions-as-types")}[타입으로서의 명제] 관점에서는 {lit}`→`만 들어 있는 정리를 람다 추상화와 함수 적용으로 증명할 수 있다. Lean에서는 {kw}`theorem` 명령으로 새 정리를 도입한다.

```lean
set_option linter.unusedVariables false
---
variable {p : Prop}
variable {q : Prop}

theorem t1 : p → q → p := fun hp : p => fun hq : q => hp
```

이 증명을 타입이 {lean}`α → β → α`인 식 {lean}`fun x : α => fun y : β => x`와 비교해 보자. 여기서 {lean}`α`와 {lean}`β`는 데이터 타입이다. 이 식은 타입이 각각 {lean}`α`, {lean}`β`인 인수 {leanRef}`x`와 {leanRef}`y`를 받아 {leanRef}`x`를 반환하는 함수를 나타낸다. {lean}`t1`의 증명도 같은 형태다. 차이는 {lean}`p`와 {lean}`q`가 {lean}`Type`의 원소가 아니라 {lean}`Prop`의 원소라는 점이다. 직관적으로 보자면 {lean}`p → q → p`의 증명은 {lean}`p`와 {lean}`q`가 참이라고 가정하고, 첫 번째 가정에서 결론인 {lean}`p`가 참임을 곧바로 얻는다.

{kw}`theorem`은 사실상 {kw}`def` 명령의 한 형태다. 명제와 타입의 대응에 따라 정리 {lean}`p → q → p`를 증명하는 것은 그 명제에 대응하는 타입의 원소를 정의하는 것과 같다. 커널의 타입 검사기는 두 작업을 같은 방식으로 처리한다.

다만 실제 사용에서는 정의와 정리 사이에 몇 가지 차이가 있다. 보통 정리의 ‘정의’를 펼칠 필요는 없다. {tech (key := "proof irrelevance")}[증명 무관성]에 따라 한 정리의 두 증명은 언제나 정의적으로 같다. 정리의 증명을 마치면 대개 그 증명이 있다는 사실만으로 충분하다. 그래서 Lean은 증명을 *축약 불가능한*(irreducible) 것으로 표시하여, 파서(더 정확히는 정교화기)에 파일을 처리할 때 증명을 펼칠 필요가 보통 없다는 정보를 준다. 한 증명의 정확성을 판단하는 데 다른 증명의 세부 내용이 필요하지 않으므로, Lean은 일반적으로 여러 증명을 병렬로 처리하고 검사할 수 있다. 또한 정의의 본문에서 참조하는 {ref "variables-and-sections"}[섹션 변수]는 자동으로 매개변수에 추가되지만, 정리에서는 정리의 타입이 참조하는 변수만 추가된다. 정리를 증명하는 방식이 증명할 정리의 진술에 영향을 주어서는 안 되기 때문이다.

정의와 마찬가지로 {kw}`#print` 명령으로 정리의 증명을 볼 수 있다.

```lean
set_option linter.unusedVariables false
variable {p : Prop}
variable {q : Prop}
------
theorem t1 : p → q → p := fun hp : p => fun hq : q => hp

#print t1 -- message: theorem t1 : ∀ {p q : Prop}, p → q → p := fun {p q} hp hq => hp
```

람다 추상화의 {leanRef}`hp : p`와 {leanRef}`hq : q`는 {lean}`t1`의 증명에서 잠시 도입한 가정으로 볼 수 있다. Lean에서는 {kw}`show` 문으로 마지막 항 {leanRef}`hp`의 타입을 명시할 수도 있다.

```lean
set_option linter.unusedVariables false
variable {p : Prop}
variable {q : Prop}
------
theorem t1 : p → q → p :=
  fun hp : p =>
  fun hq : q =>
  show p from hp
```

이처럼 정보를 보태면 증명이 더 분명해지고, 증명을 작성할 때 오류를 발견하는 데도 도움이 된다. {kw}`show`는 타입을 명시하는 역할만 한다. 지금까지 본 여러 방식의 {leanRef}`t1`은 내부적으로 같은 항을 만든다.

일반적인 정의에서처럼 람다 추상화의 변수를 콜론 왼쪽으로 옮길 수 있다.

```lean
set_option linter.unusedVariables false
variable {p : Prop}
variable {q : Prop}
------
theorem t1 (hp : p) (hq : q) : p := hp

#print t1    -- message: theorem t1 : ∀ {p q : Prop}, p → q → p := fun {p q} hp hq => hp
```

함수를 적용하듯 정리 {leanRef}`t1`을 적용할 수 있다.

```lean
set_option linter.unusedVariables false
variable {p : Prop}
variable {q : Prop}
------
theorem t1 (hp : p) (hq : q) : p := hp

axiom hp : p

theorem t2 : q → p := t1 hp
```

{kw}`axiom` 선언은 주어진 타입의 원소가 존재한다고 가정하므로 논리적 무모순성을 해칠 수 있다. 예를 들어 이 선언으로 빈 타입 {lean}`False`에 원소가 있다고 가정할 수 있다.

```lean
axiom unsound : False
-- Everything follows from false
theorem ex : 1 = 0 :=
  False.elim unsound
```

:::setup
```
variable {p q : Prop} (hp : p) {t1 : p → q → p}
```
‘공리’ {lean}`hp : p`를 선언하는 것은 {lean}`p`가 참이며 {lean}`hp`가 그 증거라고 선언하는 것과 같다. 정리 {lean}`t1 : p → q → p`를 {lean}`p`가 참이라는 사실 {lean}`hp : p`에 적용하면 정리 {lean}`t1 hp : q → p`를 얻는다.

:::

정리 {leanRef}`t1`을 다음과 같이 쓸 수도 있음을 떠올려 보자.

```lean
set_option linter.unusedVariables false
------
theorem t1 {p q : Prop} (hp : p) (hq : q) : p := hp

#print t1
```

이제 {leanRef}`t1`의 타입은 {lean}`∀ {p q : Prop}, p → q → p`다. ‘임의의 두 명제 {lean}`p`{lit}` `{lean}`q`에 대해 {lean}`p → q → p`가 성립한다’라고 읽을 수 있다. 예를 들어 모든 매개변수를 콜론 오른쪽으로 옮길 수 있다.

```lean
set_option linter.unusedVariables false
------
theorem t1 : ∀ {p q : Prop}, p → q → p :=
  fun {p q : Prop} (hp : p) (hq : q) => hp
```

{lean}`p`와 {lean}`q`를 {ref "variables-and-sections"}[변수]로 선언해 두면 Lean이 이 변수들을 자동으로 일반화한다.

```lean
variable {p q : Prop}

theorem t1 : p → q → p := fun (hp : p) (hq : q) => hp
```

이처럼 {leanRef}`t1`을 일반화하면 여러 명제 쌍에 적용해 일반 정리의 서로 다른 사례를 얻을 수 있다.

```lean
set_option linter.unusedVariables false
------
theorem t1 (p q : Prop) (hp : p) (hq : q) : p := hp

variable (p q r s : Prop)

#check t1 p q                -- message: t1 p q : p → q → p
#check t1 r s                -- message: t1 r s : r → s → r
#check t1 (r → s) (s → r)    -- message: t1 (r → s) (s → r) : (r → s) → (s → r) → r → s

variable (h : r → s)

#check t1 (r → s) (s → r) h  -- message: t1 (r → s) (s → r) h : (s → r) → r → s
```

다시 {tech (key := "propositions-as-types")}[타입으로서의 명제]의 대응을 이용하면, 타입이 {leanRef}`r → s`인 변수 {leanRef}`h`를 {leanRef}`r → s`가 성립한다는 가정, 즉 전제로 볼 수 있다.

다른 예로 앞 장에서 살펴본 합성 함수를 생각해 보자. 이번에는 타입 대신 명제를 사용한다.

```lean
variable (p q r s : Prop)

theorem t2 (h₁ : q → r) (h₂ : p → q) : p → r :=
  fun h₃ : p =>
  show r from h₁ (h₂ h₃)
```

명제 논리의 정리로서 {leanRef}`t2`는 무엇을 말하는가?

이 예제에서처럼 가정의 이름에 유니코드 아래 첨자 숫자를 붙이면 편할 때가 많다. {kbd}`\0`, {kbd}`\1`, {kbd}`\2`, …로 입력할 수 있다.

# 명제 논리
%%%
tag := "propositional-logic"
%%%

Lean에는 표준 *논리 연산자*(logical connective)와 그 표기법이 정의되어 있다. 명제 논리의 연산자는 다음과 같이 쓴다.

:::table +header
*
 * ASCII
 * Unicode
 * 편집기 입력
 * 정의

*
 * {lean}`True`
 * {empty}[]
 * {empty}[]
 * {lean}`True`

*
 * {lean}`False`
 * {empty}[]
 * {empty}[]
 * {lean}`False`

*
 * {lean}`Not`
 * {lit}`¬`
 * {kbd}`\not`, {kbd}`\neg`
 * {lean}`Not`

*
 * {lit}`/\`
 * {lit}`∧`
 * {kbd}`\and`
 * {lean}`And`

*
 * {lit}`\/`
 * {lit}`∨`
 * {kbd}`\or`
 * {lean}`Or`

*
 * {lit}`->`
 * {lit}`→`
 * {kbd}`\to`, {kbd}`\r`, {kbd}`\imp`
 * {empty}[]

*
 * {lit}`<->`
 * {lit}`↔`
 * {kbd}`\iff`, {kbd}`\lr`
 * {lean}`Iff`

:::

이 연산자들은 모두 {lean}`Prop`에 속하는 값을 낸다.

```lean
variable (p q : Prop)

#check p → q → p ∧ q

#check ¬p → p ↔ False

#check p ∨ q → q ∨ p
```

:::setup
```
variable (p q r a b c d e : Prop)
```

연산자의 우선순위는 *단항 부정*(unary negation) {lit}`¬`이 가장 높고, 그다음으로 {lit}`∧`, {lit}`∨`, {lit}`→`, {lit}`↔` 순이다. 예를 들어 {lean}`a ∧ b → c ∨ d ∧ e`는 {lean}`(a ∧ b) → (c ∨ (d ∧ e))`를 뜻한다. {lit}`→`는 다른 이항 논리 연산자처럼 오른쪽부터 묶인다. 인수가 다른 {lean}`Type`에 속할 때와 마찬가지로 인수가 {lean}`Prop`에 속해도 이 규칙은 그대로다. 따라서 {lean}`p q r : Prop`가 주어지면 식 {lean}`p → q → r`은 ‘{lean}`p`이면 {lean}`q`일 때 {lean}`r`이다’라고 읽는다. 이것은 {lean}`p ∧ q → r`을 ‘커링한’ 형태다.

:::

앞 장에서 람다 추상화는 {lit}`→`의 *도입 규칙*(introduction rule)으로 볼 수 있음을 살펴보았다. 여기서는 함의를 ‘도입’하는, 즉 함의를 증명하는 방법이다. 함수 적용은 증명에서 함의를 ‘제거’하는, 즉 함의를 사용하는 방법을 보여 주는 *제거 규칙*(elimination rule)으로 볼 수 있다. 명제 논리의 나머지 연산자는 Lean 라이브러리에 정의되어 있으며 자동으로 불러온다. 연산자마다 표준 도입 규칙과 제거 규칙이 있다.

## 논리곱
%%%
tag := "conjunction"
%%%

:::setup
```
variable (p q : Prop) (h1 : p) (h2 : q)
```

식 {lean}`And.intro h1 h2`는 증명 {lean}`h1 : p`와 {lean}`h2 : q`로부터 {lean}`p ∧ q`의 증명을 만든다. 이때 {lean}`And.intro`를 보통 _논리곱 도입_ 규칙이라고 한다. 다음 예제에서는 {lean}`And.intro`를 써서 {lean}`p → q → p ∧ q`를 증명한다.

:::

```lean
variable (p q : Prop)

example (hp : p) (hq : q) : p ∧ q := And.intro hp hq

#check fun (hp : p) (hq : q) => And.intro hp hq
```

{kw}`example` 명령은 정리에 이름을 붙이거나 영구 문맥에 저장하지 않고 정리를 진술한다. 기본적으로 주어진 항이 명시된 타입을 갖는지만 검사한다. 예를 들기에 편리해서 앞으로 자주 사용한다.

:::setup
```
variable (p q : Prop) (h : p ∧ q)
```

식 {lean}`And.left h`는 증명 {lean}`h : p ∧ q`로부터 {lean}`p`의 증명을 만든다. 마찬가지로 {lean}`And.right h`는 {lean}`q`의 증명이다. 각각 왼쪽과 오른쪽 _논리곱 제거_ 규칙이라고 부른다.

:::

```lean
variable (p q : Prop)

example (h : p ∧ q) : p := And.left h
example (h : p ∧ q) : q := And.right h
```

이제 다음 증명 항으로 {lean}`p ∧ q → q ∧ p`를 증명할 수 있다.

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  And.intro (And.right h) (And.left h)
```

:::setup
```
variable (p q : Prop) (hp : p) (hq : q) (α β : Type) (a : α) (b : β)

```
논리곱의 도입과 제거는 데카르트 곱에서 쌍을 만들고 그 성분을 꺼내는 연산과 비슷하다. 차이점은 {lean}`hp : p`와 {lean}`hq : q`가 주어졌을 때 {lean}`And.intro hp hq`의 타입은 {lean}`p ∧ q : Prop`인 반면, {lean}`a : α`와 {lean}`b : β`가 주어졌을 때 {lean}`Prod.mk a b`의 타입은 {lean}`α × β : Type`이라는 점이다. {lean}`Prod`에는 {lean}`Prop`의 원소를 사용할 수 없고, {lean}`And`에는 {lean}`Type`의 원소를 사용할 수 없다. {lit}`∧`과 {lit}`×`의 유사성은 {tech (key := "Curry-Howard isomorphism")}[커리–하워드 동형]의 또 다른 예다. 다만 Lean은 함의와 함수 타입을 만드는 연산의 경우와 달리 {lit}`∧`과 {lit}`×`를 별개로 다룬다. 이 유사성에 따라 방금 만든 증명은 쌍의 두 원소를 맞바꾸는 함수와 비슷하다.

{ref "structures-and-records"}[구조체와 레코드] 장에서는 Lean의 어떤 타입이 *구조체*(structure)인지 살펴본다. 구조체는 알맞은 인수들을 받아 타입의 원소를 만드는 표준 *생성자*(constructor) 하나로 정의한 타입이다. 임의의 {lean}`p q : Prop`에 대해 {lean}`p ∧ q`가 그 예다. 이 타입의 원소를 만드는 표준 방법은 {lean}`And.intro`를 적절한 인수인 {lean}`hp : p`와 {lean}`hq : q`에 적용하는 것이다. 이처럼 대상 타입이 귀납적 타입이고 문맥에서 그 타입을 추론할 수 있으면 Lean에서는 *익명 생성자 표기법*(anonymous constructor notation) {lit}`⟨arg1, arg2, ...⟩`을 쓸 수 있다. 특히 {lean}`And.intro hp hq`를 {lean (type := "p ∧ q")}`⟨hp, hq⟩`로 쓸 수 있는 경우가 많다.

:::

```lean
variable (p q : Prop)
variable (hp : p) (hq : q)

#check (⟨hp, hq⟩ : p ∧ q)
```

이 꺾쇠괄호는 각각 {kbd}`\<`와 {kbd}`\>`로 입력한다.

:::setup
```
inductive Foo where | mk
inductive Bar where | mk : Foo → Bar
variable (e : Foo)
def Foo.bar (x : Foo) : Bar := .mk x
```

Lean에는 또 다른 유용한 구문이 있다. 귀납적 타입 {lean}`Foo`의 식 {lean}`e`가 주어지면, {lean}`e.bar`는 {lean}`Foo.bar e`를 줄여 쓴 것이다. 그 타입에는 인수가 적용되어 있을 수도 있다. 이 표기를 사용하면 이름 공간을 열지 않고도 함수에 접근할 수 있다. 예를 들어 다음 두 식은 같은 뜻이다.

:::

```lean
variable (xs : List Nat)

#check List.length xs

#check xs.length
```

:::setup
```
variable (p q : Prop) (h : p ∧ q)
```


따라서 {lean}`h : p ∧ q`가 주어졌을 때 {lean}`And.left h`는 {lean}`h.left`로, {lean}`And.right h`는 {lean}`h.right`로 쓸 수 있다. 그러므로 위의 증명 예제를 다음처럼 간편하게 다시 쓸 수 있다.

:::


```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  ⟨h.right, h.left⟩
```

간결하게 쓰려다 뜻이 흐려질 수 있다. 이처럼 정보를 생략하면 증명을 읽기가 더 어려워지는 경우도 있다. 위와 같이 구성이 단순하고 {leanRef}`h`의 타입과 목표가 뚜렷한 경우에는 간결하면서도 읽기 좋은 표기다.

논리곱 같은 구성을 여러 번 중첩하는 일은 흔하다. Lean에서는 오른쪽부터 묶이는 중첩 생성자를 평평하게 펼쳐 적을 수도 있다. 따라서 다음 두 증명은 서로 동등하다.

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p ∧ q :=
  ⟨h.right, ⟨h.left, h.right⟩⟩

example (h : p ∧ q) : q ∧ p ∧ q :=
  ⟨h.right, h.left, h.right⟩
```

이 표기 역시 유용한 경우가 많다.

## 논리합
%%%
tag := "disjunction"
%%%

:::setup
```
variable (p q : Prop) (hp : p) (hq : q)
```


식 {lean}`Or.intro_left q hp`는 증명 {lean}`hp : p`로부터 {lean}`p ∨ q`의 증명을 만든다. 마찬가지로 {lean}`Or.intro_right p hq`는 증명 {lean}`hq : q`로부터 {lean}`p ∨ q`의 증명을 만든다. 각각 왼쪽과 오른쪽 _논리합 도입_ 규칙이다.
:::

```lean
variable (p q : Prop)
example (hp : p) : p ∨ q := Or.intro_left q hp
example (hq : q) : p ∨ q := Or.intro_right p hq
```

:::setup
```
variable (p q r : Prop) (hpq : p ∨ q) (hpr : p → r) (hqr : q → r)
```

_논리합 제거_ 규칙은 조금 더 복잡하다. {lean}`p`에서도 {lean}`r`이 따라오고 {lean}`q`에서도 {lean}`r`이 따라옴을 각각 보이면 {lean}`p ∨ q`로부터 {lean}`r`을 증명할 수 있다. 즉, 경우를 나누어 증명하는 것이다. 식 {lean}`Or.elim hpq hpr hqr`에서 {lean}`Or.elim`은 인수 {lean}`hpq : p ∨ q`, {lean}`hpr : p → r`, {lean}`hqr : q → r`를 받아 {lean}`r`의 증명을 만든다. 다음 예제에서는 {lean}`Or.elim`을 써서 {lean}`p ∨ q → q ∨ p`를 증명한다.
:::

```lean
variable (p q r : Prop)

example (h : p ∨ q) : q ∨ p :=
  Or.elim h
    (fun hp : p =>
      show q ∨ p from Or.intro_right q hp)
    (fun hq : q =>
      show q ∨ p from Or.intro_left p hq)
```

대부분 Lean은 {lean}`Or.intro_right`와 {lean}`Or.intro_left`의 첫 인수를 자동으로 추론할 수 있다. 그래서 Lean은 {lean}`Or.intro_right _`와 {lean}`Or.intro_left _`를 줄여 쓴 것으로 볼 수 있는 {lean}`Or.inr`와 {lean}`Or.inl`을 제공한다. 따라서 위의 증명 항을 더 간결하게 쓸 수 있다.

```lean
variable (p q r : Prop)

example (h : p ∨ q) : q ∨ p :=
  Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)
```

식 전체에 충분한 정보가 있으므로 Lean은 {leanRef}`hp`와 {leanRef}`hq`의 타입도 추론할 수 있다. 다만 앞의 긴 증명처럼 타입을 명시하면 증명을 더 쉽게 읽을 수 있고 오류를 찾아 수정하기도 쉽다.

:::setup
```
variable (h : p ∨ q)
```

{lean}`Or`에는 생성자가 두 개 있으므로 익명 생성자 표기법을 쓸 수 없다. 그래도 {lean}`Or.elim h`를 {lean}`h.elim`으로 쓸 수 있다.
:::

```lean
variable (p q r : Prop)

example (h : p ∨ q) : q ∨ p :=
  h.elim (fun hp => Or.inr hp) (fun hq => Or.inl hq)
```

이렇게 줄여 쓰면 더 읽기 쉬워지는지 판단해서 사용하자.

## 부정과 거짓
%%%
tag := "negation-and-falsity"
%%%

:::setup
```
variable (p q : Prop) (hnp : ¬ p) (hp : p)
```

*부정*(negation) {lean}`¬p`는 실제로 {lean}`p → False`로 정의되어 있다. 따라서 {lean}`p`에서 모순을 이끌어 내면 {lean}`¬p`를 얻는다. 마찬가지로 식 {lean}`hnp hp`는 {lean}`hp : p`와 {lean}`hnp : ¬p`로부터 {lean}`False`의 증명을 만든다. 다음 예제에서는 두 규칙을 모두 써서 {lean}`(p → q) → ¬q → ¬p`를 증명한다. 기호 {lit}`¬`는 {kbd}`\not`이나 {kbd}`\neg`을 입력해 얻는다.

:::

```lean
variable (p q : Prop)

example (hpq : p → q) (hnq : ¬q) : ¬p :=
  fun hp : p =>
  show False from hnq (hpq hp)
```

논리 연산자 {lean}`False`의 제거 규칙은 {lean}`False.elim` 하나다. 이 규칙은 모순에서 무엇이든 이끌어 낼 수 있음을 나타낸다. 이를 _ex falso_(_ex falso sequitur quodlibet_의 줄임말) 또는 *폭발 원리*(principle of explosion)라고도 한다.

```lean
variable (p q : Prop)

example (hp : p) (hnp : ¬p) : q := False.elim (hnp hp)
```

거짓에서 이끌어 낸 임의의 명제 {lean}`q`는 {lean}`False.elim`의 암시적 인수이므로 자동으로 추론한다. 서로 모순되는 가정에서 임의의 명제를 이끌어 내는 방식은 매우 흔하며, {lean}`absurd`로도 표현할 수 있다.

```lean
variable (p q : Prop)

example (hp : p) (hnp : ¬p) : q := absurd hp hnp
```

예를 들어 다음은 {lean}`¬p → q → (q → p) → r`의 증명이다.

```lean
variable (p q r : Prop)

example (hnp : ¬p) (hq : q) (hqp : q → p) : r :=
  absurd (hqp hq) hnp
```

덧붙이면, {lean}`False`에 제거 규칙만 있듯이 {lean}`True`에는 도입 규칙 {lean}`True.intro : True`만 있다. 즉, {lean}`True`는 말 그대로 참이며 표준 증명 {lean}`True.intro`가 있다.

## 논리적 동치
%%%
tag := "logical-equivalence"
%%%

:::setup

```
variable (p q : Prop) (h1 : p → q) (h2 : q → p) (h : p ↔ q)
```

식 {lean}`Iff.intro h1 h2`는 {lean}`h1 : p → q`와 {lean}`h2 : q → p`로부터 *논리적 동치*(logical equivalence) {lean}`p ↔ q`의 증명을 만든다. 식 {lean}`Iff.mp h`는 {lean}`h : p ↔ q`로부터 {lean}`p → q`의 증명을 만든다. 마찬가지로 {lean}`Iff.mpr h`는 {lean}`h : p ↔ q`로부터 {lean}`q → p`의 증명을 만든다. 다음은 {lean}`p ∧ q ↔ q ∧ p`의 증명이다.

:::
```lean
variable (p q : Prop)

theorem and_swap : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (fun h : p ∧ q =>
     show q ∧ p from And.intro (And.right h) (And.left h))
    (fun h : q ∧ p =>
     show p ∧ q from And.intro (And.right h) (And.left h))

#check and_swap p q    -- message: and_swap p q : p ∧ q ↔ q ∧ p

variable (h : p ∧ q)
example : q ∧ p := Iff.mp (and_swap p q) h
```

익명 생성자 표기법을 쓰면 한쪽 방향의 증명과 반대 방향의 증명으로부터 {lean}`p ↔ q`의 증명을 만들 수 있다. {lit}`mp`와 {lit}`mpr`에도 점 표기 {lit}`.`를 쓸 수 있다. 따라서 앞의 예제를 다음과 같이 간결하게 쓸 수 있다.

```lean
variable (p q : Prop)

theorem and_swap : p ∧ q ↔ q ∧ p :=
  ⟨ fun h => ⟨h.right, h.left⟩, fun h => ⟨h.right, h.left⟩ ⟩

example (h : p ∧ q) : q ∧ p := (and_swap p q).mp h
```

# 보조 하위 목표 도입
%%%
tag := "introducing-auxiliary-subgoals"
%%%

Lean에서 긴 증명을 구성하는 데 유용한 또 다른 구문인 {kw}`have`를 살펴보자. 이 구문은 증명에 보조 하위 목표를 도입한다. 다음은 앞 절의 증명을 바탕으로 만든 짧은 예제다.

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  have hq : q := h.right
  show q ∧ p from And.intro hq hp
```

:::setup
```
variable (p q : Prop) (s : p) (t : q)
```

내부적으로 식 {lean}`have h : p := s; t`는 항 {lean}`(fun (h : p) => t) s`를 만든다. 즉, {lean}`s`는 {lean}`p`의 증명이고, {lean}`t`는 {leanRef}`h : p`를 가정했을 때 원하는 결론의 증명이다. 두 증명은 람다 추상화와 함수 적용으로 결합된다. 중간에 {kw}`have`로 얻은 결과를 디딤돌로 삼아 최종 목표에 이를 수 있으므로, 긴 증명을 짜는 데 매우 유용하다.
:::

Lean에서는 목표에서 거꾸로 추론하는 방식도 지원한다. 이는 일반적인 수학 증명에서 ‘이것을 보이면 충분하다’라고 하는 방식과 같다. 다음 예제에서는 앞 증명의 마지막 두 줄 순서만 바꾼다.

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  have hp : p := h.left
  suffices hq : q from And.intro hq hp
  show q from And.right h
```

{leanRef}`suffices hq : q`를 쓰면 두 목표가 남는다. 먼저 {leanRef}`hq : q`를 추가로 가정하여 원래 목표 {leanRef}`q ∧ p`를 증명한다. 이렇게 하면 {lean}`q`를 보이는 것으로 충분함을 확인할 수 있다. 마지막으로 {leanRef}`q`를 증명한다.

# 고전 논리
%%%
tag := "classical-logic"
%%%

지금까지 본 도입 규칙과 제거 규칙은 모두 구성적이다. 이는 {tech (key := "propositions-as-types")}[타입으로서의 명제]의 대응을 바탕으로 논리 연산자를 계산 관점에서 해석한다는 뜻이다. 일반적인 *고전 논리*(classical logic)에서는 여기에 *배중률*(law of the excluded middle) {lean}`p ∨ ¬p`를 더한다. 이 원리를 쓰려면 고전 논리의 이름 공간을 열어야 한다.

```lean
open Classical

variable (p : Prop)

#check em p
```

:::setup
```
variable (p q RH : Prop)
```

직관적으로 보면 구성적 논리합은 강한 주장이다. {lean}`p ∨ q`라고 주장하려면 둘 중 어느 쪽이 성립하는지 알아야 한다. {lean}`RH`가 리만 가설을 나타낸다고 하자. 아직 두 명제 중 어느 쪽도 주장할 수 없더라도, 고전 수학에서는 {lean}`RH ∨ ¬RH`라고 주장할 수 있다.

:::

배중률에서 *이중 부정*(double negation)을 제거하는 원리를 얻을 수 있다.

```lean
open Classical

theorem dne {p : Prop} (h : ¬¬p) : p :=
  Or.elim (em p)
    (fun hp : p => hp)
    (fun hnp : ¬p => absurd hnp h)
```

:::setup
```
open Classical
variable (p : Prop)
theorem dne {p : Prop} (h : ¬¬p) : p :=
  Or.elim (em p)
    (fun hp : p => hp)
    (fun hnp : ¬p => absurd hnp h)
```


이중 부정 제거를 쓰면 임의의 명제 {lean}`p`를 다음과 같이 증명할 수 있다. {lean}`¬p`를 가정해 {lean}`False`를 이끌어 내면 {lean}`¬¬p`를 증명한 것이므로 이중 부정을 제거하여 원하는 명제를 얻는다. 즉, 이중 부정 제거를 사용하면 구성 논리에서 일반적으로 가능하지 않은 *귀류법*(proof by contradiction)을 쓸 수 있다. 연습 삼아 역도 증명해 보라. 즉, {lean}`dne`로부터 {lean}`em`을 증명할 수 있음을 보여라.



고전 공리를 쓰면 {lean}`em`으로 정당화할 수 있는 다른 증명 방식도 이용할 수 있다. 예를 들어 경우를 나누어 증명할 수 있다.
:::

```lean
open Classical
variable (p : Prop)

example (h : ¬¬p) : p :=
  byCases
    (fun h1 : p => h1)
    (fun h1 : ¬p => absurd h1 h)
```

귀류법을 쓸 수도 있다.

```lean
open Classical
variable (p : Prop)

example (h : ¬¬p) : p :=
  byContradiction
    (fun h1 : ¬p =>
     show False from h h1)
```

구성적으로 생각하는 데 익숙하지 않으면 어디서 *고전적 추론*(classical reasoning)을 썼는지 파악하는 데 시간이 걸릴 수 있다. 다음 예제에서는 고전적 추론이 필요하다. 구성적 관점에서는 {lean}`p`와 {lean}`q`가 둘 다 참인 것은 아님을 알더라도, 어느 쪽이 거짓인지까지 반드시 알 수 있는 것은 아니기 때문이다.

```lean
open Classical
variable (p q : Prop)
------
example (h : ¬(p ∧ q)) : ¬p ∨ ¬q :=
  Or.elim (em p)
    (fun hp : p =>
      Or.inr
        (show ¬q from
          fun hq : q =>
          h ⟨hp, hq⟩))
    (fun hp : ¬p =>
      Or.inl hp)
```

뒤에서 살펴보겠지만, 구성 논리에서도 배중률이나 이중 부정 제거 같은 원리를 써도 _되는_ 상황이 있다. Lean에서는 그런 상황에서 배중률에 의존하지 않고 고전적 추론을 할 수 있다.

Lean에서 고전적 추론을 지원하기 위해 쓰는 공리는 모두 {ref "axioms-and-computation"}[공리와 계산] 장에서 다룬다.

# 명제 논리의 타당식 예시
%%%
tag := "examples-of-propositional-validities"
%%%

:::setup
```
variable (p q r s : Prop)
```


Lean 표준 라이브러리에는 명제 논리에서 타당한 여러 진술의 증명이 들어 있으며, 모두 자신의 증명에 자유롭게 사용할 수 있다. 다음 목록은 자주 사용하는 항등식을 모은 것이다.

교환법칙

1. {lean}`p ∧ q ↔ q ∧ p`
2. {lean}`p ∨ q ↔ q ∨ p`

결합법칙

3. {lean}`(p ∧ q) ∧ r ↔ p ∧ (q ∧ r)`
4. {lean}`(p ∨ q) ∨ r ↔ p ∨ (q ∨ r)`

분배법칙

5. {lean}`p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)`
6. {lean}`p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r)`

그 밖의 성질

7. {lean}`(p → (q → r)) ↔ (p ∧ q → r)`
8. {lean}`((p ∨ q) → r) ↔ (p → r) ∧ (q → r)`
9. {lean}`¬(p ∨ q) ↔ ¬p ∧ ¬q`
10. {lean}`¬p ∨ ¬q → ¬(p ∧ q)`
11. {lean}`¬(p ∧ ¬p)`
12. {lean}`p ∧ ¬q → ¬(p → q)`
13. {lean}`¬p → (p → q)`
14. {lean}`(¬p ∨ q) → (p → q)`
15. {lean}`p ∨ False ↔ p`
16. {lean}`p ∧ False ↔ False`
17. {lean}`¬(p ↔ ¬p)`
18. {lean}`(p → q) → (¬q → ¬p)`

다음 항목에는 고전적 추론이 필요하다.

19. {lean}`(p → r ∨ s) → ((p → r) ∨ (p → s))`
20. {lean}`¬(p ∧ q) → ¬p ∨ ¬q`
21. {lean}`¬(p → q) → p ∧ ¬q`
22. {lean}`(p → q) → (¬p ∨ q)`
23. {lean}`(¬q → ¬p) → (p → q)`
24. {lean}`p ∨ ¬p`
25. {lean}`(((p → q) → p) → p)`

식별자 {lean}`sorry`는 마치 마술처럼 어떤 명제든 그 증명을 만들고, 어떤 데이터 타입의 대상이든 제공한다. 물론 증명 방법으로서는 건전하지 않다. 예를 들어 이것으로 {lean}`False`를 증명할 수도 있다. 파일에서 이를 사용하거나 이에 의존하는 정리를 불러오면 Lean이 강한 경고를 표시한다. 하지만 긴 증명을 조금씩 구성할 때는 매우 유용하다. 먼저 증명의 전체 틀부터 쓰고, 중간 증명은 {lean}`sorry`로 채우자. {lean}`sorry`가 모두 들어 있는 항을 Lean이 받아들이는지 확인하자. 받아들이지 않는다면 고쳐야 할 오류가 있다는 뜻이다. 그런 다음 돌아가 {lean}`sorry`가 하나도 남지 않을 때까지 각각을 실제 증명으로 바꾸자.

또 한 가지 방법은 {lean}`sorry` 대신 밑줄 {lit}`_`을 자리표시자로 쓰는 것이다. 이렇게 하면 Lean은 그 인수를 암시적으로 두고 자동으로 채워야 한다고 해석한다. Lean이 인수를 채우지 못하면 “don't know how to synthesize placeholder”라는 오류 메시지를 표시한다. 이어서 Lean이 기대하는 항의 타입과 문맥에서 사용할 수 있는 대상 및 가정이 나온다. 즉, 해결되지 않은 자리표시자마다 그 자리에 채워야 하는 하위 목표를 Lean이 보고한다. 그러면 자리표시자를 하나씩 채워 증명을 구성할 수 있다.

:::

참고로 위 목록의 타당식을 증명하는 예를 두 가지 살펴보자.

```lean
open Classical

-- distributivity
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (fun h : p ∧ (q ∨ r) =>
      have hp : p := h.left
      Or.elim (h.right)
        (fun hq : q =>
          show (p ∧ q) ∨ (p ∧ r) from Or.inl ⟨hp, hq⟩)
        (fun hr : r =>
          show (p ∧ q) ∨ (p ∧ r) from Or.inr ⟨hp, hr⟩))
    (fun h : (p ∧ q) ∨ (p ∧ r) =>
      Or.elim h
        (fun hpq : p ∧ q =>
          have hp : p := hpq.left
          have hq : q := hpq.right
          show p ∧ (q ∨ r) from ⟨hp, Or.inl hq⟩)
        (fun hpr : p ∧ r =>
          have hp : p := hpr.left
          have hr : r := hpr.right
          show p ∧ (q ∨ r) from ⟨hp, Or.inr hr⟩))

-- an example that requires classical reasoning
example (p q : Prop) : ¬(p ∧ ¬q) → (p → q) :=
  fun h : ¬(p ∧ ¬q) =>
  fun hp : p =>
  show q from
    Or.elim (em q)
      (fun hq : q => hq)
      (fun hnq : ¬q => absurd (And.intro hp hnq) h)
```

# 연습문제
%%%
tag := none
xrefTag := some (.provided "Lean-4___-_________-______-______--Propositions-and-Proofs--Exercises")
%%%

{lean}`sorry` 자리표시자를 실제 증명으로 바꾸어 다음 항등식을 증명하라.

```lean
variable (p q r : Prop)

-- commutativity of ∧ and ∨
example : p ∧ q ↔ q ∧ p := sorry
example : p ∨ q ↔ q ∨ p := sorry

-- associativity of ∧ and ∨
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) := sorry
example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) := sorry

-- distributivity
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := sorry
example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := sorry

-- other properties
example : (p → (q → r)) ↔ (p ∧ q → r) := sorry
example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := sorry
example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := sorry
example : ¬p ∨ ¬q → ¬(p ∧ q) := sorry
example : ¬(p ∧ ¬p) := sorry
example : p ∧ ¬q → ¬(p → q) := sorry
example : ¬p → (p → q) := sorry
example : (¬p ∨ q) → (p → q) := sorry
example : p ∨ False ↔ p := sorry
example : p ∧ False ↔ False := sorry
example : (p → q) → (¬q → ¬p) := sorry
```

{lean}`sorry` 자리표시자를 실제 증명으로 바꾸어 다음 항등식을 증명하라. 여기서는 고전적 추론이 필요하다.

```lean
open Classical

variable (p q r : Prop)

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) := sorry
example : ¬(p ∧ q) → ¬p ∨ ¬q := sorry
example : ¬(p → q) → p ∧ ¬q := sorry
example : (p → q) → (¬p ∨ q) := sorry
example : (¬q → ¬p) → (p → q) := sorry
example : p ∨ ¬p := sorry
example : (((p → q) → p) → p) := sorry
```

고전 논리를 사용하지 않고 {lean}`¬(p ↔ ¬p)`를 증명하라.
