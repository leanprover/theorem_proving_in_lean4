-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre
open Verso.Genre.Manual hiding tactic
open TPiL

#doc (Manual) "양화사와 등식" =>
%%%
tag := "quantifiers-and-equality"
file := "Quantifiers-and-Equality"
%%%

```setup
variable {α : Type u} (p : α → Prop) (x y t : α) (r : α → α → Prop) {β : α → Type v}
```

앞 장에서는 명제 논리 연산자가 들어 있는 진술을 증명하는 방법을 살펴보았다. 이 장에서는 논리적 표현의 범위를 전칭 양화사, 존재 양화사, 등식 관계로 넓힌다.

# 전칭 양화사
%%%
tag := "the-universal-quantifier"
%%%

{lean}`α`가 임의의 타입이면, {lean}`α` 위의 단항 *술어*(predicate) {lean}`p`를 타입이 {lean}`α → Prop`인 대상으로 나타낼 수 있다. 이때 {lean}`x : α`가 주어지면 {lean}`p x`는 {lean}`x`에 대해 {lean}`p`가 성립한다는 주장이다. 마찬가지로 대상 {lean}`r : α → α → Prop`는 {lean}`α` 위의 이항 *관계*(relation)를 나타낸다. {lean}`x y : α`가 주어지면 {lean}`r x y`는 {lean}`x`와 {lean}`y` 사이에 이 관계가 성립한다는 주장이다.

*전칭 양화사*(universal quantifier)를 쓴 {lean}`∀ x : α, p x`는 ‘모든 {lean}`x : α`에 대해 {lean}`p x`가 성립한다’는 뜻이다. 자연 연역에서는 명제 논리의 연산자와 마찬가지로 전칭 양화사 ‘모든’에도 도입 규칙과 제거 규칙이 있다. 도입 규칙을 간단히 설명하면 다음과 같다.

> {lean}`x : α`를 임의로 잡은 문맥에서 {lean}`p x`를 증명하면 {lean}`∀ x : α, p x`의 증명을 얻는다.

제거 규칙은 다음과 같다.

> {lean}`∀ x : α, p x`의 증명과 임의의 항 {lean}`t : α`가 주어지면 {lean}`p t`의 증명을 얻는다.

함의의 경우와 마찬가지로 여기서도 명제를 타입으로 해석하는 관점을 활용한다. 의존 화살표 타입의 도입 규칙과 제거 규칙을 떠올려 보자.

```setup
variable {α : Type u} (p : α → Prop) (x y : α) (r : α → α → Prop) {β : α → Type v} {t : {x : α} → β x}
```
> {lean}`x : α`를 임의로 잡은 문맥에서 타입이 {lean}`β x`인 항 {lean}`t`가 주어지면 {lean}`(fun x : α => t) : (x : α) → β x`를 얻는다.

```setup
variable {α : Type u} (p : α → Prop) (x y : α) (r : α → α → Prop) {β : α → Type v} {t : α} {s : (x : α) → β x}
```

제거 규칙은 다음과 같다.

> 항 {lean}`s : (x : α) → β x`와 임의의 항 {lean}`t : α`가 주어지면 {lean}`s t : β t`를 얻는다.

{lean}`p x`의 타입이 {lean}`Prop`일 때 {lean}`(x : α) → β x`를 {lean}`∀ x : α, p x`로 바꾸면, 위의 두 규칙을 전칭 양화사가 들어 있는 증명을 만드는 규칙으로 읽을 수 있다.

:::setup
```
variable {α : Type u} {β : Type v} {p : {x : α} → Prop} (q : Prop)
```
따라서 구성 계산법에서는 의존 화살표 타입과 전칭 양화사로 된 식을 이렇게 동일시한다. 임의의 식 {lean}`p`에 대해 {lean}`∀ x : α, p`는 {lean}`(x : α) → p`의 다른 표기다. {lean}`p`가 명제일 때는 앞의 표기가 더 자연스럽다. 보통 식 {lean}`p`는 {leanRef}`x : α`에 의존한다. 일반 함수 타입의 경우를 떠올려 보면, {lean}`α → β`는 {lean}`β`가 {leanRef}`x`에 의존하지 않는 {lean}`(x : α) → β`의 특수한 경우였다. 마찬가지로 명제 사이의 함의 {lean}`p → q`도 식 {lean}`q`가 {leanRef}`x`에 의존하지 않는 {lean}`∀ x : p, q`의 특수한 경우로 볼 수 있다.
:::

다음은 {tech (key := "propositions-as-types")}[타입으로서의 명제]의 대응이 실제로 어떻게 쓰이는지 보여 주는 예다.

```lean
example (α : Type) (p q : α → Prop) :
    (∀ x : α, p x ∧ q x) → ∀ y : α, p y :=
  fun h : ∀ x : α, p x ∧ q x =>
  fun y : α =>
  show p y from (h y).left
```

표기 관례상 전칭 양화사는 가능한 한 넓은 범위에 적용된다. 따라서 위 예제에서 {leanRef}`x`의 양화 범위를 가정으로 한정하려면 소괄호가 필요하다. {lean}`∀ y : α, p y`를 증명하는 표준 방법은 임의의 {leanRef}`y`를 잡고 {leanRef}`p y`를 보이는 것이다. 이것이 도입 규칙이다. 이제 {leanRef}`h`의 타입이 {leanRef}`∀ x : α, p x ∧ q x`이면 식 {leanRef}`h y`의 타입은 {leanRef}`p`{lit}` `{leanRef}`y`{lit}`  ∧  `{leanRef}`q`{lit}` `{leanRef}`y`다. 이것이 제거 규칙이다. 논리곱의 왼쪽 성분을 취하면 원하는 결론 {leanRef}`p y`를 얻는다.

:::setup
```
variable {x z : α}
```

묶인 변수의 이름만 다른 식은 동치로 간주한다. 예를 들어 가정과 결론에 같은 변수 {lean}`x`를 쓰고, 증명에서는 그 변수에 다른 변수 {lean}`z`를 넣을 수도 있다.
:::

```lean
example (α : Type) (p q : α → Prop) :
    (∀ x : α, p x ∧ q x) → ∀ x : α, p x :=
  fun h : ∀ x : α, p x ∧ q x =>
  fun z : α =>
  show p z from And.left (h z)
```

다른 예로, 관계 {lean}`r`이 *추이성*(transitivity)을 갖는다는 사실을 다음과 같이 표현할 수 있다.

```lean
variable (α : Type) (r : α → α → Prop)
variable (trans_r : ∀ x y z, r x y → r y z → r x z)

variable (a b c : α)
variable (hab : r a b) (hbc : r b c)

#check trans_r    -- message: trans_r : ∀ (x y z : α), r x y → r y z → r x z

#check trans_r a b c -- message: trans_r a b c : r a b → r b c → r a c

#check trans_r a b c hab -- message: trans_r a b c hab : r b c → r a c

#check trans_r a b c hab hbc -- message: trans_r a b c hab hbc : r a c
```

여기서 무슨 일이 일어나는지 생각해 보자. {leanRef}`trans_r`의 인수로 값 {leanRef}`a b c`를 지정하면 {leanRef}`r`{lit}` `{leanRef}`a b`{lit}`  →  `{leanRef}`r`{lit}` `{leanRef}`b c`{lit}`  →  `{leanRef}`r`{lit}` `{leanRef}`a`{lit}` `{leanRef}`c`의 증명을 얻는다. 이 증명을 ‘가정’ {leanRef}`hab : r a b`에 적용하면 함의 {leanRef}`r`{lit}` `{leanRef}`b c`{lit}`  →  `{leanRef}`r`{lit}` `{leanRef}`a`{lit}` `{leanRef}`c`를 증명할 수 있다. 마지막으로 이를 가정 {leanRef}`hbc`에 적용하면 결론 {leanRef}`r`{lit}` `{leanRef}`a`{lit}` `{leanRef}`c`의 증명을 얻는다.

이처럼 {leanRef}`hab hbc`로부터 {leanRef}`a b c`를 추론할 수 있다면 인수를 하나씩 적기 번거롭다. 이런 인수는 흔히 암시적으로 지정한다.

```lean
variable (α : Type) (r : α → α → Prop)
variable (trans_r : ∀ {x y z}, r x y → r y z → r x z)

variable (a b c : α)
variable (hab : r a b) (hbc : r b c)

#check trans_r

#check trans_r hab

#check trans_r hab hbc
```

이 방법의 장점은 {leanRef}`r`{lit}` `{leanRef}`a`{lit}` `{leanRef}`c`의 증명을 {leanRef}`trans_r hab hbc`라고 간단히 쓸 수 있다는 것이다. 단점은 식 {leanRef}`trans_r`과 {leanRef}`trans_r hab`의 인수 타입을 추론하기에는 정보가 부족하다는 점이다. 첫 번째 {kw}`#check` 명령의 출력은 {lit}`r ?m.1 ?m.2 → r ?m.2 ?m.3 → r ?m.1 ?m.3`이며, 이 경우 암시적 인수가 아직 정해지지 않았음을 보여 준다.

다음은 *동치 관계*(equivalence relation)에 대해 기본적인 추론을 하는 예다.

```lean
variable (α : Type) (r : α → α → Prop)

variable (refl_r : ∀ x, r x x)
variable (symm_r : ∀ {x y}, r x y → r y x)
variable (trans_r : ∀ {x y z}, r x y → r y z → r x z)

example (a b c d : α) (hab : r a b) (hcb : r c b) (hcd : r c d) : r a d :=
  trans_r (trans_r hab (symm_r hcb)) hcd
```

전칭 양화사 사용에 익숙해지도록 이 절 마지막의 연습문제를 몇 가지 풀어 보라.

:::setup
```
universe i j
variable (α : Sort i) (β : {x : α} → Sort j) {x : α}
```

{lean}`Prop`를 다른 타입과 구별하는 것은 의존 화살표 타입, 특히 전칭 양화사의 타입을 정하는 규칙이다. {lean}`α : Sort i`와 {lean}`β : Sort j`가 주어지고 식 {lean}`β`가 변수 {lean}`x : α`에 의존할 수 있다고 하자. 그러면 {lean}`(x : α) → β`는 {lean}`Sort (imax i j)`의 원소다. 여기서 {lit}`imax i j`는 {lit}`j`가 {lit}`0`이 아니면 {lit}`i`와 {lit}`j` 중 큰 값이고, 그 밖에는 {lit}`0`이다.

{lit}`j`가 {lit}`0`이 아니면 {lean}`(x : α) → β`는 {lean}`Sort (max i j)`의 원소다. 즉, {lean}`α`에서 {lean}`β`로 가는 의존 함수의 타입은 {lit}`i`와 {lit}`j` 중 큰 값을 인덱스로 하는 유니버스에 속한다. 한편 {lean}`β`가 {lean}`Sort 0`, 즉 {lean}`Prop`의 원소라고 하자. 그러면 {lean}`α`가 어느 타입 유니버스에 속하든 {lean}`(x : α) → β`도 {lean}`Sort 0`의 원소다. 다시 말해 {lean}`β`가 {lean}`α`에 의존하는 명제라면 {lean}`∀ x : α, β`도 명제다. 이는 {lean}`Prop`를 데이터가 아닌 명제의 타입으로 해석한 결과이며, 덕분에 {lean}`Prop`는 {deftech (key := "impredicative")}[*비서술적*](impredicative)이다.

‘{deftech (key := "predicative")}[*서술적*](predicative)’이라는 말은 20세기가 시작될 무렵의 논리학 기초 연구에서 유래했다. 당시 Poincaré나 Russell 같은 논리학자들은 정의하려는 성질을 포함하는 모음 전체에 대해 양화하여 그 성질을 정의할 때 생기는 ‘악순환’에 집합론의 역설이 있다고 보았다. 임의의 타입 {lean}`α`에 대해 {lean}`α` 위의 모든 술어로 이루어진 타입 {lean}`α → Prop`를 만들 수 있다. 이를 ‘{lean}`α`의 멱타입’이라고 한다. {lean}`Prop`가 비서술적이라는 것은 {lean}`α → Prop`에 대해 양화하는 명제를 만들 수 있다는 뜻이다. 특히 {lean}`α` 위의 모든 술어에 대해 양화하여 {lean}`α` 위의 술어를 정의할 수 있다. 바로 이런 종류의 순환이 한때 문제로 여겨졌다.
:::

# 등식
%%%
tag := "equality"
%%%

이제 Lean 라이브러리에서 정의한 가장 기본적인 관계 가운데 하나인 *등식*(equality) 관계를 살펴보자. {ref "inductive-types"}[귀납적 타입] 장에서는 Lean의 논리적 틀에서 기본 요소를 사용해 등식을 _어떻게_ 정의하는지 설명한다. 여기서는 우선 사용법을 알아본다.

등식의 기본 성질은 동치 관계라는 것이다.

```lean
#check Eq.refl    -- message: Eq.refl.{u_1} {α : Sort u_1} (a : α) : a = a

#check Eq.symm    -- message: Eq.symm.{u} {α : Sort u} {a b : α} (h : a = b) : b = a

#check Eq.trans   -- message: Eq.trans.{u} {α : Sort u} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c
```

Lean에게 메타변수로 표시되는 암시적 인수를 삽입하지 말라고 지정하면 출력을 더 읽기 쉽게 만들 수 있다.

```lean
universe u

#check @Eq.refl.{u}   -- message: @Eq.refl : ∀ {α : Sort u} (a : α), a = a

#check @Eq.symm.{u}   -- message: @Eq.symm : ∀ {α : Sort u} {a b : α}, a = b → b = a

#check @Eq.trans.{u}  -- message: @Eq.trans : ∀ {α : Sort u} {a b c : α}, a = b → b = c → a = c
```

표기 {lit}`.{u}`는 해당 상수를 유니버스 {lit}`u`에서 사용하도록 Lean에게 지정한다.

예를 들어 앞 절의 예제를 등식 관계에 맞추어 다음과 같이 쓸 수 있다.

```lean
variable (α : Type) (a b c d : α)
variable (hab : a = b) (hcb : c = b) (hcd : c = d)

example : a = d :=
  Eq.trans (Eq.trans hab (Eq.symm hcb)) hcd
```

사영 표기법을 쓸 수도 있다.

```lean
variable (α : Type) (a b c d : α)
variable (hab : a = b) (hcb : c = b) (hcd : c = d)
------
example : a = d := (hab.trans hcb.symm).trans hcd
```

*반사성*(reflexivity)은 얼핏 보기보다 강력하다. 구성 계산법의 항은 계산으로 해석할 수 있고, 논리적 틀은 축약한 결과가 같은 항을 같은 것으로 취급한다. 따라서 쉽게 드러나지 않는 항등식 중 일부도 반사성으로 증명할 수 있다.

```lean
variable (α β : Type)

example (f : α → β) (a : α) : (fun x => f x) a = f a := Eq.refl _
example (a : α) (b : β) : (a, b).1 = a := Eq.refl _
example : 2 + 3 = 5 := Eq.refl _
```

이 성질은 매우 중요하므로 라이브러리에서는 {lean}`Eq.refl _`를 뜻하는 표기 {lean}`rfl`을 정의한다.

```lean
variable (α β : Type)
------
example (f : α → β) (a : α) : (fun x => f x) a = f a := rfl
example (a : α) (b : β) : (a, b).1 = a := rfl
example : 2 + 3 = 5 := rfl
```

:::setup
```
variable {a b : α} {p : α → Prop} {h1 : a = b} {h2 : p a}
```

등식은 동치 관계에 그치지 않는다. 어떤 주장에 들어 있는 식을 그와 같은 식으로 바꾸어도 진릿값이 달라지지 않는다는 중요한 성질이 있다. 즉, {lean}`h1 : a = b`와 {lean}`h2 : p a`가 주어지면 *대입*(substitution)을 사용하여 {lean}`p b`의 증명 {lean}`Eq.subst h1 h2`를 만들 수 있다.
:::

```lean
example (α : Type) (a b : α) (p : α → Prop)
        (h1 : a = b) (h2 : p a) : p b :=
  Eq.subst h1 h2

example (α : Type) (a b : α) (p : α → Prop)
    (h1 : a = b) (h2 : p a) : p b :=
  h1 ▸ h2
```

두 번째 표기의 삼각형은 {lean}`Eq.subst`와 {lean}`Eq.symm`으로 만든 매크로다. {kbd}`\t`를 입력해 사용할 수 있다.

{lean}`Eq.subst` 규칙으로 더 명시적으로 대입하는 다음 보조 규칙을 정의할 수 있다. 이 규칙들은 적용 형태의 항, 즉 {lean}`s t`와 같은 항을 다룬다. 구체적으로 {lean}`congrArg`로 인수를, {lean}`congrFun`으로 적용되는 쪽의 항을 바꿀 수 있다. {lean}`congr`를 쓰면 둘을 한꺼번에 바꿀 수 있다.

```lean
variable (α : Type)
variable (a b : α)
variable (f g : α → Nat)
variable (h₁ : a = b)
variable (h₂ : f = g)

example : f a = f b := congrArg f h₁
example : f a = g a := congrFun h₂ a
example : f a = g b := congr h₂ h₁
```

Lean 라이브러리에는 다음과 같이 자주 쓰는 항등식이 많이 들어 있다.

```lean
variable (a b c : Nat)

example : a + 0 = a := Nat.add_zero a
example : 0 + a = a := Nat.zero_add a
example : a * 1 = a := Nat.mul_one a
example : 1 * a = a := Nat.one_mul a
example : a + b = b + a := Nat.add_comm a b
example : a + b + c = a + (b + c) := Nat.add_assoc a b c
example : a * b = b * a := Nat.mul_comm a b
example : a * b * c = a * (b * c) := Nat.mul_assoc a b c
example : a * (b + c) = a * b + a * c := Nat.mul_add a b c
example : a * (b + c) = a * b + a * c := Nat.left_distrib a b c
example : (a + b) * c = a * c + b * c := Nat.add_mul a b c
example : (a + b) * c = a * c + b * c := Nat.right_distrib a b c
```

{lean}`Nat.mul_add`와 {lean}`Nat.add_mul`은 각각 {lean}`Nat.left_distrib`와 {lean}`Nat.right_distrib`의 다른 이름이다. 위 성질은 자연수, 즉 타입 {lean}`Nat`에 대해 진술했다.

다음은 대입을 결합성 및 분배성과 함께 쓰는 자연수 계산의 예다.

```lean
example (x y : Nat) :
    (x + y) * (x + y) =
    x * x + y * x + x * y + y * y :=
  have h1 : (x + y) * (x + y) = (x + y) * x + (x + y) * y :=
    Nat.mul_add (x + y) x y
  have h2 : (x + y) * (x + y) = x * x + y * x + (x * y + y * y) :=
    (Nat.add_mul x y x) ▸ (Nat.add_mul x y y) ▸ h1
  h2.trans (Nat.add_assoc (x * x + y * x) (x * y) (y * y)).symm
```

:::setup
```
variable {α : Type u}
```

```lean (show := false)
example {α : Type u} {x y : α} {h : x = y} {p : α → Prop} {e : p x} : p y := h ▸ e
```


{lean}`Eq.subst`의 두 번째 *암시적 매개변수*(implicit parameter)는 대입할 문맥을 나타내며 타입은 {lean}`α → Prop`이다. 따라서 이 술어를 추론하려면 *고차 단일화*(higher-order unification)를 해야 한다. 일반적으로 고차 단일화 해가 존재하는지 판정할 수 없으므로, Lean은 불완전한 근사 해법만 제공할 수 있다. 그 결과 {lean}`Eq.subst`가 언제나 원하는 대로 동작하지는 않는다. 매크로 {leanRef}`h ▸ e`는 이 암시적 매개변수를 구하는 데 더 효과적인 휴리스틱을 쓰며, {lean}`Eq.subst`를 적용해도 실패하는 경우에 성공할 때가 많다.

:::

등식을 이용한 추론은 흔하고 중요하므로 Lean은 이를 더 효과적으로 수행할 여러 수단을 제공한다. 다음 절에서는 계산식 증명을 더 자연스럽고 명료하게 쓸 수 있는 구문을 소개한다. 아울러 항 재작성기와 단순화기 등 여러 자동화 수단이 등식 추론을 지원한다. 항 재작성기와 단순화기는 다음 절에서 간단히 소개하고 다음 장에서 더 자세히 설명한다.

# 계산식 증명
%%%
tag := "calculational-proofs"
%%%

*계산식 증명*(calculational proof)은 등식의 추이성과 같은 기본 원리에 따라 중간 결과를 이어 붙이는 증명이다. Lean에서는 {kw}`calc` 키워드로 시작하며, 구문은 다음과 같다.

```
calc
  <expr>_0  'op_1'  <expr>_1  ':='  <proof>_1
  '_'       'op_2'  <expr>_2  ':='  <proof>_2
  ...
  '_'       'op_n'  <expr>_n  ':='  <proof>_n
```

{kw}`calc`에 나오는 관계식은 들여쓰기 수준을 모두 같게 맞춘다. 각 {lit}`<proof>_i`는 {lit}`<expr>_{i-1} op_i <expr>_i`의 증명이다.

첫 번째 관계식의 {lit}`<expr>_0` 바로 뒤에 {lit}`_`을 쓸 수도 있다. 여러 관계식과 그 증명을 나란히 정렬하기에 편리하다.

```
calc <expr>_0
    '_' 'op_1' <expr>_1 ':=' <proof>_1
    '_' 'op_2' <expr>_2 ':=' <proof>_2
    ...
    '_' 'op_n' <expr>_n ':=' <proof>_n
```

다음 예를 보자.

```lean
variable (a b c d e : Nat)

theorem T
    (h1 : a = b)
    (h2 : b = c + 1)
    (h3 : c = d)
    (h4 : e = 1 + d) :
    a = e :=
  calc
    a = b      := h1
    _ = c + 1  := h2
    _ = d + 1  := congrArg Nat.succ h3
    _ = 1 + d  := Nat.add_comm d 1
    _ = e      := Eq.symm h4
```

이 방식은 다음 장에서 더 자세히 살펴볼 {tactic}`simp`와 {tactic}`rw` 택틱을 함께 쓸 때 특히 효과적이다. 예를 들어 재작성을 하는 {tactic}`rw`를 사용하면 위의 증명을 다음과 같이 쓸 수 있다.

```lean
variable (a b c d e : Nat)
------
theorem T
    (h1 : a = b)
    (h2 : b = c + 1)
    (h3 : c = d)
    (h4 : e = 1 + d) :
    a = e :=
  calc
    a = b      := by rw [h1]
    _ = c + 1  := by rw [h2]
    _ = d + 1  := by rw [h3]
    _ = 1 + d  := by rw [Nat.add_comm]
    _ = e      := by rw [h4]
```

{kw}`rw` 택틱은 주어진 등식으로 목표를 재작성한다. 등식은 가정이나 정리 이름일 수도 있고 더 복잡한 항일 수도 있다. 재작성 결과 목표가 항등식 {lean}`t = t`로 줄어들면 반사성을 적용해 목표를 증명한다.

재작성을 차례로 적용할 수 있으므로 위의 증명을 다음처럼 줄일 수 있다.

```lean
variable (a b c d e : Nat)
------
theorem T
    (h1 : a = b)
    (h2 : b = c + 1)
    (h3 : c = d)
    (h4 : e = 1 + d) :
    a = e :=
  calc
    a = d + 1  := by rw [h1, h2, h3]
    _ = 1 + d  := by rw [Nat.add_comm]
    _ = e      := by rw [h4]
```

다음과 같이 더 줄일 수도 있다.

```lean
variable (a b c d e : Nat)
------
theorem T
    (h1 : a = b)
    (h2 : b = c + 1)
    (h3 : c = d)
    (h4 : e = 1 + d) :
    a = e :=
  by rw [h1, h2, h3, Nat.add_comm, h4]
```


한편 {kw}`simp` 택틱은 주어진 항등식을 목표 항의 적용 가능한 모든 곳에 순서와 관계없이 반복해서 적용하여 목표를 재작성한다. 이전에 Lean에 등록한 다른 규칙도 사용하며, 교환법칙은 적용이 끝없이 반복되지 않도록 처리한다. 따라서 같은 정리를 다음과 같이 증명할 수도 있다.

```lean
variable (a b c d e : Nat)
------
theorem T
    (h1 : a = b)
    (h2 : b = c + 1)
    (h3 : c = d)
    (h4 : e = 1 + d) :
    a = e :=
  by simp [h1, h2, h3, Nat.add_comm, h4]
```

다음 장에서는 {kw}`rw`와 {kw}`simp`의 여러 사용법을 살펴본다.

어떤 형태로든 추이성을 만족하는 관계라면 {kw}`calc`에서 사용하도록 설정할 수 있다. 서로 다른 관계를 이어 붙일 수도 있다.

```lean
variable (a b c d : Nat)
example (h1 : a = b) (h2 : b ≤ c) (h3 : c + 1 < d) : a < d :=
  calc
    a = b     := h1
    _ < b + 1 := Nat.lt_succ_self b
    _ ≤ c + 1 := Nat.succ_le_succ h2
    _ < d     := h3
```

{lean}`Trans` 타입 클래스의 새 인스턴스를 추가하면 {kw}`calc`가 새로운 추이성 정리를 사용할 수 있다. 타입 클래스는 뒤에서 소개하겠지만, 다음의 짧은 예에서는 새 {lean}`Trans` 인스턴스를 추가해 {kw}`calc` 표기법을 확장하는 방법을 보여 준다.

```lean
def divides (x y : Nat) : Prop :=
  ∃ k, k*x = y

def divides_trans (h₁ : divides x y) (h₂ : divides y z) : divides x z :=
  let ⟨k₁, d₁⟩ := h₁
  let ⟨k₂, d₂⟩ := h₂
  ⟨k₁ * k₂, by rw [Nat.mul_comm k₁ k₂, Nat.mul_assoc, d₁, d₂]⟩

def divides_mul (x : Nat) (k : Nat) : divides x (k*x) :=
  ⟨k, rfl⟩

instance : Trans divides divides divides where
  trans := divides_trans

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
    divides x y     := h₁
    _ = z           := h₂
    divides _ (2*z) := divides_mul ..

infix:50 " | " => divides

example (h₁ : divides x y) (h₂ : y = z) : divides x (2*z) :=
  calc
    x | y   := h₁
    _ = z   := h₂
    _ | 2*z := divides_mul ..
```

위 예제에서 보듯 관계에 대한 중위 표기법이 없어도 {kw}`calc`를 사용할 수 있다. Lean에는 이미 나누어떨어짐을 나타내는 표준 유니코드 기호 {lit}`∣`가 있다. 이 기호는 {kbd}`\dvd`나 {kbd}`\mid`로 입력할 수 있다. 위 예제는 표기 충돌을 피하려고 일반 세로줄을 사용했다. 하지만 실제로는 {kw}`match`{lit}`  ...  `{kw}`with` 식에 사용하는 ASCII 문자 {lit}`|`와 혼동될 수 있으므로 좋은 선택은 아니다.

{kw}`calc`를 쓰면 앞 절의 증명을 더 자연스럽고 분명하게 적을 수 있다.

```lean
variable (x y : Nat)

example : (x + y) * (x + y) = x * x + y * x + x * y + y * y :=
  calc
    (x + y) * (x + y) = (x + y) * x + (x + y) * y  :=
      by rw [Nat.mul_add]
    _ = x * x + y * x + (x + y) * y                :=
      by rw [Nat.add_mul]
    _ = x * x + y * x + (x * y + y * y)            :=
      by rw [Nat.add_mul]
    _ = x * x + y * x + x * y + y * y              :=
      by rw [←Nat.add_assoc]
```

여기서는 {kw}`calc`의 다른 표기법도 써 볼 만하다. 첫 식이 이처럼 길면 첫 관계식에 {lit}`_`을 사용해 모든 관계식을 자연스럽게 정렬할 수 있다.

```lean
variable (x y : Nat)

example : (x + y) * (x + y) = x * x + y * x + x * y + y * y :=
  calc (x + y) * (x + y)
    _ = (x + y) * x + (x + y) * y       :=
      by rw [Nat.mul_add]
    _ = x * x + y * x + (x + y) * y     :=
      by rw [Nat.add_mul]
    _ = x * x + y * x + (x * y + y * y) :=
      by rw [Nat.add_mul]
    _ = x * x + y * x + x * y + y * y   :=
      by rw [←Nat.add_assoc]
```

여기서 {lean}`Nat.add_assoc` 앞의 왼쪽 화살표는 항등식의 반대 방향으로 재작성하라는 뜻이다. {kbd}`\l`로 입력하거나 같은 뜻인 ASCII 표기 {lit}`<-`를 쓰면 된다. 간결함이 목적이라면 {tactic}`rw`와 {tactic}`simp` 어느 쪽이든 단독으로 증명을 마칠 수 있다.

```lean
variable (x y : Nat)
example : (x + y) * (x + y) = x * x + y * x + x * y + y * y := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, ←Nat.add_assoc]

example : (x + y) * (x + y) = x * x + y * x + x * y + y * y := by
  simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
```

# 존재 양화사
%%%
tag := "the-existential-quantifier"
%%%

마지막으로 *존재 양화사*(existential quantifier)를 살펴보자. {lean}`exists x : α, p x` 또는 {lean}`∃ x : α, p x`로 쓸 수 있다. 두 표기 모두 Lean 라이브러리에 정의된 더 긴 식 {lean}`Exists (fun x : α => p x)`를 간편하게 적은 것이다.

예상할 수 있듯이 라이브러리에는 도입 규칙과 제거 규칙이 모두 있다. 도입 규칙은 간단하다. {lean}`∃ x : α, p x`를 증명하려면 알맞은 항 {lean}`t`와 {lean}`p t`의 증명을 제시하면 된다. 다음 예를 보자.

```lean
example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  Exists.intro 1 h

example (x : Nat) (h : x > 0) : ∃ y, y < x :=
  Exists.intro 0 h

example (x y z : Nat) (hxy : x < y) (hyz : y < z) : ∃ w, x < w ∧ w < z :=
  Exists.intro y (And.intro hxy hyz)

#check @Exists.intro -- message: @Exists.intro : ∀ {α : Sort u_1} {p : α → Prop} (w : α), p w → Exists p
```

:::setup
```
variable {t : α} {p : α → Prop} (h : p t)
```
문맥에서 타입이 분명하면 {lean}`Exists.intro t h`를 익명 생성자 표기법 {lean (type := "Exists (fun x : α => p x)")}`⟨t, h⟩`로 쓸 수 있다.
:::

```lean
example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  ⟨1, h⟩

example (x : Nat) (h : x > 0) : ∃ y, y < x :=
  ⟨0, h⟩

example (x y z : Nat) (hxy : x < y) (hyz : y < z) : ∃ w, x < w ∧ w < z :=
  ⟨y, hxy, hyz⟩
```

:::setup
```
variable (p : α → Prop) (g : Nat → Nat → Nat) (hg : g 0 0 = 0)
```

{lean}`Exists.intro`에는 암시적 인수가 있다. Lean은 결론 {lean}`∃ x, p x`에 나오는 술어 {lean}`p : α → Prop`를 추론해야 한다. 이 일은 간단하지 않다. 예를 들어 {lean}`hg : g 0 0 = 0`이 주어지고 {lean}`Exists.intro 0 hg`라고 쓰면 술어 {lean}`p`에는 여러 후보가 있다. 후보마다 {lean}`∃ x, g x x = x`, {lean}`∃ x, g x x = 0`, {lean}`∃ x, g x 0 = x` 등 서로 다른 정리에 대응한다. Lean은 문맥으로 알맞은 후보를 알아낸다. 다음 예제에서는 Lean이 출력에 암시적 인수도 표시하도록 {option}`pp.explicit` 옵션을 참으로 설정해 이를 확인한다.
:::

```lean
variable (g : Nat → Nat → Nat)

theorem gex1 (hg : g 0 0 = 0) : ∃ x, g x x = x := ⟨0, hg⟩
theorem gex2 (hg : g 0 0 = 0) : ∃ x, g x 0 = x := ⟨0, hg⟩
theorem gex3 (hg : g 0 0 = 0) : ∃ x, g 0 0 = x := ⟨0, hg⟩
theorem gex4 (hg : g 0 0 = 0) : ∃ x, g x x = 0 := ⟨0, hg⟩

set_option pp.explicit true  -- display implicit arguments

#print gex1

#print gex2

#print gex3

#print gex4
```

:::setup
```
variable (q : Prop) (α : Type u) (p : α → Prop) (w : α) (x : α)
```

{lean}`Exists.intro`는 주장의 본문을 만족시키는 구체적인 값을 숨기므로 정보를 감추는 연산으로 볼 수 있다. 존재 양화사의 제거 규칙인 {lean}`Exists.elim`은 그 반대 역할을 한다. 임의의 값 {lean}`w`에 대해 {lean}`p w`로부터 {lean}`q`가 따라옴을 보이면, {lean}`∃ x : α, p x`로부터 명제 {lean}`q`를 증명할 수 있다. 대략 말하면 {lean}`p x`를 만족하는 {lean}`x`가 있다는 사실을 아니까, 그 값을 {lean}`w`라고 이름 붙일 수 있다. {lean}`q`에 {lean}`w`가 나오지 않으면 {lean}`p w`에서 {lean}`q`가 따라옴을 보이는 것은 그런 {lean}`x`가 존재한다는 사실만으로 {lean}`q`가 따라옴을 보이는 것과 같다. 다음 예를 보자.
:::

```lean
variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  Exists.elim h
    (fun w =>
     fun hw : p w ∧ q w =>
     show ∃ x, q x ∧ p x from ⟨w, hw.right, hw.left⟩)
```

:::setup
```
variable {α : Type u} (p : α → Prop) {β : α → Type} (a : α) (h : p a) (h' : β a)
```

존재 양화사의 제거 규칙을 논리합의 제거 규칙과 비교해 보면 이해하기 쉽다. 주장 {lean}`∃ x : α, p x`를 {lean}`a`가 {lean}`α`의 모든 원소를 두루 가리킬 때 명제 {lean}`p a`를 전부 논리합으로 이은 것으로 생각할 수 있다. 익명 생성자 표기법 {leanRef}`⟨w, hw.right, hw.left⟩`는 중첩된 생성자 적용을 줄여 쓴 것이다. 같은 뜻으로 {lit}`⟨`{leanRef}`w`{lit}`, ⟨`{leanRef}`hw.right`{lit}`, `{leanRef}`hw.left`{lit}`⟩⟩`라고 쓸 수도 있다.

존재 명제는 의존 타입 이론에서 살펴본 시그마 타입과 매우 비슷하다. 차이는 존재 명제가 _명제_이고 시그마 타입은 _타입_이라는 점이다. 술어 {lean}`p : α → Prop`와 타입족 {lean}`β : α → Type`가 주어졌다고 하자. 항 {lean}`a : α`에 대해 {lean}`h : p a`와 {lean}`h' : β a`가 있으면, 항 {lean}`Exists.intro a h`의 타입은 {lean}`(∃ x : α, p x) : Prop`이고 {lean}`Sigma.mk a h'`의 타입은 {lean}`(Σ x : α, β x)`다. {lit}`∃`와 {lit}`Σ`의 유사성은 {tech (key := "Curry-Howard isomorphism")}[커리–하워드 동형]의 또 다른 예다.
:::

Lean에서는 {kw}`match` 식으로 존재 양화사를 더 편하게 제거할 수 있다.

```lean
variable (α : Type) (p q : α → Prop)

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨w, hw⟩ => ⟨w, hw.right, hw.left⟩
```

{kw}`match` 식은 Lean의 함수 정의 체계의 일부다. 이 체계에서는 복잡한 함수를 편리하고 표현력 있게 정의할 수 있다. 이번에도 {tech (key := "Curry-Howard isomorphism")}[커리–하워드 동형] 덕분에 같은 기능을 증명 작성에도 쓸 수 있다. {kw}`match` 문은 존재 주장을 성분 {leanRef}`w`와 {leanRef}`hw`로 분해한다. 그러면 그 본문에서 두 성분을 사용해 명제를 증명할 수 있다. 더 명확하게 쓰려면 매칭에 쓰이는 타입을 명시하면 된다.

```lean
variable (α : Type) (p q : α → Prop)
------
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨(w : α), (hw : p w ∧ q w)⟩ => ⟨w, hw.right, hw.left⟩
```

매칭을 이용해 논리곱까지 한꺼번에 분해할 수 있다.

```lean
variable (α : Type) (p q : α → Prop)
------
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  match h with
  | ⟨w, hpw, hqw⟩ => ⟨w, hqw, hpw⟩
```

Lean은 패턴 매칭을 하는 {kw}`let` 식도 제공한다.

```lean
variable (α : Type) (p q : α → Prop)
------
example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x :=
  let ⟨w, hpw, hqw⟩ := h
  ⟨w, hqw, hpw⟩
```

이는 본질적으로 위의 {kw}`match` 구문을 달리 적은 표기다. Lean에서는 {kw}`fun` 식 안에서 {kw}`match`를 암시적으로 쓸 수도 있다.

```lean
variable (α : Type) (p q : α → Prop)
------
example : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x :=
  fun ⟨w, hpw, hqw⟩ => ⟨w, hqw, hpw⟩
```

{ref "induction-and-recursion"}[귀납법과 재귀] 장에서는 이 여러 형태가 더 일반적인 패턴 매칭 구문의 사례라는 것을 살펴본다.

:::setup
```
def IsEven (a : Nat) := ∃ b, a = 2 * b
variable (a : Nat)
```

다음 예제에서는 {lean}`IsEven a`를 {lean}`∃ b, a = 2 * b`로 정의하고, 두 짝수의 합이 짝수임을 보인다.
:::

```lean
def IsEven (a : Nat) := ∃ b, a = 2 * b

theorem even_plus_even (h1 : IsEven a) (h2 : IsEven b) :
    IsEven (a + b) :=
  Exists.elim h1 (fun w1 (hw1 : a = 2 * w1) =>
  Exists.elim h2 (fun w2 (hw2 : b = 2 * w2) =>
    Exists.intro (w1 + w2)
      (calc a + b
        _ = 2 * w1 + 2 * w2 := by rw [hw1, hw2]
        _ = 2 * (w1 + w2)   := by rw [Nat.mul_add])))
```

이 장에서 설명한 매칭, 익명 생성자, {tactic}`rewrite` 택틱을 쓰면 이 증명을 다음과 같이 간결하게 쓸 수 있다.

```lean
def IsEven (a : Nat) := ∃ b, a = 2 * b
------
theorem even_plus_even (h1 : IsEven a) (h2 : IsEven b) :
    IsEven (a + b) :=
  match h1, h2 with
  | ⟨w1, hw1⟩, ⟨w2, hw2⟩ =>
    ⟨w1 + w2, by rw [hw1, hw2, Nat.mul_add]⟩
```

:::leanFirst
구성적 논리합이 고전적 논리합보다 강하듯이, 구성적 존재 양화도 고전적 존재 양화보다 강하다. 예를 들어 다음 함의에는 고전적 추론이 필요하다. 구성적 관점에서는 모든 {leanRef}`x`가 {leanRef}`¬ p`를 만족하는 것은 아님을 아는 것과, {leanRef}`p`를 만족하는 구체적인 {leanRef}`x`가 주어진 것이 서로 다르기 때문이다.

```lean
open Classical
variable (p : α → Prop)

example (h : ¬ ∀ x, ¬ p x) : ∃ x, p x :=
  byContradiction
    (fun h1 : ¬ ∃ x, p x =>
      have h2 : ∀ x, ¬ p x :=
        fun x =>
        fun h3 : p x =>
        have h4 : ∃ x, p x := ⟨x, h3⟩
        show False from h1 h4
      show False from h h2)
```
:::

다음은 존재 양화사가 들어 있는 자주 쓰는 항등식이다. 아래 연습문제에서 가능한 한 많이 증명해 보라. 어느 것이 비구성적이라 어떤 형태로든 고전적 추론이 필요한지도 판단해 보라.

```lean
open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r := sorry
example (a : α) : r → (∃ x : α, r) := sorry
example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := sorry
example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := sorry

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := sorry
example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := sorry
example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := sorry
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := sorry

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry
```

두 번째 예제와 마지막 두 예제에는 타입 {leanRef}`α`인 원소 {leanRef}`a`가 적어도 하나 있다는 가정이 필요하다.

그중 더 어려운 두 항목의 풀이를 보자.

```lean
open Classical

variable (α : Type) (p q : α → Prop)
variable (a : α)
variable (r : Prop)

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  Iff.intro
    (fun ⟨a, (h1 : p a ∨ q a)⟩ =>
      Or.elim h1
        (fun hpa : p a => Or.inl ⟨a, hpa⟩)
        (fun hqa : q a => Or.inr ⟨a, hqa⟩))
    (fun h : (∃ x, p x) ∨ (∃ x, q x) =>
      Or.elim h
        (fun ⟨a, hpa⟩ => ⟨a, (Or.inl hpa)⟩)
        (fun ⟨a, hqa⟩ => ⟨a, (Or.inr hqa)⟩))

example : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
  Iff.intro
    (fun ⟨b, (hb : p b → r)⟩ =>
     fun h2 : ∀ x, p x =>
     show r from hb (h2 b))
    (fun h1 : (∀ x, p x) → r =>
     show ∃ x, p x → r from
       byCases
         (fun hap : ∀ x, p x => ⟨a, λ h' => h1 hap⟩)
         (fun hnap : ¬ ∀ x, p x =>
          byContradiction
            (fun hnex : ¬ ∃ x, p x → r =>
              have hap : ∀ x, p x :=
                fun x =>
                byContradiction
                  (fun hnp : ¬ p x =>
                    have hex : ∃ x, p x → r := ⟨x, (fun hp => absurd hp hnp)⟩
                    show False from hnex hex)
              show False from hnap hap)))
```

# 증명 언어 더 살펴보기
%%%
tag := "more-on-the-proof-language"
%%%

{kw}`fun`, {kw}`have`, {kw}`show` 같은 키워드를 쓰면 비형식적 수학 증명의 구조를 반영한 형식적 증명 항을 작성할 수 있음을 보았다. 이 절에서는 증명 언어의 다른 편리한 기능을 살펴본다.

먼저 이름 없는 {kw}`have` 식으로 이름을 붙이지 않고 보조 목표를 도입할 수 있다. 이 방식으로 마지막에 도입한 식은 키워드 {lit}`this`로 참조한다.

```lean
variable (f : Nat → Nat)
variable (h : ∀ x : Nat, f x ≤ f (x + 1))

example : f 0 ≤ f 3 :=
  have : f 0 ≤ f 1 := h 0
  have : f 0 ≤ f 2 := Nat.le_trans this (h 1)
  show f 0 ≤ f 3 from Nat.le_trans this (h 2)
```

증명은 한 사실에서 다음 사실로 넘어가는 경우가 많다. 이때 이 방법을 쓰면 이름이 늘어나는 것을 피할 수 있다.

목표를 추론할 수 있다면 {kw}`by assumption`을 써서 Lean에 증명을 채워 달라고 할 수도 있다.

```lean
variable (f : Nat → Nat)
variable (h : ∀ x : Nat, f x ≤ f (x + 1))
------
example : f 0 ≤ f 3 :=
  have : f 0 ≤ f 1 := h 0
  have : f 0 ≤ f 2 := Nat.le_trans (by assumption) (h 1)
  show f 0 ≤ f 3 from Nat.le_trans (by assumption) (h 2)
```

이 구문은 Lean이 {leanRef}`assumption` 택틱을 사용하도록 한다. 이 택틱은 지역 문맥에서 적절한 가정을 찾아 목표를 증명한다. 다음 장에서 {leanRef}`assumption` 택틱을 더 자세히 살펴본다.

:::setup
```
variable {p : Prop} (prf : p)
```
Lean에 증명을 채우도록 {lean}`‹p›`라고 적을 수도 있다. 여기서 {lean}`p`는 Lean이 문맥에서 증명을 찾아 채워야 할 명제다. 이 작은 꺾쇠 인용 부호는 각각 {kbd}`\f<`와 {kbd}`\f>`로 입력한다. ‘f’는 ‘French’에서 따온 글자다. 이 유니코드 기호를 프랑스어 인용 부호로도 쓸 수 있기 때문이다. 실제로 Lean에서는 이 표기를 다음과 같이 정의한다.
:::

```lean
notation "‹" p "›" => show p by assumption
```

이 방식은 추론해야 할 가정의 타입을 명시하므로 {leanRef}`by assumption`을 사용하는 것보다 안정적이다. 증명도 더 읽기 쉬워진다. 더 복잡한 예를 살펴보자.

```lean
variable (f : Nat → Nat)
variable (h : ∀ x : Nat, f x ≤ f (x + 1))

example : f 0 ≥ f 1 → f 1 ≥ f 2 → f 0 = f 2 :=
  fun _ : f 0 ≥ f 1 =>
  fun _ : f 1 ≥ f 2 =>
  have : f 0 ≥ f 2 := Nat.le_trans ‹f 1 ≥ f 2› ‹f 0 ≥ f 1›
  have : f 0 ≤ f 2 := Nat.le_trans (h 0) (h 1)
  show f 0 = f 2 from Nat.le_antisymm this ‹f 0 ≥ f 2›
```

이 프랑스어 인용 부호는 이름 없이 도입한 것뿐 아니라 문맥에 있는 _무엇이든_ 참조하는 데 쓸 수 있다. 명제에만 쓸 수 있는 것도 아니다. 다만 데이터에 이 표기를 쓰는 일은 다소 낯설다.

```lean
example (n : Nat) : Nat := ‹Nat›
```

뒤에서 Lean의 매크로 체계를 사용해 증명 언어를 확장하는 방법을 보여 준다.

# 연습문제
%%%
tag := none
xrefTag := some (.provided "Lean-4___-_________-______-______--Quantifiers-and-Equality--Exercises")
%%%

1. 다음 관계를 증명하라.

    ```lean
    variable (α : Type) (p q : α → Prop)

    example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) := sorry
    example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := sorry
    example : (∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x := sorry
    ```

  마지막 예에서 역방향 함의는 왜 이끌어 낼 수 없는지도 생각해 보라.

2. 논리식의 일부가 양화되는 변수에 의존하지 않으면 그 부분을 전칭 양화사 밖으로 옮길 수 있을 때가 많다. 다음을 증명하라. 두 번째 동치의 한 방향에는 고전 논리가 필요하다.

    ```lean
    variable (α : Type) (p q : α → Prop)
    variable (r : Prop)

    example : α → ((∀ x : α, r) ↔ r) := sorry
    example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r := sorry
    example : (∀ x, r → p x) ↔ (r → ∀ x, p x) := sorry
    ```

3. ‘이발사의 역설’을 생각해 보자. 어떤 마을에 자기 수염을 스스로 깎지 않는 남자만을 빠짐없이 면도해 주는 남자 이발사가 있다는 주장이다. 이 주장이 모순임을 증명하라.

    ```lean
    variable (men : Type) (barber : men)
    variable (shaves : men → men → Prop)

    example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
      sorry
    ```

4. ::::setup
   ```
   variable {n : Nat}
   ```
   :::leanFirst
   매개변수가 없다면 타입이 {lean}`Prop`인 식은 그 자체로 하나의 주장이라는 점을 떠올려 보라. 아래에서 {leanRef}`prime`과 {leanRef}`Fermat_prime`의 정의를 채우고 주어진 각 주장을 구성하라. 예를 들어 모든 자연수 {lean}`n`에 대해 {lean}`n`보다 큰 소수가 존재한다고 주장하면 소수가 무한히 많다고 표현할 수 있다. 약한 골드바흐 추측은 5보다 큰 모든 홀수가 소수 세 개의 합이라는 주장이다. 필요하면 페르마 소수의 정의나 나머지 진술의 내용을 찾아보라.

    ```lean
    def even (n : Nat) : Prop := sorry

    def prime (n : Nat) : Prop := sorry

    def infinitely_many_primes : Prop := sorry

    def Fermat_prime (n : Nat) : Prop := sorry

    def infinitely_many_Fermat_primes : Prop := sorry

    def goldbach_conjecture : Prop := sorry

    def Goldbach's_weak_conjecture : Prop := sorry

    def Fermat's_last_theorem : Prop := sorry
    ```
   :::
   ::::

5. ‘존재 양화사’ 절에서 열거한 항등식을 가능한 한 많이 증명하라.
