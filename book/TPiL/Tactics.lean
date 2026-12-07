-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre
open Manual hiding tactic
open TPiL

#doc (Manual) "택틱" =>
%%%
tag := "Lean-4___-_________-______-______--Tactics"
file := "Tactics"
%%%

이 장에서는 *택틱*(tactic)을 써서 증명을 구성하는 다른 방법을 살펴본다. *증명 항*(proof term)은 수학적 증명을 표현한다. 택틱은 그런 증명 항을 어떻게 구성할지 알려 주는 명령이다. 비형식적인 수학 증명은 ‘정방향을 증명하려면 정의를 펼치고, 앞서 보인 보조정리를 적용한 다음, 단순화한다’와 같이 시작할 수 있다. 이 말은 독자에게 증명을 찾는 방법을 알려 준다. 같은 방식으로 택틱은 Lean에 증명 항을 구성하는 방법을 알려 준다. 택틱을 쓰면 증명을 여러 목표로 나누고 각 목표를 단계적으로 해결하기 좋다.

택틱을 차례로 적용하는 증명을 ‘택틱 방식’의 증명이라고 하자. 앞에서처럼 증명 항을 직접 적는 증명은 ‘항 방식’이라고 부른다. 두 방식에는 각각 장단점이 있다. 예를 들어 택틱 방식에서는 독자가 명령마다 어떤 결과가 나올지 예측해야 하므로 증명을 더 읽기 어려울 수 있다. 하지만 더 짧고 쓰기 쉬운 경우도 있다. 게다가 자동화 절차 자체도 택틱이므로, 택틱을 통해 Lean의 자동화 기능을 활용할 수 있다.

# 택틱 모드 들어가기
%%%
tag := "entering-tactic-mode"
%%%


:::leanFirst
정리를 진술하거나 {kw}`have` 문을 도입하면 *목표*(goal)가 생긴다. 이 목표는 *기대 타입*(expected type)을 갖는 항을 구성하는 일이다. 예를 들어 아래 코드는 상수 {leanRef}`p q : Prop`, {leanRef}`hp : p`, {leanRef}`hq : q`가 있는 문맥에서 타입이 {leanRef}`p ∧ q ∧ p`인 항을 만드는 목표를 세운다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  --                                   PROOF_STATE: X      ^
  sorry
```
:::

이 목표는 다음과 같이 나타낼 수 있다.

```proofState X
p : Prop
q : Prop
hp : p
hq : q
⊢ p ∧ q ∧ p
```


실제로 위 예제에서 “sorry”를 밑줄로 바꾸면 Lean은 바로 이 목표가 해결되지 않았다고 보고한다.

보통은 항을 직접 작성해 이러한 목표를 해결한다. *택틱 모드*(tactic mode)를 사용하려면 항이 와야 하는 곳에 {lit}`by <tactics>` 블록을 넣는다. 여기서 {lit}`<tactics>`는 세미콜론이나 줄바꿈으로 구분한 명령의 나열이다. 위 정리를 이런 방식으로 증명해 보자.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  by apply And.intro
     exact hp
     apply And.intro
     exact hq
     exact hp
```

{leanRef}`by` 키워드를 바로 앞줄 끝에 두고 위 예제를 다음과 같이 쓰는 경우가 많다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
-- ^ PROOF_STATE: intro
  exact hp
  apply And.intro
  exact hq
  exact hp
```

{leanRef}`apply` 택틱은 식을 인수가 0개 이상인 함수로 보고 적용한다. 함수의 결론을 현재 목표에 있는 식과 단일화한다. 남은 인수 가운데 뒤따르는 인수가 의존하지 않는 인수마다 새 목표를 만든다. 위 예에서 {leanRef}`apply And.intro`를 실행하면 하위 목표가 두 개 생긴다.

```proofState intro
case left
p : Prop
q : Prop
hp : p
hq : q
⊢ p

case right
p : Prop
q : Prop
hp : p
hq : q
⊢ q ∧ p
```

첫 목표는 {leanRef}`exact hp` 명령으로 해결한다. {leanRef}`exact`는 {leanRef}`apply`의 한 변형으로, 주어진 식이 목표를 정확히 채워야 한다는 뜻이다. 택틱 증명에서 이 명령을 쓰면 실패했을 때 증명이 잘못 진행됐음을 알 수 있다. 또 정교화기가 적용할 식을 처리할 때 목표의 결론에서 정해지는 기대 타입을 고려하므로 {leanRef}`apply`보다 안정적이다. 다만 이 예에서는 {leanRef}`apply`를 써도 된다.

{kw}`#print` 명령으로 결과로 얻은 증명 항을 볼 수 있다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp
------
#print test
```

::: TODO
Check these. Vim?
:::
택틱 스크립트는 조금씩 작성할 수 있다. VS Code에서 {kbd}[`Ctrl` `Shift` `Enter`]를 누르면 메시지 창이 열린다. 커서가 택틱 블록 안에 있을 때 이 창에 현재 목표가 표시된다. 증명이 끝나지 않았으면 토큰 {kw}`by` 아래에 빨간 물결선이 나타나고 오류 메시지에 남은 목표가 표시된다.

택틱 명령은 식별자 하나뿐 아니라 여러 부분으로 이루어진 식도 인수로 받을 수 있다. 다음은 앞의 증명을 더 짧게 적은 것이다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp
  exact And.intro hq hp
```

예상대로 정확히 같은 증명 항이 만들어진다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
 apply And.intro hp
 exact And.intro hq hp
------
#print test
```

택틱 적용을 세미콜론으로 이어 한 줄에 여러 개 적을 수 있다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp; exact And.intro hq hp
```

여러 하위 목표를 만들 수 있는 택틱은 그 목표에 태그를 붙이는 경우가 많다. 예를 들어 {leanRef}`apply And.intro` 택틱은 첫 번째 하위 목표에 {goal intro}`left`, 두 번째 하위 목표에 {goal intro}`right`라는 태그를 붙였다. {leanRef}`apply` 택틱은 {leanRef}`And.intro` 선언에 쓰인 매개변수의 이름에서 태그를 알아낸다. {kw}`case`{lit}` <tag> => <tactics>` 표기법을 쓰면 택틱을 구조화할 수 있다. 다음은 이 장의 첫 택틱 증명에 구조를 부여한 예다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case left => exact hp
  case right =>
    apply And.intro
    case left => exact hq
    case right => exact hp
```

:::leanFirst

{leanRef}`case` 표기법을 이용하면 하위 목표 {goal intro2}`left`보다 {goal intro2}`right`를 먼저 해결할 수도 있다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  -- ^ PROOF_STATE: intro2
  case right =>
    apply And.intro
    case left => exact hq
  --          ^ PROOF_STATE: leftBranch
    case right => exact hp
  case left => exact hp
```
:::

Lean은 {leanRef}`case` 블록 안에서 다른 목표를 숨긴다. {leanRef}`case left =>` 뒤의 *증명 상태*(proof state)는 다음과 같다.

```proofState leftBranch
p : Prop
q : Prop
hp : p
hq : q
⊢ q
```

이때 {leanRef}`case`는 선택한 목표에 ‘집중한다’고 말한다. {leanRef}`case` 블록을 끝낼 때 선택한 목표를 완전히 해결하지 못하면 Lean이 오류를 표시한다.

하위 목표가 단순하면 굳이 태그로 선택할 필요는 없지만 증명에 구조를 부여하고 싶을 수 있다. 그럴 때는 Lean이 제공하는 글머리 기호 표기 {lit}`. <tactics>`나 {lit}`· <tactics>`를 쓸 수 있다.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  . exact hp
  . apply And.intro
    . exact hq
    . exact hp
```

# 기본 택틱
%%%
tag := "basic-tactics"
%%%

:::leanFirst
{leanRef}`apply`와 {leanRef}`exact` 외에 가정을 도입하는 {leanRef}`intro`도 유용하다. 다음은 앞 장에서 증명한 명제 논리의 항등식을 택틱으로 다시 증명하는 예다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    apply Or.elim (And.right h)
    . intro hq
      apply Or.inl
      apply And.intro
      . exact And.left h
      . exact hq
    . intro hr
      apply Or.inr
      apply And.intro
      . exact And.left h
      . exact hr
  . intro h
    apply Or.elim h
    . intro hpq
      apply And.intro
      . exact And.left hpq
      . apply Or.inl
        exact And.right hpq
    . intro hpr
      apply And.intro
      . exact And.left hpr
      . apply Or.inr
        exact And.right hpr
```
:::

더 일반적으로 {leanRef}`intro` 명령은 임의의 타입의 변수를 도입하는 데 쓸 수 있다.

```lean
example (α : Type) : α → α := by
  intro a
  exact a

example (α : Type) : ∀ x : α, x = x := by
  intro x
  exact Eq.refl x
```

이 명령으로 변수를 여러 개 도입할 수도 있다.

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intro a b c h₁ h₂
  exact Eq.trans (Eq.symm h₂) h₁
```

:::setup
```
variable {α : Sort u} {p : Prop} {e : p}
```

{leanRef}`apply` 택틱이 함수 적용을 대화형으로 만드는 명령이라면, {leanRef}`intro` 택틱은 함수 추상화, 즉 {lean (type := "∀ (x : α), p")}`fun x => e` 형태의 항을 대화형으로 만드는 명령이다. 람다 추상화 표기법과 마찬가지로 {leanRef}`intro`에서도 {kw}`match`를 암시적으로 쓸 수 있다.
:::

```lean
example (p q : α → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro ⟨w, hpw, hqw⟩
  exact ⟨w, hqw, hpw⟩
```

{kw}`match` 식처럼 대안을 여러 개 제시할 수도 있다.

```lean
example (p q : α → Prop) : (∃ x, p x ∨ q x) → ∃ x, q x ∨ p x := by
  intro
  | ⟨w, Or.inl h⟩ => exact ⟨w, Or.inr h⟩
  | ⟨w, Or.inr h⟩ => exact ⟨w, Or.inl h⟩
```

::::leanFirst
{leanRef}`intros` 택틱은 인수 없이 사용할 수 있다. 이때 Lean이 이름을 골라 도입할 수 있는 변수를 모두 도입한다. 잠시 뒤 예를 살펴본다.

:::leanFirst
{leanRef}`assumption` 택틱은 현재 목표의 문맥에서 가정들을 살펴보고, 결론과 일치하는 가정이 있으면 그것을 적용한다.

```lean
variable (x y z w : Nat)

example (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans h₁
  apply Eq.trans h₂
  assumption   -- applied h₃
```
:::

필요하면 결론에 있는 메타변수도 단일화한다.

```lean
variable (x y z w : Nat)

example (h₁ : x = y) (h₂ : y = z) (h₃ : z = w) : x = w := by
  apply Eq.trans
  assumption      -- solves x = ?b with h₁
  apply Eq.trans
  assumption      -- solves y = ?h₂.b with h₂
  assumption      -- solves z = w with h₃
```

다음 예에서는 {leanRef}`intros` 명령으로 변수 세 개와 가정 두 개를 자동으로 도입한다.

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  assumption
  assumption
```
::::

:::leanFirst
Lean이 자동으로 생성한 이름에는 기본적으로 접근할 수 없다. 택틱 증명이 그런 이름에 의존하지 않도록 해 증명을 더 안정적으로 만들기 위해서다. 다만 {leanRef}`unhygienic` 결합자로 이 제한을 해제할 수 있다.

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by unhygienic
  intros
  apply Eq.trans
  apply Eq.symm
  exact a_2
  exact a_1
```
:::

:::leanFirst
{leanRef}`rename_i`로 문맥에 가장 최근에 추가된, 접근할 수 없는 이름을 바꿀 수도 있다. 다음 예의 택틱 {leanRef}`rename_i h1 _ h2`는 문맥의 마지막 가정 세 개 가운데 두 개의 이름을 바꾼다.

```lean
example : ∀ a b c d : Nat, a = b → a = d → a = c → c = b := by
  intros
  rename_i h1 _ h2
  apply Eq.trans
  apply Eq.symm
  exact h2
  exact h1
```
:::

:::leanFirst
{leanRef}`rfl` 택틱은 반사적인 관계에 정의적으로 같은 인수를 적용한 형태의 목표를 해결한다. 등식 관계는 반사적이다.

```lean
example (y : Nat) : (fun x : Nat => 0) y = 0 := by
  rfl
```
:::

:::leanFirst
{leanRef}`repeat` 결합자는 택틱을 여러 번 적용하는 데 쓸 수 있다.

```lean
example : ∀ a b c : Nat, a = b → a = c → c = b := by
  intros
  apply Eq.trans
  apply Eq.symm
  repeat assumption
```
:::

:::leanFirst
{leanRef}`revert` 택틱도 유용할 때가 있다. 어떤 의미에서는 {leanRef}`intro`의 역연산이다.

```lean
example (x : Nat) : x = x := by
  revert x
  -- ^ PROOF_STATE: afterRevert
  intro y
  -- ^ PROOF_STATE: afterRevertIntro
  rfl
```

{leanRef}`revert x`를 실행한 뒤 증명 상태는 다음과 같다.

```proofState afterRevert
⊢ ∀ (x : Nat), x = x
```

이어서 {leanRef}`intro y`를 실행하면 다음 상태가 된다.

```proofState afterRevertIntro
y : Nat
⊢ y = y
```

:::

가정을 목표로 옮기면 함의가 된다.

```lean
example (x y : Nat) (h : x = y) : y = x := by
  revert h
  -- ^ PROOF_STATE: afterRevertH
  intro h₁
  -- ^ PROOF_STATE: afterRevertHIntro
  -- goal is x y : Nat, h₁ : x = y ⊢ y = x
  apply Eq.symm
  assumption
```

{leanRef}`revert h`를 실행한 뒤 증명 상태는 다음과 같다.

```proofState afterRevertH
x : Nat
y : Nat
⊢ x = y → y = x
```

이어서 {leanRef}`intro h₁`을 실행하면 다음 상태가 된다.

```proofState afterRevertHIntro
x : Nat
y : Nat
h₁ : x = y
⊢ y = x
```

:::leanFirst
{leanRef}`revert`는 문맥에서 지정한 원소뿐 아니라 그 원소에 의존하는 뒤쪽 원소도 모두 목표로 옮긴다. 예를 들어 위 예에서 {leanRef (in := "revert x")}`x`를 목표로 되돌리면 {leanRef}`h`도 함께 옮겨진다.

```lean
example (x y : Nat) (h : x = y) : y = x := by
  revert x
  -- ^ PROOF_STATE: afterRevertXH
  intros
  apply Eq.symm
  assumption
```

{leanRef}`revert x`를 실행한 뒤 목표는 다음과 같다.

```proofState afterRevertXH
y : Nat
⊢ ∀ (x : Nat), x = y → y = x
```

:::

문맥의 원소 여러 개를 한 번에 되돌릴 수도 있다.

```lean
example (x y : Nat) (h : x = y) : y = x := by
  revert x y
  -- ^ PROOF_STATE: revertXY
  intros
  apply Eq.symm
  assumption
```

{leanRef}`revert x y`를 실행한 뒤 목표는 다음과 같다.

```proofState revertXY
⊢ ∀ (x y : Nat), x = y → y = x
```

:::leanFirst
{leanRef}`revert`는 지역 문맥의 원소, 즉 지역 변수나 가정에만 쓸 수 있다. 하지만 목표에 있는 임의의 식을 새 변수로 바꾸려면 {leanRef}`generalize` 택틱을 쓸 수 있다.

```lean (showProofStates := "afterGen afterRevert afterIntro")
example : 3 = 3 := by
  generalize 3 = x
  -- ^ PROOF_STATE: afterGen
  revert x
  -- ^ PROOF_STATE: afterRevert
  intro y
  -- ^ PROOF_STATE: afterIntro
  rfl
```

구체적으로 {leanRef}`generalize`를 실행하면 목표는 다음과 같다.

```proofState afterGen
x : Nat
⊢ x = x
```

:::

위 표기는 {leanRef}`3`을 임의의 변수 {leanRef (in := "revert x")}`x`로 놓아 목표를 일반화한다고 생각하면 기억하기 쉽다. 일반화한 목표가 항상 타당한 것은 아니므로 주의하자. 여기서 {leanRef}`generalize`는 {tactic}`rfl`로 증명할 수 있던 목표를 증명할 수 없는 목표로 바꾼다.

```lean (showProofStates := "afterGen")
example : 2 + 3 = 5 := by
  generalize 3 = x
  -- ^ PROOF_STATE: afterGen
  sorry
```

이 예에서 {leanRef}`sorry` 택틱은 증명 항 {lean}`sorry`에 해당한다. 현재 목표를 닫고 {lean}`sorry`를 사용했다는 일반적인 경고를 표시한다. 이전 목표의 타당성을 유지하기 위해 {leanRef}`generalize` 택틱은 {leanRef}`3`이 {leanRef}`x`로 바뀌었다는 사실을 기록할 수 있다. 이름을 제공하면 {leanRef}`generalize`가 그 이름으로 지역 문맥에 등식을 저장한다.

```lean
example : 2 + 3 = 5 := by
  generalize h : 3 = x
  -- ^ PROOF_STATE: afterGen
  rw [← h]
```

{leanRef}`generalize h : 3 = x`를 실행한 뒤 {leanRef}`h`는 {leanRef}`3 = x`의 증명이다.

```proofState afterGen
x : Nat
h : 3 = x
⊢ 2 + x = 5
```

여기서 재작성 택틱 {leanRef}`rw`는 {leanRef}`h`를 써서 {leanRef}`x`를 다시 {leanRef}`3`으로 바꾼다. {leanRef}`rw` 택틱은 뒤에서 살펴본다.

# 그 밖의 택틱
%%%
tag := "more-tactics"
%%%

:::leanFirst
명제와 데이터를 구성하고 분해하는 데 유용한 택틱이 더 있다. 예를 들어 {leanRef}`p ∨ q` 형태의 목표에는 {leanRef}`apply Or.inl`이나 {leanRef}`apply Or.inr` 같은 택틱을 쓸 수 있다. 거꾸로 논리합을 분해하려면 {leanRef}`cases` 택틱을 사용한다.

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inl hp => apply Or.inr; exact hp
  | inr hq => apply Or.inl; exact hq
```
:::

구문은 {kw}`match` 식의 구문과 비슷하다. 새 하위 목표는 어느 순서로든 해결할 수 있다.

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h with
  | inr hq => apply Or.inl; exact hq
  | inl hp => apply Or.inr; exact hp
```

{leanRef}`with`나 각 경우를 처리하는 택틱을 생략하고, 경우별 구조를 명시하지 않은 {leanRef}`cases` 형태로 쓸 수도 있다.

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  apply Or.inr
  assumption
  apply Or.inl
  assumption
```

경우별 구조를 명시하지 않는 {leanRef}`cases`는 같은 택틱으로 여러 하위 목표를 닫을 수 있을 때 특히 편리하다.

```lean
example (p : Prop) : p ∨ p → p := by
  intro h
  cases h
  repeat assumption
```

결합자 {lit}`tac1 `{tactic}`<;>`{lit}` tac2`를 사용하여 택틱 {lit}`tac1`이 만든 하위 목표 각각에 {lit}`tac2`를 적용할 수도 있다.

```lean
example (p : Prop) : p ∨ p → p := by
  intro h
  cases h <;> assumption
```

:::leanFirst
경우별 구조를 명시하지 않는 {leanRef}`cases` 택틱을 {leanRef}`case`와 {leanRef}`.` 표기법으로 구성할 수도 있다.

```lean
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  . apply Or.inr
    assumption
  . apply Or.inl
    assumption

example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  case inr h =>
    apply Or.inl
    assumption
  case inl h =>
    apply Or.inr
    assumption

example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  cases h
  case inr h =>
    apply Or.inl
    assumption
  . apply Or.inr
    assumption
```
:::


{leanRef}`cases` 택틱으로 논리곱을 분해할 수도 있다.

```lean
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  cases h with
  | intro hp hq => constructor; exact hq; exact hp
  --             ^ PROOF_STATE: afterIntroCase
```


이 예에서는 {leanRef}`cases` 택틱을 적용한 뒤 목표가 하나만 남는다. {leanRef}`h`{lit}`  :  `{leanRef}`p ∧ q`가 두 가정 {leanRef}`hp`{lit}`  :  `{leanRef}`p`와 {leanRef}`hq`{lit}`  :  `{leanRef}`q`로 바뀐다.

```proofState afterIntroCase
case intro
p : Prop
q : Prop
hp : p
hq : q
⊢ q ∧ p
```

{leanRef}`constructor` 택틱은 논리곱의 유일한 생성자인 {lean}`And.intro`를 적용한다.

이 택틱들을 써서 앞 절의 예제를 다음과 같이 다시 쓸 수 있다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h with
    | intro hp hqr =>
      cases hqr
      . apply Or.inl; constructor <;> assumption
      . apply Or.inr; constructor <;> assumption
  . intro h
    cases h with
    | inl hpq =>
      cases hpq with
      | intro hp hq =>
        constructor; exact hp; apply Or.inl; exact hq
    | inr hpr =>
      cases hpr with
      | intro hp hr =>
        constructor; exact hp; apply Or.inr; exact hr
```

{ref "inductive-types"}[귀납적 타입] 장에서 보겠지만 이 택틱들의 적용 범위는 넓다. {leanRef}`cases` 택틱으로 귀납적으로 정의한 타입의 임의의 원소를 분해할 수 있다. {leanRef}`constructor`는 귀납적으로 정의한 타입에서 적용할 수 있는 첫 생성자를 적용한다. 예를 들어 존재 양화사에도 {leanRef}`cases`와 {leanRef}`constructor`를 쓸 수 있다.

```lean
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => constructor; apply Or.inl; exact px
```

여기서 {leanRef}`constructor` 택틱은 존재 주장의 첫 성분인 {leanRef}`x`의 값을 암시적으로 남겨 둔다. 이 값은 나중에 채워야 하는 메타변수로 표현된다. 위 예제에서는 {leanRef}`px`의 타입이 {leanRef}`p x`이므로 택틱 {leanRef}`exact px`가 메타변수에 알맞은 값을 정한다. 존재 양화사의 증인이 되는 값을 명시하려면 대신 {tactic}`exists` 택틱을 쓸 수 있다.

```lean
example (p q : Nat → Prop) : (∃ x, p x) → ∃ x, p x ∨ q x := by
  intro h
  cases h with
  | intro x px => exists x; apply Or.inl; exact px
```

예를 하나 더 살펴보자.

```lean
example (p q : Nat → Prop) : (∃ x, p x ∧ q x) → ∃ x, q x ∧ p x := by
  intro h
  cases h with
  | intro x hpq =>
    cases hpq with
    | intro hp hq =>
      exists x
```

이 택틱은 명제뿐 아니라 데이터에도 쓸 수 있다. 다음 예에서는 곱 타입과 합 타입의 성분을 맞바꾸는 함수를 정의하는 데 사용한다.

```lean
def swap_pair : α × β → β × α := by
  intro p
  cases p
  constructor <;> assumption

def swap_sum : Sum α β → Sum β α := by
  intro p
  cases p
  . apply Sum.inr; assumption
  . apply Sum.inl; assumption
```

변수 이름만 빼면 이 정의들은 앞서 논리곱과 논리합의 대응하는 명제를 증명할 때 쓴 증명과 같다. {leanRef}`cases` 택틱으로 자연수를 경우에 따라 나눌 수도 있다.

```lean
open Nat
example (P : Nat → Prop)
    (h₀ : P 0) (h₁ : ∀ n, P (succ n))
    (m : Nat) : P m := by
  cases m with
  | zero    => exact h₀
  | succ m' => exact h₁ m'
```

{leanRef}`cases` 택틱과 이와 관련된 {tactic}`induction` 택틱은 {ref "tactics-for-inductive-types"}[귀납적 타입을 위한 택틱]에서 더 자세히 다룬다.

:::leanFirst
{leanRef}`contradiction` 택틱은 현재 목표의 가정 중에서 모순을 찾는다.

```lean
example (p q : Prop) : p ∧ ¬ p → q := by
  intro h
  cases h
  contradiction
```
:::

:::leanFirst
택틱 블록에서 {tactic}`match`를 쓸 수도 있다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    match h with
    | ⟨_, Or.inl _⟩ =>
      apply Or.inl; constructor <;> assumption
    | ⟨_, Or.inr _⟩ =>
      apply Or.inr; constructor <;> assumption
  . intro h
    match h with
    | Or.inl ⟨hp, hq⟩ =>
      constructor; exact hp; apply Or.inl; exact hq
    | Or.inr ⟨hp, hr⟩ =>
      constructor; exact hp; apply Or.inr; exact hr
```
:::

:::leanFirst
{leanRef}`intro`와 {tactic}`match`를 결합해 앞 예제를 다음처럼 쓸 수 있다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro
    | ⟨hp, Or.inl hq⟩ =>
      apply Or.inl; constructor <;> assumption
    | ⟨hp, Or.inr hr⟩ =>
      apply Or.inr; constructor <;> assumption
  . intro
    | Or.inl ⟨hp, hq⟩ =>
      constructor; assumption; apply Or.inl; assumption
    | Or.inr ⟨hp, hr⟩ =>
      constructor; assumption; apply Or.inr; assumption
```
:::

# 택틱 증명의 구조
%%%
tag := "structuring-tactic-proofs"
%%%

택틱을 쓰면 증명을 효율적으로 구성할 수 있지만, 명령이 길게 이어지면 논증의 구조가 잘 드러나지 않을 수 있다. 이 절에서는 택틱 방식의 증명에 구조를 부여해 읽기 쉽고 잘 깨지지 않도록 하는 방법을 살펴본다.

:::leanFirst
Lean의 증명 구문에서는 항 방식과 택틱 방식을 섞고 두 방식 사이를 자유롭게 오갈 수 있다. 예를 들어 {leanRef}`apply`와 {leanRef}`exact`는 임의의 항을 받는다. 그 항은 {kw}`have`, {kw}`show` 등을 써서 작성할 수 있다. 반대로 Lean에서 임의의 항을 작성할 때는 언제든 {kw}`by` 블록을 넣어 택틱 모드로 들어갈 수 있다. 다음은 원리를 보여 주기 위한 간단한 예다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro h
  exact
    have hp : p := h.left
    have hqr : q ∨ r := h.right
    show (p ∧ q) ∨ (p ∧ r) by
      cases hqr with
      | inl hq => exact Or.inl ⟨hp, hq⟩
      | inr hr => exact Or.inr ⟨hp, hr⟩
```
:::

다음은 더 자연스러운 예다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h.right with
    | inl hq => exact Or.inl ⟨h.left, hq⟩
    | inr hr => exact Or.inr ⟨h.left, hr⟩
  . intro h
    cases h with
    | inl hpq => exact ⟨hpq.left, Or.inl hpq.right⟩
    | inr hpr => exact ⟨hpr.left, Or.inr hpr.right⟩
```

:::leanFirst
사실 증명 항의 {kw}`show` 식과 비슷한 {tactic}`show` 택틱도 있다. 택틱 모드에 그대로 있으면서 곧 해결할 목표의 타입을 선언하는 역할이다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    cases h.right with
    | inl hq =>
      show (p ∧ q) ∨ (p ∧ r)
      exact Or.inl ⟨h.left, hq⟩
    | inr hr =>
      show (p ∧ q) ∨ (p ∧ r)
      exact Or.inr ⟨h.left, hr⟩
  . intro h
    cases h with
    | inl hpq =>
      show p ∧ (q ∨ r)
      exact ⟨hpq.left, Or.inl hpq.right⟩
    | inr hpr =>
      show p ∧ (q ∨ r)
      exact ⟨hpr.left, Or.inr hpr.right⟩
```
:::

{tactic}`show` 택틱으로 목표를 정의적으로 같은 다른 식으로 바꿀 수도 있다.

```lean
example (n : Nat) : n + 1 = Nat.succ n := by
  show Nat.succ n = Nat.succ n
  rfl
```

{tactic}`have` 택틱도 있다. 증명 항을 작성할 때처럼 새로운 하위 목표를 도입한다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  show (p ∧ q) ∨ (p ∧ r)
  cases hqr with
  | inl hq =>
    have hpq : p ∧ q := And.intro hp hq
    apply Or.inl
    exact hpq
  | inr hr =>
    have hpr : p ∧ r := And.intro hp hr
    apply Or.inr
    exact hpr
```

:::leanFirst
증명 항과 마찬가지로 {tactic}`have` 택틱에서 이름을 생략할 수 있다. 이때 기본 이름인 {leanRef}`this`가 쓰인다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  show (p ∧ q) ∨ (p ∧ r)
  cases hqr with
  | inl hq =>
    have : p ∧ q := And.intro hp hq
    apply Or.inl
    exact this
  | inr hr =>
    have : p ∧ r := And.intro hp hr
    apply Or.inr
    exact this
```
:::

:::leanFirst
{tactic}`have` 택틱에서 타입을 생략할 수도 있다. 예를 들어 {lit}`have hp := h.left`와 {lit}`have hqr := h.right`라고 쓸 수 있다. 이 표기에서는 타입과 이름을 모두 생략할 수 있으며, 그러면 새로 도입한 사실에 {leanRef}`this`라는 이름이 붙는다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro ⟨hp, hqr⟩
  cases hqr with
  | inl hq =>
    have := And.intro hp hq
    apply Or.inl; exact this
  | inr hr =>
    have := And.intro hp hr
    apply Or.inr; exact this
```
:::

Lean에는 {tactic}`have` 택틱과 비슷한 {tactic}`let` 택틱도 있다. 보조 사실 대신 지역 정의를 도입한다. 증명 항의 {kw}`let`에 해당하는 택틱이다.

```lean
example : ∃ x, x + 2 = 8 := by
  let a : Nat := 3 * 2
  exists a
```

{tactic}`have`와 마찬가지로 {lit}`let a := 3 * 2`로 타입을 명시하지 않을 수 있다. {tactic}`let`과 {tactic}`have`의 차이는 {tactic}`let`이 문맥에 지역 정의를 도입하므로 증명 도중 그 지역 선언의 정의를 펼칠 수 있다는 점이다.

{leanRef}`.`으로 중첩된 택틱 블록을 만들어 보았다. 중첩 블록에서 Lean은 첫 목표에 집중하며, 블록이 끝날 때 그 목표가 완전히 해결되지 않으면 오류를 표시한다. 이 기능은 하나의 택틱이 도입한 여러 하위 목표의 증명을 구분해 보여 주는 데 도움이 된다. {leanRef}`.` 표기법은 공백에 민감하며 들여쓰기를 보고 택틱 블록이 끝나는지 판단한다. 중괄호와 세미콜론으로 택틱 블록을 만들 수도 있다.

```lean
example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  { intro h;
    cases h.right;
    { show (p ∧ q) ∨ (p ∧ r);
      exact Or.inl ⟨h.left, ‹q›⟩ }
    { show (p ∧ q) ∨ (p ∧ r);
      exact Or.inr ⟨h.left, ‹r›⟩ } }
  { intro h;
    cases h;
    { show p ∧ (q ∨ r);
      rename_i hpq;
      exact ⟨hpq.left, Or.inl hpq.right⟩ }
    { show p ∧ (q ∨ r);
      rename_i hpr;
      exact ⟨hpr.left, Or.inr hpr.right⟩ } }
```

들여쓰기는 증명을 구조화하는 데 유용하다. 택틱 하나가 하위 목표를 여러 개 남길 때마다 각 목표를 블록으로 묶어 들여쓰면 서로 구분할 수 있다. 예를 들어 정리 {lit}`foo`를 한 목표에 적용해서 네 하위 목표가 생기면, 증명은 다음과 같이 구성할 수 있다.

```
  apply foo
  . <proof of first goal>
  . <proof of second goal>
  . <proof of third goal>
  . <proof of final goal>
```

또는 다음과 같이 쓸 수 있다.

```
  apply foo
  case <tag of first goal>  => <proof of first goal>
  case <tag of second goal> => <proof of second goal>
  case <tag of third goal>  => <proof of third goal>
  case <tag of final goal>  => <proof of final goal>
```

또는 다음과 같이 쓸 수 있다.

```
  apply foo
  { <proof of first goal>  }
  { <proof of second goal> }
  { <proof of third goal>  }
  { <proof of final goal>  }
```

# 택틱 결합자
%%%
tag := "tactic-combinators"
%%%

*택틱 결합자*(tactic combinator)는 기존 택틱에서 새 택틱을 만드는 연산이다. {kw}`by` 블록에는 택틱을 순서대로 실행하는 *순차 실행 결합자*(sequencing combinator)가 이미 암시되어 있다.

```lean
example (p q : Prop) (hp : p) : p ∨ q :=
  by apply Or.inl; assumption
```

여기서 {leanRef}`apply Or.inl; assumption`은 먼저 {leanRef}`apply Or.inl`을 적용하고 이어서 {leanRef}`assumption`을 적용하는 택틱 하나와 같은 방식으로 동작한다.

{lit}`t₁ `{tactic}`<;>`{lit}` t₂`에서 연산자 {leanRef}`<;>`는 순차 결합을 _병렬로_ 수행하는 방식을 제공한다. 먼저 {lit}`t₁`을 현재 목표에 적용하고, 이어서 그 결과로 생긴 _모든_ 하위 목표에 {lit}`t₂`를 적용한다.

```lean
example (p q : Prop) (hp : p) (hq : q) : p ∧ q :=
  by constructor <;> assumption
```

생긴 목표를 한꺼번에 같은 방식으로 끝낼 수 있거나, 적어도 모두 같은 방식으로 증명을 진전시킬 수 있을 때 특히 유용하다.

{tactic}`first`{lit}` | t₁ | t₂ | ... | tₙ`은 어느 하나가 성공할 때까지 각 {lit}`tᵢ`를 차례로 적용한다. 모두 성공하지 못하면 실패한다.

```lean
example (p q : Prop) (hp : p) : p ∨ q := by
  first | apply Or.inl; assumption | apply Or.inr; assumption

example (p q : Prop) (hq : q) : p ∨ q := by
  first | apply Or.inl; assumption | apply Or.inr; assumption
```

첫 예에서는 왼쪽 분기가, 두 번째 예에서는 오른쪽 분기가 성공한다. 이어지는 세 예에서는 같은 복합 택틱이 모두 성공한다.

```lean
example (p q r : Prop) (hp : p) : p ∨ q ∨ r := by
  repeat (first | apply Or.inl; assumption | apply Or.inr | assumption)

example (p q r : Prop) (hq : q) : p ∨ q ∨ r := by
  repeat (first | apply Or.inl; assumption | apply Or.inr | assumption)

example (p q r : Prop) (hr : r) : p ∨ q ∨ r := by
  repeat (first | apply Or.inl; assumption | apply Or.inr | assumption)
```

이 택틱은 우선 가정으로 논리합의 왼쪽을 곧바로 증명하려 한다. 실패하면 논리합의 오른쪽에 집중하려 하고, 그마저 실패하면 가정으로 목표를 해결하는 택틱을 실행한다.

:::leanFirst
지금까지 본 것처럼 택틱은 실패할 수 있다. _first_ 결합자는 택틱이 실패해야 되돌아가 다음 택틱을 시도한다. {leanRef}`try` 결합자는 아무 일도 하지 않는 경우까지 포함해 항상 성공하는 택틱을 만든다. {tactic}`try`{lit}` t`는 {lit}`t`를 실행하고, {lit}`t`가 실패해도 성공을 보고한다. 이는 {tactic}`first`{lit}` | t | `{tactic}`skip`과 같다. 여기서 {tactic}`skip`은 아무 일도 하지 않고 성공하는 택틱이다. 다음 예에서 두 번째 {leanRef}`constructor`는 논리곱의 오른쪽 성분 {leanRef}`q ∧ r`에는 성공하지만 왼쪽 성분에는 실패한다. 논리곱과 논리합이 오른쪽부터 묶인다는 점을 떠올려 보자. {leanRef}`try` 택틱을 쓰면 이 순차 결합이 성공한다.

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor <;> (try constructor) <;> assumption
```
:::

주의하라. {tactic}`repeat`{lit}` (`{tactic}`try`{lit}` t)`에서 안쪽 택틱은 절대 실패하지 않으므로 실행이 끝없이 반복된다.

증명에는 해결하지 않은 목표가 여러 개 남아 있는 경우가 많다. 하나의 택틱을 여러 목표에 적용할 때 병렬 순차 결합을 쓸 수도 있고 다른 방법도 쓸 수 있다. 예를 들어 {tactic}`all_goals`{lit}` t`는 열린 모든 목표에 {lit}`t`를 적용한다.

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor
  all_goals (try constructor)
  all_goals assumption
```

이 경우에는 {tactic}`any_goals` 택틱이 더 안정적이다. {tactic}`all_goals`와 비슷하지만, 주어진 택틱이 적어도 하나의 목표에서 성공하면 성공한다.

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := by
  constructor
  any_goals constructor
  any_goals assumption
```

아래 {kw}`by` 블록의 첫 택틱은 논리곱을 반복해서 분해한다.

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) :
      p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by
  repeat (any_goals constructor)
  all_goals assumption
```

실제로 택틱 전체를 한 줄로 줄일 수 있다.

```lean
example (p q r : Prop) (hp : p) (hq : q) (hr : r) :
      p ∧ ((p ∧ q) ∧ r) ∧ (q ∧ r ∧ p) := by
  repeat (any_goals (first | constructor | assumption))
```

결합자 {tactic}`focus`{lit}` t`는 다른 목표를 잠시 숨겨 {lit}`t`가 현재 목표에만 영향을 주도록 한다. 평소에 {lit}`t`가 현재 목표에만 영향을 준다면 {tactic}`focus`{lit}` (`{tactic}`all_goals`{lit}` t)`는 {lit}`t`와 같은 효과를 낸다.

# 재작성
%%%
tag := "rewriting"
%%%

{tactic}`rw`와 {tactic}`simp` 택틱은 {ref "calculational-proofs"}[계산식 증명]에서 간단히 소개했다. 이 절과 다음 절에서는 두 택틱을 더 자세히 살펴본다.

:::setup
```
variable (x y : α) (h : x = y)
theorem add_comm : ∀ (x y : Nat), x + y = y + x := by omega
```

{tactic}`rw` 택틱은 목표와 가정에 대입을 적용하는 기본 도구다. 이 도구를 사용하면 등식을 편리하고 효율적으로 다룰 수 있다. 가장 기본적인 형태는 {tactic}`rw`{lit}` [t]`이며, {lit}`t`는 그 타입이 등식을 주장하는 항이다. 예를 들어 {lit}`t`는 문맥에서 가정 {lean}`h : x = y`일 수 있다. {lean}`add_comm : ∀ x y, x + y = y + x`처럼 일반적인 보조정리를 주면 재작성 택틱은 알맞은 {lean}`x`와 {lean}`y`를 찾아 넣으려 한다. 구체적인 등식이나 일반적인 등식을 주장하는 복합적인 항도 줄 수 있다. 다음 예에서는 이 기본 형태로 가정을 써서 목표를 재작성한다.

:::

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  rw [h₂] -- replace k with 0
  rw [h₁] -- replace f 0 with 0
```

:::setup
```
variable (t : α)
```

위 예에서 첫 번째 {leanRef}`rw`는 목표 {leanRef}`f k = 0`에서 {leanRef}`k`를 {leanRef}`0`으로 바꾼다. 두 번째는 {leanRef}`f 0`을 {leanRef}`0`으로 바꾼다. 이 택틱은 {lean}`t = t` 형태의 목표를 자동으로 닫는다. 다음은 복합적인 식을 이용한 재작성의 예다.
:::

```lean
example (x y : Nat) (p : Nat → Prop) (q : Prop) (h : q → x = y)
        (h' : p y) (hq : q) : p x := by
  rw [h hq]; assumption
```

여기서 {leanRef}`h hq`로 등식 {leanRef}`x = y`를 얻는다.

{tactic}`rw`{lit}` [t_1, ..., t_n]`으로 재작성을 여러 번 이어 할 수 있다. 이는 {tactic}`rw`{lit}` [t_1]; ...; `{tactic}`rw`{lit}` [t_n]`을 줄여 쓴 것이다. 앞 예를 다음과 같이 쓸 수 있다.

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  rw [h₂, h₁]
```

기본적으로 {leanRef}`rw`는 등식을 정방향으로 사용한다. 등식의 왼쪽과 일치하는 식을 찾아 오른쪽으로 바꾼다. {lit}`←t` 표기를 쓰면 등식 {lit}`t`를 반대 방향으로 적용하도록 지정할 수 있다.

```lean
variable (a b : Nat) (f : Nat → Nat)

example (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
  rw [←h₁, h₂]
```

이 예에서 항 {leanRef}`←h₁`은 재작성기에 {leanRef}`b`를 {leanRef}`a`로 바꾸라고 지시한다. 편집기에서 왼쪽 화살표는 {kbd}`\l`로 입력한다. 같은 뜻의 ASCII 표기 {lit}`<-`를 써도 된다.

항등식의 왼쪽이 대상 식에 있는 여러 부분항과 일치할 수 있다. 이 경우 {tactic}`rw`는 항을 훑다가 맨 처음 찾은 일치 항을 선택한다. 다른 부분항을 바꾸려면 인수를 추가로 제공해 원하는 부분항을 지정할 수 있다.

```lean
example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b, ← Nat.add_assoc]

example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm b]

example (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm _ b]
```

:::TODO
Get the intermediate proof states from `rw` into the reference ring to help these examples be better
:::

위 첫 예의 첫 단계에서는 {leanRef}`a + b + c`를 {leanRef}`a`{lit}` + (`{leanRef}`b + c`{lit}`)`로 재작성한다. 다음 단계에서는 항 {leanRef}`b + c`에 교환법칙을 적용한다. 인수를 지정하지 않으면 택틱은 {leanRef}`a`{lit}` + (`{leanRef}`b + c`{lit}`)`를 {lit}`(`{leanRef}`b + c`{lit}`) + `{leanRef}`a`로 바꾼다. 마지막 단계에서는 결합법칙을 반대 방향으로 적용해 {leanRef}`a`{lit}` + (`{leanRef}`c`{lit}`  +  `{leanRef}`b`{lit}`)`를 {leanRef}`a + c + b`로 바꾼다. 다음 두 예에서는 결합법칙을 적용해 양변의 괄호를 오른쪽으로 옮긴 뒤 {leanRef}`b`와 {leanRef}`c`를 맞바꾼다. 마지막 예에서는 {leanRef}`Nat.add_comm`의 두 번째 인수를 지정하여 오른쪽 변에서 재작성하도록 했다.

기본적으로 {leanRef}`rw` 택틱은 목표에만 적용된다. {tactic}`rw`{lit}`  [t]  `{kw}`at`{lit}` h`로 쓰면 지정한 가정에 재작성을 적용한다.

```lean
example (f : Nat → Nat) (a : Nat) (h : a + 0 = 0) : f a = f 0 := by
  rw [Nat.add_zero] at h
  rw [h]
```

첫 단계 {leanRef}`rw [Nat.add_zero] at h`는 가정 {leanRef}`a + 0 = 0`을 {leanRef}`a = 0`으로 바꾼다. 이어서 새 가정 {leanRef}`a = 0`을 사용해 목표를 {leanRef}`f 0`{lit}`  =  `{leanRef}`f 0`으로 바꾼다.

:::leanFirst
{leanRef}`rw` 택틱은 명제에만 쓸 수 있는 것이 아니다. 다음 예에서는 {tactic}`rw`{lit}`  [h]  `{kw}`at`{lit}` t`로 가정 {leanRef}`t : Tuple α n`을 {leanRef}`t : Tuple α`{lit}` 0`으로 재작성한다.

```lean
def Tuple (α : Type) (n : Nat) :=
  { as : List α // as.length = n }

example (n : Nat) (h : n = 0) (t : Tuple α n) : Tuple α 0 := by
  rw [h] at t
  exact t
```
:::

# 단순화기 사용하기
%%%
tag := "using-the-simplifier"
%%%

{tactic}`rw`는 목표의 특정 부분을 바꾸는 데 알맞고, 단순화기는 더 폭넓은 자동화 기능을 제공한다. Lean 라이브러리의 여러 항등식에 {attr}`[simp]` *속성*(attribute)이 붙어 있다. {tactic}`simp` 택틱은 이 항등식들을 써서 식의 부분항을 반복해서 재작성한다.

```lean
example (x y z : Nat) : (x + 0) * (0 + y * 1 + z * 0) = x * y := by
  simp

example (x y z : Nat) (p : Nat → Prop) (h : p (x * y))
        : p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp; assumption
```

첫 예에서는 0과 1에 관한 일반적인 항등식으로 목표에 있는 등식의 왼쪽을 단순화한다. 목표는 {leanRef}`x * y`{lit}`  =  `{leanRef}`x * y`로 줄어들고, {leanRef}`simp`가 반사성을 적용해 해결한다. 두 번째 예에서 {leanRef}`simp`는 목표를 {leanRef}`p (x * y)`로 단순화하며, 이때 가정 {leanRef}`h`로 목표를 해결할 수 있다. 리스트를 쓰는 예를 더 살펴보자.

```lean
open List

example (xs : List Nat)
        : reverse (xs ++ [1, 2, 3]) = [3, 2, 1] ++ reverse xs := by
  simp

example (xs ys : List α)
        : length (reverse (xs ++ ys)) = length xs + length ys := by
  simp [Nat.add_comm]
```

{leanRef}`rw`와 마찬가지로 {leanRef}`at` 키워드를 써서 가정을 단순화할 수 있다.

```lean
example (x y z : Nat) (p : Nat → Prop)
        (h : p ((x + 0) * (0 + y * 1 + z * 0))) : p (x * y) := by
  simp at h; assumption
```

또한 별표를 *와일드카드*(wildcard)로 써서 모든 가정과 목표를 단순화할 수 있다.

```lean
attribute [local simp] Nat.mul_comm Nat.mul_assoc Nat.mul_left_comm
attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm

example (w x y z : Nat) (p : Nat → Prop)
        (h : p (x * y + z * w * x)) : p (x * w * z + y * x) := by
  simp at *; assumption

example (x y z : Nat) (p : Nat → Prop)
        (h₁ : p (1 * x + y)) (h₂ : p (x * z * 1))
        : p (y + 0 + x) ∧ p (z * x) := by
  simp at * <;> constructor <;> assumption
```

:::setup
```
variable (x y z : Nat)
```

자연수의 곱셈처럼 교환법칙과 결합법칙을 만족하는 연산의 경우, 단순화기는 두 성질과 _왼쪽 교환법칙_을 사용해 식을 재작성한다. 곱셈의 왼쪽 교환법칙은 {lean}`x * (y * z) = y * (x * z)`로 표현한다. 수식어 {leanRef}`local`은 현재 파일이나 섹션 또는 이름 공간 안에서 이 규칙을 사용하도록 지정한다. 교환법칙이나 왼쪽 교환법칙을 반복하면 끝없이 적용될 수 있어 문제가 될 것처럼 보인다. 하지만 단순화기는 인수 순서를 바꾸는 항등식을 알아내고 *순서에 따른 재작성*(ordered rewriting)이라는 기법을 쓴다. 즉, Lean 내부에서 항의 순서를 정해 두고 그 순서가 감소할 때만 항등식을 적용한다. 위의 세 항등식을 사용하면 식에 있는 모든 괄호가 오른쪽부터 묶이고, 식들이 일정한 순서로 정렬된다. 그 순서 자체는 어느 정도 임의적이다. 그러면 결합법칙과 교환법칙에 따라 동등한 두 식은 같은 표준형으로 재작성된다.
:::

```lean
attribute [local simp] Nat.mul_comm Nat.mul_assoc Nat.mul_left_comm
attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm
------
example (w x y z : Nat) (p : Nat → Prop)
        : x * y + z * w * x = x * w * z + y * x := by
  simp

example (w x y z : Nat) (p : Nat → Prop)
        (h : p (x * y + z * w * x)) : p (x * w * z + y * x) := by
  simp; simp at h; assumption
```

{tactic}`rw`처럼 {tactic}`simp`에 사용할 사실의 목록을 줄 수 있다. 일반적인 보조정리, 지역 가정, 펼칠 정의, 복합적인 식이 그 예다. {tactic}`simp` 택틱도 {tactic}`rewrite`처럼 {lit}`←t` 표기를 인식한다. 이렇게 지정한 규칙은 항을 단순화하는 데 쓰는 항등식 모음에 추가된다.

```lean
def f (m n : Nat) : Nat :=
  m + n + m

example {m n : Nat} (h : n = 1) (h' : 0 = m) : (f m n) = n := by
  simp [h, ←h', f]
```

지역 가정을 사용해 목표를 단순화하는 방식이 흔히 쓰인다.

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  simp [h₁, h₂]
```

:::leanFirst
단순화할 때 지역 문맥의 모든 가정을 쓰려면 와일드카드 {leanRef}`*`를 사용할 수 있다.

```lean
variable (k : Nat) (f : Nat → Nat)

example (h₁ : f 0 = 0) (h₂ : k = 0) : f k = 0 := by
  simp [*]
```
:::

다른 예를 보자.

```lean
example (u w x y z : Nat) (h₁ : x = y + z) (h₂ : w = u + x)
        : w = z + y + u := by
  simp [*, Nat.add_comm]
```

:::leanFirst
단순화기는 명제도 재작성한다. 예를 들어 가정 {leanRef (in := "p ∧ q")}`p`를 이용해 {leanRef}`p ∧ q`를 {leanRef (in := "p ∨ q")}`q`로, {leanRef}`p ∨ q`를 {lean}`True`로 재작성한다. 그런 다음 이를 곧바로 증명한다. 이런 재작성을 반복하면 복잡한 명제 추론도 수행할 수 있다.

```lean
example (p q : Prop) (hp : p) : p ∧ q ↔ q := by
  simp [*]

example (p q : Prop) (hp : p) : p ∨ q := by
  simp [*]

example (p q r : Prop) (hp : p) (hq : q) : p ∧ (q ∨ r) := by
  simp [*]
```
:::

다음 예에서는 모든 가정을 단순화한 다음 단순화한 가정으로 목표를 증명한다.

```lean
set_option linter.unusedVariables false
------
example (u w x x' y y' z : Nat) (p : Nat → Prop)
        (h₁ : x + 0 = x') (h₂ : y + 0 = y')
        : x + y + 0 = x' + y' := by
  simp at *
  simp [*]
```

단순화기는 라이브러리가 발전함에 따라 기능도 함께 늘릴 수 있다는 점에서 특히 유용하다. 예를 들어 입력 리스트 뒤에 그 역순을 이어 붙여 대칭으로 만드는 연산을 정의해 보자.

```lean
def mk_symm (xs : List α) :=
  xs ++ xs.reverse
```

:::leanFirst
임의의 리스트 {leanRef (in := "mk_symm xs")}`xs`에 대해 {leanRef}`(mk_symm xs).reverse`는 {leanRef}`mk_symm xs`와 같다. 정의를 펼치면 쉽게 증명할 수 있다.

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]
```
:::

이제 이 정리를 이용해 새로운 결과를 증명할 수 있다.

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
theorem reverse_mk_symm (xs : List α)
       : (mk_symm xs).reverse = mk_symm xs := by
 simp [mk_symm]
------
example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp [reverse_mk_symm]

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp [reverse_mk_symm] at h; assumption
```

보통 이런 경우에는 {leanRef}`reverse_mk_symm`을 사용하는 것이 적절하므로 사용자가 매번 명시할 필요가 없으면 좋다. 정리를 정의할 때 *단순화 규칙*(simplification rule)으로 표시하면 된다.

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
@[simp] theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
```

표기 {leanRef}`@[simp]`는 {leanRef}`reverse_mk_symm`에 {attr}`[simp]` 속성을 부여한다. 더 명시적으로 다음과 같이 쓸 수도 있다.

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

attribute [simp] reverse_mk_symm

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
```

정리를 선언한 뒤 언제든 이 속성을 붙일 수도 있다.

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp [reverse_mk_symm]

attribute [simp] reverse_mk_symm

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
```

:::leanFirst
한 번 붙인 속성을 영구적으로 제거할 수는 없다. 속성을 부여한 파일을 가져오는 모든 파일에서 그 속성이 유지된다. {ref "attributes"}[속성]에서 더 자세히 살펴보겠지만, 수식어 {leanRef}`local`로 속성의 범위를 현재 파일이나 섹션으로 제한할 수 있다.

```lean
def mk_symm (xs : List α) :=
 xs ++ xs.reverse
------
theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

section
attribute [local simp] reverse_mk_symm

example (xs ys : List Nat)
        : (xs ++ mk_symm ys).reverse = mk_symm ys ++ xs.reverse := by
  simp

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption
end
```
:::

섹션 밖에서 단순화기는 더 이상 {leanRef}`reverse_mk_symm`을 기본적으로 사용하지 않는다.

{leanRef}`simp`에서 규칙 목록을 명시하는 옵션과 {leanRef}`at`으로 위치를 지정하는 옵션을 함께 쓸 수 있다. 다만 적는 순서는 정해져 있다. 편집기에서 커서를 {leanRef}`simp` 식별자 위에 놓으면 해당 문서 문자열에서 올바른 순서를 확인할 수 있다.

:::leanFirst
유용한 수식어가 두 개 더 있다. 기본적으로 {leanRef}`simp`는 {attr}`[simp]` 속성이 붙은 모든 정리를 사용한다. {leanRef}`simp only`라고 쓰면 이 기본 규칙들을 제외하고 명시적으로 고른 규칙만 사용할 수 있다. 아래 예에서는 빼기 기호와 {leanRef}`only`를 사용해 {leanRef}`reverse_mk_symm`을 적용하지 못하도록 한다.

```lean
def mk_symm (xs : List α) :=
  xs ++ xs.reverse
@[simp] theorem reverse_mk_symm (xs : List α)
        : (mk_symm xs).reverse = mk_symm xs := by
  simp [mk_symm]

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p (mk_symm ys ++ xs.reverse) := by
  simp at h; assumption

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p ((mk_symm ys).reverse ++ xs.reverse) := by
  simp [-reverse_mk_symm] at h; assumption

example (xs ys : List Nat) (p : List Nat → Prop)
        (h : p (xs ++ mk_symm ys).reverse)
        : p ((mk_symm ys).reverse ++ xs.reverse) := by
  simp only [List.reverse_append] at h; assumption
```
:::

{leanRef}`simp`에는 설정 옵션이 많다. 예를 들어 다음과 같이 문맥을 고려하는 단순화를 켤 수 있다.

```lean
example : if x = 0 then y + x = y else x ≠ 0 := by
  simp +contextual
```

{leanRef}`+contextual`을 사용하면 {leanRef}`simp` 택틱은 {leanRef}`y + x = y`를 단순화할 때 {leanRef}`x = 0`이라는 사실을, 다른 분기를 단순화할 때는 {leanRef}`x ≠ 0`이라는 사실을 활용한다. 다른 예를 살펴보자.

```lean
example : ∀ (x : Nat) (h : x = 0), y + x = y := by
  simp +contextual
```

:::leanFirst
또 다른 유용한 설정 옵션은 산술 단순화를 켜는 {leanRef}`+arith`다.

```lean
example : 0 < 1 + x ∧ x + y + 2 ≥ y + 1 := by
  simp +arith
```
:::

# split 택틱
%%%
tag := "split-tactic"
%%%

::::leanFirst


{leanRef}`split` 택틱은 중첩된 {kw}`if`-{kw}`then`-{kw}`else` 식과 {kw}`match` 식을 경우별로 나누는 데 유용하다. 경우가 $`n`개인 {kw}`match` 식에 {leanRef}`split`을 적용하면 하위 목표가 최대 $`n`개 생긴다. 다음 예를 보자.


```lean
def f (x y z : Nat) : Nat :=
  match x, y, z with
  | 5, _, _ => y
  | _, 5, _ => y
  | _, _, 5 => y
  | _, _, _ => 1

example (x y z : Nat) : x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w → f x y w = 1 := by
  intros
  simp [f]
  split
  . contradiction
  . contradiction
  . contradiction
  . rfl
```
::::

위의 택틱 증명을 다음과 같이 줄일 수 있다.

```lean
def f (x y z : Nat) : Nat :=
 match x, y, z with
 | 5, _, _ => y
 | _, 5, _ => y
 | _, _, 5 => y
 | _, _, _ => 1
------
example (x y z : Nat) :
  x ≠ 5 → y ≠ 5 → z ≠ 5 → z = w →
  f x y w = 1 := by
  intros; simp [f]; split <;> first | contradiction | rfl
```

{leanRef}`split <;> first | contradiction | rfl`은 먼저 {leanRef}`split` 택틱을 적용한다. 생긴 목표 각각에 {leanRef}`contradiction`을 시도하고, {leanRef}`contradiction`이 실패하면 {leanRef}`rfl`을 시도한다. {leanRef}`simp`처럼 {leanRef}`split`도 특정 가정에 적용할 수 있다.

```lean
def g (xs ys : List Nat) : Nat :=
  match xs, ys with
  | [a, b], _ => a+b+1
  | _, [b, _] => b+1
  | _, _      => 1

example (xs ys : List Nat) (h : g xs ys = 0) : False := by
  simp [g] at h; split at h <;> simp +arith at h
```

# 택틱 확장하기
%%%
tag := "extensible-tactics"
%%%

:::leanFirst
다음 예에서는 {leanRef}`syntax` 명령으로 표기 {leanRef}`triv`를 정의한다. 이어서 {leanRef}`macro_rules` 명령으로 {leanRef}`triv`를 쓸 때 수행할 동작을 정한다. 전개 규칙을 여러 개 제시하면 택틱 인터프리터가 하나가 성공할 때까지 차례로 시도한다.

```lean
-- Define a new tactic notation
syntax "triv" : tactic

macro_rules
  | `(tactic| triv) => `(tactic| assumption)

example (h : p) : p := by
  triv

-- You cannot prove the following theorem using `triv`
-- example (x : α) : x = x := by
--  triv

-- Let's extend `triv`. The tactic interpreter
-- tries all possible macro extensions for `triv` until one succeeds
macro_rules
  | `(tactic| triv) => `(tactic| rfl)

example (x : α) : x = x := by
  triv

example (x : α) (h : p) : x = x ∧ p := by
  apply And.intro <;> triv

-- We now add a (recursive) extension
macro_rules | `(tactic| triv) => `(tactic| apply And.intro <;> triv)

example (x : α) (h : p) : x = x ∧ p := by
  triv
```
:::

# 연습문제
%%%
tag := none
xrefTag := some (.provided "Lean-4___-_________-______-______--Tactics--Exercises")
%%%

1. {ref "propositions-and-proofs"}[명제와 증명]과 {ref "quantifiers-and-equality"}[양화사와 등식]의 연습문제로 돌아가, 가능한 한 많이 택틱 증명으로 다시 풀어 보라. 필요에 따라 {tactic}`rw`와 {tactic}`simp`도 써 보라.

2. 택틱 결합자를 사용해 다음 정리를 한 줄로 증명하라.

```lean
example (p q r : Prop) (hp : p)
        : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
  sorry
```
