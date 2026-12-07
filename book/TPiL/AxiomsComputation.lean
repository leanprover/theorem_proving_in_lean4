-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre Manual
open TPiL

#doc (Manual) "공리와 계산" =>
%%%
tag := "axioms-and-computation"
file := "Axioms-and-Computation"
%%%

Lean에 구현한 구성 계산법에는 의존 함수 타입과 귀납적 타입이 있으며, 유니버스 계층의 맨 아래에 {tech (key := "impredicative")}[비서술적]이고 {tech (key := "proof irrelevance")}[증명 무관한] {lean}`Prop`가 있다. 이 장에서는 귀납적 구성 계산법(CIC)에 공리와 규칙을 더하는 방법을 살펴본다. 기초 체계를 확장하면 증명할 수 있는 정리가 늘어나고 원래 증명할 수 있던 정리도 더 쉽게 증명할 수 있어 편리하다. 하지만 공리의 타당성 여부를 넘어 다른 부작용이 생길 수 있다. 특히 공리 사용이 정의와 정리의 *계산 내용*(computational content)에 어떤 영향을 주는지 이 장에서 살펴본다.

Lean은 계산적 추론과 고전적 추론을 모두 지원하도록 설계되었다. 원한다면 *계산적으로 순수한*(computationally pure) 부분만 쓸 수 있다. 이 부분에서는 닫힌 식이 표준적인 *정규형*(normal form)으로 평가됨을 보장한다. 예를 들어 타입이 {lean}`Nat`인 계산적으로 순수한 닫힌 식은 모두 수 리터럴로 축약된다.

Lean 표준 라이브러리는 추가 공리인 명제 외연성과 몫 구성을 정의하며, 몫 구성에서 함수 외연성 원리가 따라온다. 예를 들어 이러한 확장으로 집합이나 유한 집합의 이론을 전개한다. 아래에서 보겠지만 이런 정리를 사용하면 Lean 커널에서 평가가 막혀 타입이 {lean}`Nat`인 닫힌 항조차 수 리터럴로 평가되지 않을 수 있다. 하지만 Lean은 정의를 실행 가능한 코드로 컴파일할 때 타입과 명제 정보를 지운다. 이 공리들이 더하는 것은 새 명제뿐이므로 그런 계산적 해석과 양립할 수 있다. 계산을 중시하는 사용자도 계산에 대해 추론할 때 고전적인 배중률을 쓰고 싶을 수 있다. 배중률 역시 커널에서 평가를 막지만 컴파일한 코드와는 양립한다.

표준 라이브러리는 계산적 해석과 양립하기 어려운 선택 원리도 정의한다. 어떤 데이터의 존재를 주장하는 명제에서 마치 마술처럼 ‘데이터’를 꺼내기 때문이다. 이 원리는 일부 고전적 구성에 꼭 필요하며 필요할 때 불러올 수 있다. 하지만 이를 사용해 데이터를 만드는 식에는 계산 내용이 없다. Lean에서는 그런 정의에 {kw}`noncomputable`을 표시해야 한다.

Diaconescu의 정리로 알려진 방법을 쓰면 명제 외연성, 함수 외연성, 선택 원리에서 배중률을 이끌어 낼 수 있다. 다만 위에서 언급했듯 배중률과 다른 고전적 원리를 데이터를 만드는 데 쓰지만 않으면 컴파일과 양립한다.

정리하면 표준 라이브러리는 유니버스, 의존 함수 타입 및 귀납적 타입의 기초 체계 위에 다음 세 요소를 추가한다.

- 명제 외연성 공리
- 함수 외연성을 함의하는 몫 구성
- 존재 명제에서 데이터를 만드는 선택 원리

앞의 둘은 Lean에서 정규화를 막지만 코드 생성과 양립한다. 세 번째는 계산적으로 해석하기 어렵다. 아래에서 더 정확하게 살펴본다.

# 역사적·철학적 배경
%%%
tag := "historical-and-philosophical-context"
%%%

:::setup
```
variable (x : α) (y : β)
```

수학은 그 역사의 대부분 동안 본질적으로 계산에 관한 학문이었다. 기하학은 기하학적 대상의 작도를 다뤘고, 대수학은 연립 방정식을 푸는 알고리즘을 연구했다. 해석학은 시간이 흐르면서 변하는 시스템의 앞으로의 동작을 계산하는 수단을 제공했다. ‘모든 {lean}`x`에 대해 어떤 {lean}`y`가 존재하여 …’라는 정리의 증명에서, 주어진 {lean}`x`에 대해 그러한 {lean}`y`를 계산하는 알고리즘을 얻는 일은 보통 어렵지 않았다.
:::

하지만 19세기에 수학적 논증이 더 복잡해지면서, 수학자들은 알고리즘에 관한 정보를 드러내지 않고 대상의 표현 방식은 추상화한 설명을 사용하는 새로운 추론 방식을 발전시켰다. 계산의 세부 사항에 얽매이지 않으면서 강력한 ‘개념적’ 이해를 얻으려는 것이었다. 그 결과 직접 계산하는 뜻으로 읽으면 명백히 _거짓_인 수학 정리도 받아들이게 되었다.

오늘날에도 수학에서 계산이 중요하다는 데는 대체로 의견이 일치한다. 하지만 계산을 어떻게 다루는 것이 가장 좋은가에 대해서는 관점이 갈린다. _구성적_ 관점에서는 수학을 그 계산적 뿌리에서 분리하는 것이 잘못이며, 의미 있는 수학 정리에는 모두 직접적인 계산적 해석이 있어야 한다. _고전적_ 관점에서는 관심사를 분리하는 편이 더 생산적이다. 컴퓨터 프로그램을 작성하는 데는 한 언어와 일련의 방법을 쓰되, 프로그램에 대해 추론할 때는 비구성적 이론과 방법을 자유롭게 쓸 수 있다. Lean은 두 접근 모두를 지원하도록 설계되었다. 라이브러리의 핵심 부분은 구성적으로 개발하지만 고전적 수학 추론도 지원한다.

:::setup
```
open Nat
notation "… " e "…" => e
```

계산의 관점에서 의존 타입 이론의 가장 순수한 부분은 {lean}`Prop`를 전혀 쓰지 않는다. 귀납적 타입과 의존 함수 타입은 데이터 타입으로 볼 수 있다. 이러한 타입의 항은 더 적용할 규칙이 없을 때까지 *축약 규칙*(reduction rule)을 적용해 ‘평가’할 수 있다. 원칙적으로 타입이 {lean}`Nat`인 *닫힌 항*(closed term), 즉 자유 변수가 없는 항은 모두 수 리터럴 {lean}`succ (… (succ zero)…)`로 평가되어야 한다.
:::

:::setup
```
variable (p : Prop) (s t : α) (prf : p)
notation x " = " y " : " α => @Eq α x y
```

증명 무관한 {lean}`Prop`를 도입하고 정리를 축약 불가능으로 표시하는 것은 관심사를 분리하는 첫 단계다. 의도는 타입 {lean}`p : Prop`의 원소가 계산에 아무 역할도 하지 않게 하는 것이다. 그런 의미에서 항 {lean}`prf : p`를 구체적으로 어떻게 구성했는지는 ‘무관하다’. 그래도 타입이 {lean}`Prop`인 원소를 포함하는 계산 대상을 정의할 수 있다. 이 원소는 계산이 어떤 효과를 내는지 추론하는 데 도움을 주되, 항에서 ‘코드’를 추출할 때는 무시할 수 있다. 하지만 타입이 {lean}`Prop`인 원소가 계산에 전혀 영향을 주지 않는 것은 아니다. 임의의 타입 {lean}`α`에 대한 등식 {lean}`s = t : α`도 포함하며, 이 등식을 타입 변환에 써서 항이 타입 검사를 통과하게 할 수 있다. 아래에서는 이런 변환이 시스템의 계산을 막는 예를 본다. 다만 명제 내용을 지우고 중간 타입 제약을 무시하며 항이 정규형에 이를 때까지 축약하는 평가 방식에서는 여전히 계산할 수 있다. Lean의 가상 머신이 바로 이 방식으로 동작한다.

증명 무관한 {lean}`Prop`를 채택했다면, 임의의 명제 {lean}`p`에 대해 배중률 {lean}`p ∨ ¬p`를 사용하는 것도 타당해 보인다. 물론 이 역시 CIC의 규칙에 따른 계산을 막을 수 있다. 하지만 위에서 설명했듯 실행 가능한 코드의 생성을 막지는 않는다. 이론에서 증명 무관한 부분과 데이터에 관계하는 부분 사이의 구별을 완전히 지우는 것은 {ref "choice"}[선택 공리] 절에서 다루는 선택 원리다.

:::

# 명제 외연성
%%%
tag := "propositional-extensionality"
%%%

*명제 외연성*(propositional extensionality)은 다음과 같은 공리다.

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
------
axiom propext {a b : Prop} : (a ↔ b) → a = b
------
end Hidden
```

:::setup
```
variable (a : Prop)
```
이 공리는 두 명제가 서로를 함의하면 실제로 같은 명제라고 주장한다. 이는 각 원소 {lean}`a : Prop`를 공집합 또는 특별히 정한 원소 $`\ast` 하나를 담은 집합 $`\{\ast\}`로 보는 집합론적 해석과 일치한다. 이 공리를 사용하면 서로 동치인 명제를 어떤 문맥에서든 서로 바꾸어 쓸 수 있다.
:::

```lean
variable (a b c d e : Prop)

theorem thm₁ (h : a ↔ b) : (c ∧ a ∧ d → e) ↔ (c ∧ b ∧ d → e) :=
  propext h ▸ Iff.refl _

theorem thm₂ (p : Prop → Prop) (h : a ↔ b) (h₁ : p a) : p b :=
  propext h ▸ h₁
```

:::comment
```
<!--
The first example could be proved more laboriously without `propext`
using the fact that the propositional connectives respect
propositional equivalence. The second example represents a more
essential use of `propext`. In fact, it is equivalent to `propext`
itself, a fact which we encourage you to prove.

Given any definition or theorem in Lean, you can use the ``#print
axioms`` command to display the axioms it depends on.

.. code-block:: lean

    variables a b c d e : Prop
    variable p : Prop → Prop

    theorem thm₁ (h : a ↔ b) : (c ∧ a ∧ d → e) ↔ (c ∧ b ∧ d → e) :=
    propext h ▸ iff.refl _

    theorem thm₂ (h : a ↔ b) (h₁ : p a) : p b :=
    propext h ▸ h₁

    -- BEGIN
    #print axioms thm₁  -- propext
    #print axioms thm₂  -- propext
    -- END
-->
```
:::

# 함수 외연성
%%%
tag := "function-extensionality"
%%%

:::leanFirst
명제 외연성과 비슷하게 *함수 외연성*(function extensionality)은 타입이 {leanRef}`(x : α) → β x`인 두 함수가 모든 입력에서 같은 결과를 주면 같다고 주장한다.

```signature
funext.{u, v}
  {α : Sort u} {β : α → Sort v}
  {f g : (x : α) → β x}
  (h : ∀ (x : α), f x = g x) :
  f = g
```
:::

고전적 집합론의 관점에서는 바로 이것이 두 함수가 같다는 뜻이며, 함수를 ‘외연적’으로 본다고 한다. 한편 구성적 관점에서는 함수를 명시적으로 제시한 알고리즘이나 컴퓨터 프로그램으로 보는 편이 자연스러울 때도 있다. 두 프로그램이 구문상 크게 달라도 모든 입력에 대해 같은 값을 계산할 수 있다는 사실은 분명하다. 이와 마찬가지로 입력과 출력의 동작이 같더라도 두 함수를 반드시 동일시하지 않는 관점을 취할 수 있다. 이를 함수의 ‘내포적’ 관점이라고 한다.

실제로 함수 외연성은 다음 절에서 설명하는 몫 타입의 존재에서 따라온다. 따라서 Lean 표준 라이브러리에서 {leanRef}`funext`는 [몫 구성으로부터 증명한다](https://github.com/leanprover/lean4/blob/master/src/Init/Core.lean).

:::leanFirst
{leanRef}`α : Type u`에 대해 {leanRef}`Set `{leanRef (in := "(α : Type u)")}`α`{leanRef}` := α → Prop`를 {leanRef (in := "(α : Type u)")}`α`의 부분집합 타입으로 정의한다고 하자. 본질적으로 부분집합을 술어와 동일시하는 것이다. {leanRef}`funext`와 {leanRef}`propext`를 결합하면 이 집합들을 외연적으로 다루는 이론을 얻는다.

```lean
def Set (α : Type u) := α → Prop

namespace Set

def mem (x : α) (a : Set α) := a x

infix:50 (priority := high) "∈" => mem

theorem setext {a b : Set α} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  funext (fun x => propext (h x))

end Set
```
:::

그다음 예를 들어 공집합과 집합의 교집합을 정의하고 집합의 항등식을 증명할 수 있다.

```lean
def Set (α : Type u) := α → Prop
namespace Set
def mem (x : α) (a : Set α) := a x
infix:50 (priority := high) "∈" => mem
theorem setext {a b : Set α} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  funext (fun x => propext (h x))
------
def empty : Set α := fun _ => False

notation (priority := high) "∅" => empty

def inter (a b : Set α) : Set α :=
  fun x => x ∈ a ∧ x ∈ b

infix:70 " ∩ " => inter

theorem inter_self (a : Set α) : a ∩ a = a :=
  setext fun x => Iff.intro
    (fun ⟨h, _⟩ => h)
    (fun h => ⟨h, h⟩)

theorem inter_empty (a : Set α) : a ∩ ∅ = ∅ :=
  setext fun _ => Iff.intro
    (fun ⟨_, h⟩ => h)
    (fun h => False.elim h)

theorem empty_inter (a : Set α) : ∅ ∩ a = ∅ :=
  setext fun _ => Iff.intro
    (fun ⟨h, _⟩ => h)
    (fun h => False.elim h)

theorem inter.comm (a b : Set α) : a ∩ b = b ∩ a :=
  setext fun _ => Iff.intro
    (fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩)
    (fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩)
-----
end Set
```

함수 외연성이 Lean 커널 안에서 계산을 막는 예를 살펴보자.

```lean
def f (x : Nat) := x
def g (x : Nat) := 0 + x

theorem f_eq_g : f = g :=
  funext fun x => (Nat.zero_add x).symm

def val : Nat :=
  Eq.recOn (motive := fun _ _ => Nat) f_eq_g 0

-- does not reduce to 0
#reduce val

-- evaluates to 0
#eval val
```

먼저 함수 외연성으로 두 함수 {leanRef}`f`와 {leanRef}`g`가 같음을 보인다. 그런 다음 타입 {lean}`Nat`인 {leanRef}`0`의 타입에서 {leanRef}`f`를 {leanRef}`g`로 바꾸는 타입 변환을 적용한다. {lean}`Nat`이 {leanRef}`f`에 의존하지 않으므로 이 변환으로 실제 타입이 바뀌지는 않는다. 하지만 이 변환만으로도 시스템의 계산 규칙에서는 타입이 {lean}`Nat`인 닫힌 항이 수 리터럴로 축약되지 않는다. 이 경우 식을 {lean}`0`으로 줄여도 될 것처럼 보인다. 그러나 변환이 실제 역할을 하는 예에서는 변환을 없애면 항의 타입이 바뀌어 그 항을 포함한 식이 타입 검사에 실패할 수 있다. 한편 가상 머신은 이 식을 문제없이 {lean}`0`으로 평가한다. 아래는 {lean}`propext`가 계산을 가로막는 방식을 보여 주는 비슷한 예다.

```lean
theorem tteq : (True ∧ True) = True :=
  propext (Iff.intro (fun ⟨h, _⟩ => h) (fun h => ⟨h, h⟩))

def val : Nat :=
  Eq.recOn (motive := fun _ _ => Nat) tteq 0

-- does not reduce to 0
#reduce val

-- evaluates to 0
#eval val
```

관찰적 타입 이론(observational type theory)과 큐빅 타입 이론(cubical type theory) 등 현재의 연구는 함수 외연성이나 몫 타입과 관련된 타입 변환도 축약할 수 있도록 타입 이론을 확장하는 데 목적을 둔다. 그러나 해법은 그리 단순하지 않다. Lean이 바탕으로 삼은 계산법의 규칙은 이러한 축약을 허용하지 않는다.

어떤 의미에서 타입 변환은 식의 뜻을 바꾸지 않는다. 오히려 식의 타입에 관해 추론하는 수단이다. 적절한 의미론이 주어지면, 축약 과정의 타입을 맞추는 데 필요한 중간 처리를 무시하고 항의 뜻을 보존하는 방식으로 축약하는 것이 타당하다. 이 경우 {lean}`Prop`에 새 공리를 더하더라도 영향이 없다. {tech (key := "proof irrelevance")}[증명 무관성]에 따라 {lean}`Prop`의 식은 계산 정보를 담지 않으므로 축약 절차에서 안전하게 무시할 수 있다.

# 몫 타입
%%%
tag := "quotients"
%%%

:::setup
```
variable (α : Sort u) (r : α → α → Prop) (f : α → β) (x y : α) (f' : Quot r → β)
notation α " / " r:max => Quot (α := α) r
notation "⟦" x "⟧" => Quot.mk _ x

```
{lean}`α`를 임의의 타입, {lean}`r`을 {lean}`α` 위의 동치 관계라고 하자. 수학에서는 흔히 {lean}`α`의 원소를 {lean}`r`에 따라 같은 것으로 보아 *몫 타입*(quotient) {lean}`α / r`을 만든다. 집합론의 관점에서 {lean}`α / r`은 {lean}`r`에 따른 {lean}`α`의 *동치류*(equivalence class)들의 집합이다. 함수 {lean}`f : α → β`가 동치 관계를 보존한다고 하자. 즉, 모든 {lean}`x y : α`에 대해 {lean}`r x y`이면 {lean}`f x = f y`라고 하자. 그러면 {lean}`f`를 각 동치류 {lean (type := "Quot r")}`⟦x⟧`에서 {lean}`f' ⟦x⟧ = f x`로 정의되는 함수 {lean}`f' : α / r → β`로 올릴 수 있다. Lean의 표준 라이브러리는 바로 이러한 구성을 수행하는 상수들을 구성 계산법에 추가하며, 마지막 등식을 정의적 축약 규칙으로 둔다.

가장 기본적인 *몫 구성*(quotient construction)에서는 {lean}`r`이 동치 관계일 필요도 없다. Lean에는 다음 상수들이 기본으로 들어 있다.
:::

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
------
universe u v

axiom Quot : {α : Sort u} → (α → α → Prop) → Sort u

axiom Quot.mk : {α : Sort u} → (r : α → α → Prop) → α → Quot r

axiom Quot.ind :
    ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop},
      (∀ a, β (Quot.mk r a)) → (q : Quot r) → β q

axiom Quot.lift :
    {α : Sort u} → {r : α → α → Prop} → {β : Sort u} → (f : α → β)
    → (∀ a b, r a b → f a = f b) → Quot r → β
------
end Hidden
```
:::setup
```
variable (α : Type u) (r : α → α → Prop) (a : α) (f : α → β) (h : ∀ a b, r a b → f a = f b)
```
첫 상수는 타입 {lean}`α`에 대해 {lean}`α` 위의 임의의 이항 관계 {lean}`r`로 타입 {lean}`Quot r`을 만든다. 두 번째는 {lean}`α`를 몫 {lit}`Quot α`로 보낸다. 따라서 {lean}`r : α → α → Prop`이고 {lit}`a : α`이면 {lean}`Quot.mk r a`는 {lean}`Quot r`의 원소다. 세 번째 원리 {lean}`Quot.ind`는 몫의 원소를 모두 {lean}`Quot.mk r a` 형태로 다룰 수 있음을 말한다. {lean}`Quot.lift`의 경우, 함수 {lean}`f : α → β`와 {lean}`f`가 관계 {lean}`r`을 보존한다는 증명 {lean}`h`가 주어지면 {lean}`Quot.lift f h`는 {lean}`Quot r` 위의 함수가 된다. 구체적으로 {lean}`α`의 각 원소 {lean}`a`에 대해 함수 {lean}`Quot.lift f h`는 {lean}`Quot.mk r a`, 즉 {lean}`a`가 속하는 {lean}`r`의 동치류를 {lean}`f a`로 보낸다. 증명 {lean}`h`는 이 함수가 올바르게 정의됨을 보인다. 실제로 아래의 증명에서 확인할 수 있듯 이 계산 원리는 축약 규칙으로 선언되어 있다.


```lean
def mod7Rel (x y : Nat) : Prop :=
  x % 7 = y % 7

-- the quotient type
#check (Quot mod7Rel : Type)

-- the class of numbers equivalent to 4
#check (Quot.mk mod7Rel 4 : Quot mod7Rel)

def f (x : Nat) : Bool :=
  x % 7 = 0

theorem f_respects (a b : Nat) (h : mod7Rel a b) : f a = f b := by
  simp [mod7Rel, f] at *
  rw [h]

#check (Quot.lift f f_respects : Quot mod7Rel → Bool)

-- the computation principle
example (a : Nat) : Quot.lift f f_respects (Quot.mk mod7Rel a) = f a :=
  rfl
```


상수 {lean}`Quot`, {lean}`Quot.mk`, {lean}`Quot.ind`, {lean}`Quot.lift` 자체만으로는 그다지 강력하지 않다. {lean}`Quot r`을 단순히 {lean}`α`로 두고 {lean}`Quot.lift`를 항등 함수로 두어도 {lean}`Quot.ind`가 성립함을 확인할 수 있다. 이때 {lean}`h`는 무시한다. 그 때문에 이 네 상수를 추가 공리로 보지는 않는다.
:::

:::comment
```
<!--
    variables α β : Type
    variable  r : α → α → Prop
    variable  a : α
    variable  f : α → β
    variable   h : ∀ a₁ a₂, r a₁ a₂ → f a₁ = f a₂
    theorem thm : quot.lift f h (quot.mk r a) = f a := rfl
    -- BEGIN
    #print axioms thm   -- no axioms
    -- END
-->
```
:::

귀납적으로 정의한 타입과 그 생성자 및 재귀자처럼 이 상수들도 논리적 틀의 일부로 본다.

{lean}`Quot` 구성을 제대로 된 몫으로 만드는 것은 다음 추가 공리다.

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
universe u v
------
axiom Quot.sound :
      ∀ {α : Type u} {r : α → α → Prop} {a b : α},
        r a b → Quot.mk r a = Quot.mk r b
```

이 공리는 {leanRef}`r` 관계로 이어지는 {leanRef}`α`의 임의의 두 원소가 몫에서 동일시된다고 주장한다. 정리나 정의가 {leanRef}`Quot.sound`를 사용하면 {kw}`#print axioms` 명령의 출력에 이 공리가 나타난다.

:::setup
```
variable (α : Type u) (r : α → α → Prop)  (r' r'': α → α → Prop) (a b : α)
```

몫 구성은 보통 {lean}`r`이 동치 관계일 때 사용한다. 위와 같은 {lean}`r`이 주어졌다고 하자. {lean}`r' a b`가 성립할 필요충분조건이 {lean}`Quot.mk r a = Quot.mk r b`이도록 {lean}`r'`을 정의하면, {lean}`r'`은 분명 동치 관계다. 즉, {lean}`r'`은 함수 {lean}`fun a => Quot.mk r a`의 _핵_(kernel)이다. 공리 {lean}`Quot.sound`는 {lean}`r a b`에서 {lean}`r' a b`가 따라온다고 말한다. {lean}`Quot.lift`와 {lean}`Quot.ind`를 사용하여 {lean}`r'`이 {lean}`r`을 포함하는 가장 작은 동치 관계임을 보일 수 있다. 즉, {lean}`r''`가 {lean}`r`을 포함하는 임의의 동치 관계라면 {lean}`r' a b`에서 {lean}`r'' a b`가 따라온다. 특히 {lean}`r`이 처음부터 동치 관계라면 모든 {lean}`a`와 {lean}`b`에 대해 {lean}`r a b`와 {lean}`r' a b`가 동치다.
:::

자주 사용하는 이런 경우를 지원하려고 표준 라이브러리는 *세토이드*(setoid)를 정의한다. 세토이드는 하나의 타입과 그 위의 동치 관계를 함께 담은 것이다.

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
------
class Setoid (α : Sort u) where
  r : α → α → Prop
  iseqv : Equivalence r

instance {α : Sort u} [Setoid α] : HasEquiv α :=
  ⟨Setoid.r⟩

namespace Setoid

variable {α : Sort u} [Setoid α]

theorem refl (a : α) : a ≈ a :=
  iseqv.refl a

theorem symm {a b : α} (hab : a ≈ b) : b ≈ a :=
  iseqv.symm hab

theorem trans {a b c : α} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c :=
  iseqv.trans hab hbc

end Setoid
------
end Hidden
```

타입 {leanRef (in := "Setoid (α")}`α`, {leanRef (in := "Setoid (α")}`α` 위의 관계 {leanRef (in := "Equivalence r")}`r`, 그리고 {leanRef (in := "Equivalence r")}`r`이 동치 관계라는 증명 {leanRef}`iseqv`가 주어지면 클래스 {leanRef (in := "class Setoid")}`Setoid`의 인스턴스를 정의할 수 있다.

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
------
def Quotient {α : Sort u} (s : Setoid α) :=
  @Quot α Setoid.r
------
end Hidden
```

:::setup
```
variable (α : Type u) [Setoid α] (a b : α)
```


상수 {lean}`Quotient.mk`, {lean}`Quotient.ind`, {lean}`Quotient.lift`, {lean}`Quotient.sound`는 {lean}`Quot`의 대응하는 요소를 특수화한 것이다. 타입 클래스 추론이 타입 {lean}`α`에 대응하는 세토이드를 찾아낼 수 있으면 이점이 여럿 있다. 먼저 {lean}`Setoid.r a b`를 {lean}`a ≈ b`로 쓸 수 있다. {kbd}`\approx`로 입력한다. 표기 {lean}`Setoid.r`에서 {lean}`Setoid`의 인스턴스는 암시적이다. 또 일반 정리 {lean}`Setoid.refl`, {lean}`Setoid.symm`, {lean}`Setoid.trans`로 관계에 대해 추론할 수 있다. 특히 몫에 대해서는 정리 {lean}`Quotient.exact`를 쓸 수 있다.

```signature
Quotient.exact {α : Sort u} {s : Setoid α} {a b : α} :
  Quotient.mk s a = Quotient.mk s b →
  a ≈ b
```

이 정리를 {lean}`Quotient.sound`와 함께 쓰면 몫의 원소가 {lean}`α`의 원소의 동치류와 정확히 대응한다.

:::

:::setup
```
variable (α : Type u) (β : Type v)
```

표준 라이브러리에서 {lean}`α × β`는 타입 {lean}`α`와 {lean}`β`의 데카르트 곱이다. 몫의 사용 예로, 타입 {lean}`α`의 원소를 _순서 없이_ 묶은 쌍의 타입을 {lean}`α × α`의 몫으로 정의해 보자. 먼저 해당 동치 관계를 정의한다.
:::
```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)

infix:50 " ~ " => eqv
```

다음 단계는 {leanRef}`eqv`가 실제로 반사적이고 대칭적이며 추이적인 동치 관계임을 증명하는 것이다. 의존적 패턴 매칭으로 *경우 분석*(case analysis)을 하면 이 세 사실을 편리하고 읽기 쉽게 증명할 수 있다. 가정을 여러 조각으로 나누고 조각을 다시 조합해 결론을 얻는다.

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
------
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩

private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)

private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)

private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
```

:::leanFirst
이제 {leanRef}`eqv`가 동치 관계임을 증명했으므로 {leanRef}`Setoid (α × α)`를 구성하고, 이를 써서 순서가 없는 쌍의 타입 {leanRef}`UProd α`를 정의할 수 있다.

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
------
instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence

def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)

namespace UProd

def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)

notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂

end UProd
```
:::

:::setup
```
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }

instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence

def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)

namespace UProd

def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)


notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂

end UProd

variable (a₁ a₂ : α)
```

순서가 없는 쌍의 표기 {lean}`{a₁, a₂}`를 지역적으로 {lean}`Quotient.mk' (a₁, a₂)`로 정의했다. 예를 보이는 데는 유용하지만 일반적으로 좋은 방법은 아니다. 레코드나 집합을 비롯한 중괄호의 다른 용례를 이 표기가 가리기 때문이다.

{lean}`(a₁, a₂) ~ (a₂, a₁)`이 성립하므로 {lean}`Quot.sound`를 써서 {lean}`{a₁, a₂} = {a₂, a₁}`임을 쉽게 증명할 수 있다.
:::

```lean
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence
def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)
namespace UProd
def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)
notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂
------
theorem mk_eq_mk (a₁ a₂ : α) : {a₁, a₂} = {a₂, a₁} :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)
------
end UProd
```

:::leanFirst
마지막으로 {leanRef}`a : α`와 {leanRef}`u : UProd α`가 주어졌을 때, {leanRef (in := "mem (a : α) (u : UProd α)")}`a`가 순서 없는 쌍 {leanRef (in := "mem (a : α) (u : UProd α)")}`u`의 원소 중 하나이면 성립하는 명제 {leanRef (in := "mem (a : α) (u : UProd α)")}`a`{lit}`  ∈  `{leanRef (in := "mem (a : α) (u : UProd α)")}`u`를 정의한다. 먼저 순서쌍에 대해 비슷한 명제 {leanRef}`mem_fn`{leanRef (in := "mem (a : α) (u : UProd α)")}` a`{leanRef (in := "mem (a : α) (u : UProd α)")}` u`를 정의한다. 그다음 보조정리 {leanRef}`mem_respects`로 {leanRef}`mem_fn`이 동치 관계 {leanRef}`eqv`를 보존함을 보인다. Lean 표준 라이브러리에서 널리 쓰는 방식이다.

```lean
set_option linter.unusedVariables false
private def eqv (p₁ p₂ : α × α) : Prop :=
  (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1)
infix:50 " ~ " => eqv
private theorem eqv.refl (p : α × α) : p ~ p :=
  Or.inl ⟨rfl, rfl⟩
private theorem eqv.symm : ∀ {p₁ p₂ : α × α}, p₁ ~ p₂ → p₂ ~ p₁
  | (a₁, a₂), (b₁, b₂), (Or.inl ⟨a₁b₁, a₂b₂⟩) =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (Or.inr ⟨a₁b₂, a₂b₁⟩) =>
    Or.inr (by simp_all)
private theorem eqv.trans : ∀ {p₁ p₂ p₃ : α × α}, p₁ ~ p₂ → p₂ ~ p₃ → p₁ ~ p₃
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inl (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inl ⟨a₁b₁, a₂b₂⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inl ⟨b₁c₁, b₂c₂⟩ =>
    Or.inr (by simp_all)
  | (a₁, a₂), (b₁, b₂), (c₁, c₂), Or.inr ⟨a₁b₂, a₂b₁⟩, Or.inr ⟨b₁c₂, b₂c₁⟩ =>
    Or.inl (by simp_all)
private theorem is_equivalence : Equivalence (@eqv α) :=
  { refl := eqv.refl, symm := eqv.symm, trans := eqv.trans }
instance uprodSetoid (α : Type u) : Setoid (α × α) where
  r     := eqv
  iseqv := is_equivalence
def UProd (α : Type u) : Type u :=
  Quotient (uprodSetoid α)
namespace UProd
def mk {α : Type} (a₁ a₂ : α) : UProd α :=
  Quotient.mk' (a₁, a₂)
notation "{ " a₁ ", " a₂ " }" => mk a₁ a₂
theorem mk_eq_mk (a₁ a₂ : α) : {a₁, a₂} = {a₂, a₁} :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)
------
private def mem_fn (a : α) : α × α → Prop
  | (a₁, a₂) => a = a₁ ∨ a = a₂

-- auxiliary lemma for proving mem_respects
private theorem mem_swap {a : α} :
      ∀ {p : α × α}, mem_fn a p = mem_fn a (⟨p.2, p.1⟩)
  | (a₁, a₂) => by
    apply propext
    apply Iff.intro
    . intro
      | Or.inl h => exact Or.inr h
      | Or.inr h => exact Or.inl h
    . intro
      | Or.inl h => exact Or.inr h
      | Or.inr h => exact Or.inl h

private theorem mem_respects : {p₁ p₂ : α × α} → (a : α) → p₁ ~ p₂ → mem_fn a p₁ = mem_fn a p₂
  | (a₁, a₂), (b₁, b₂), a, Or.inl ⟨a₁b₁, a₂b₂⟩ => by
    simp_all
  | (a₁, a₂), (b₁, b₂), a, Or.inr ⟨a₁b₂, a₂b₁⟩ => by
    simp_all only
    apply mem_swap

def mem (a : α) (u : UProd α) : Prop :=
  Quot.liftOn u (fun p => mem_fn a p) (fun p₁ p₂ e => mem_respects a e)

infix:50 (priority := high) " ∈ " => mem

theorem mem_mk_left (a b : α) : a ∈ {a, b} :=
  Or.inl rfl

theorem mem_mk_right (a b : α) : b ∈ {a, b} :=
  Or.inr rfl

theorem mem_or_mem_of_mem_mk {a b c : α} : c ∈ {a, b} → c = a ∨ c = b :=
  fun h => h
---------
end UProd
```
:::

편의를 위해 표준 라이브러리는 이항 함수를 올리는 {lean}`Quotient.lift₂`와 두 변수에 대해 귀납법을 쓰는 {lit}`Quotient.ind₂`도 정의한다.

:::setup
```
variable (α : Sort u) (β : α → Sort v) (f₁ f₂ f : (x : α) → β x) (a : α)

def extfun (α : Sort u) (β : α → Sort v) := Quot (fun (f g : (x : α) → β x) => ∀ x, f x = g x)

def extfun_app {α β} : extfun α β → (x : α) → β x := fun f x =>
  Quot.lift (· x) (by intros; simp [*]) f

```

이 절을 마치기 전에 몫 구성에서 왜 함수 외연성이 따라오는지 살펴보자. {lean}`(x : α) → β x`에서 외연적 같음이 동치 관계라는 점은 쉽게 보일 수 있다. 따라서 동치인 함수를 동일시한 타입 {lean}`extfun α β`를 생각할 수 있다. 함수 적용은 이 동치를 보존한다. 즉, {lean}`f₁`이 {lean}`f₂`와 동치라면 {lean}`f₁ a`는 {lean}`f₂ a`와 같다. 따라서 함수 적용에서 함수 {lean}`extfun_app : extfun α β → (x : α) → β x`를 얻는다. 모든 {lean}`f`에 대해 {lean}`extfun_app (.mk _ f)`는 정의적으로 {lean}`fun x => f x`와 같고, 이 식은 다시 정의적으로 {lean}`f`와 같다. 따라서 {lean}`f₁`과 {lean}`f₂`가 외연적으로 같으면 다음과 같은 등식의 사슬을 얻는다.

```lean
variable {α : Sort u} {β : α → Sort v}

def extfun (α : Sort u) (β : α → Sort v) := Quot (fun (f g : (x : α) → β x) => ∀ x, f x = g x)

def extfun_app {α β} (f : extfun α β) (x : α) : β x :=
  Quot.lift (· x) (by intros; simp [*]) f
----------
example (f₁ f₂ : (x : α) → β x) (h : ∀ x, f₁ x = f₂ x) :=
  calc f₁
    _ = extfun_app (.mk _ f₁) := rfl
    _ = extfun_app (.mk _ f₂) := by rw [Quot.sound]; trivial
    _ = f₂ := rfl

```

결과적으로 {leanRef}`f₁`과 {leanRef}`f₂`는 같다.

:::

# 선택 공리
%%%
tag := "choice"
%%%

:::leanFirst
표준 라이브러리에 정의된 마지막 공리를 진술하려면 타입 {leanRef}`Nonempty`가 필요하다. 정의는 다음과 같다.

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
------
class inductive Nonempty (α : Sort u) : Prop where
  | intro (val : α) : Nonempty α
------
end Hidden
```
:::

:::setup
```
variable {α : Sort u}
```

{lean}`Nonempty α`의 타입이 {lean}`Prop`이고 생성자에 데이터가 들어 있으므로 {lean}`Prop`로만 제거할 수 있다. 실제로 {lean}`Nonempty α`는 {lean}`∃ x : α, True`와 동치다.
:::

```lean
example (α : Type u) : Nonempty α ↔ ∃ x : α, True :=
  Iff.intro (fun ⟨a⟩ => ⟨a, trivial⟩) (fun ⟨a, h⟩ => ⟨a⟩)
```

이제 *선택 공리*(axiom of choice)를 간단히 다음과 같이 표현할 수 있다.

```lean  (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
universe u
------
axiom choice {α : Sort u} : Nonempty α → α
------
end Hidden
```

:::setup
```
variable {α : Sort u} {h : Nonempty α}
open Classical
```

{lean}`α`가 비어 있지 않다는 주장 {lean}`h`만 주어졌는데도 {lean}`choice h`는 마치 마술처럼 {lean}`α`의 원소를 만들어 낸다. 이 구성으로는 유의미한 계산을 수행할 수 없다. {lean}`Prop`의 해석상 {lean}`h`에는 그런 원소를 찾는 방법에 관한 정보가 전혀 들어 있지 않기 때문이다.

:::

이 공리는 이름 공간 {lit}`Classical`에 있으므로 전체 이름은 {lean}`Classical.choice`다. 선택 원리는 *부정 기술*(indefinite description) 원리와 동치다. 그 원리는 서브타입으로 다음과 같이 표현할 수 있다.

```lean  (suppressNamespaces := "Hidden") (allowVisible := false)
namespace Hidden
universe u
axiom choice {α : Sort u} : Nonempty α → α
------
noncomputable def indefiniteDescription {α : Sort u}
    (p : α → Prop) (h : ∃ x, p x) : {x // p x} :=
  choice <| let ⟨x, px⟩ := h; ⟨⟨x, px⟩⟩
------
end Hidden
```

:::setup
```
variable {α : Sort u} {h : Nonempty α}
open Classical
```
{lean}`indefiniteDescription`은 {lean}`choice`에 의존하므로 Lean은 실행 코드를 생성할 수 없다. 따라서 정의를 {kw}`noncomputable`로 표시해야 한다. 같은 이름 공간 {lit}`Classical`에 있는 함수 {lean}`choose`와 성질 {lean}`choose_spec`은 {lean}`indefiniteDescription`이 반환하는 두 부분을 각각 꺼낸다.



```lean  (suppressNamespaces := "Hidden") (allowVisible := false)
open Classical
namespace Hidden
------
variable {α : Sort u} {p : α → Prop}

noncomputable def choose (h : ∃ x, p x) : α :=
  (indefiniteDescription p h).val

theorem choose_spec (h : ∃ x, p x) : p (choose h) :=
  (indefiniteDescription p h).property
------
end Hidden
```

원리 {lean}`choice`를 사용하면 {lean}`Nonempty`라는 성질과 더 구성적인 {lean}`Inhabited`라는 성질 사이의 차이도 사라진다.

```lean
open Classical
------
noncomputable def inhabited_of_nonempty (h : Nonempty α) : Inhabited α :=
  choice (let ⟨a⟩ := h; ⟨⟨a⟩⟩)
```
:::

다음 절에서는 {lean}`propext`, {lean}`funext`, {leanRef}`choice`를 결합하면 배중률과 모든 명제의 결정가능성이 따라옴을 보인다. 이를 이용해 부정 기술의 원리를 다음과 같이 강화할 수 있다.

::::setup
```
open Classical
```

```signature
strongIndefiniteDescription {α : Sort u} (p : α → Prop)
  (h : Nonempty α) :
  {x // (∃ (y : α), p y) → p x}
```


기본 타입 {leanRef}`α`가 비어 있지 않다고 하자. {leanRef}`p`를 만족하는 {leanRef}`α`의 원소가 있다면, {leanRef}`strongIndefiniteDescription`{lit}` `{leanRef}`p`는 그런 원소를 만든다. 이 정의에서 데이터를 돌려주는 성분은 관례상 *힐베르트의 엡실론 함수*(Hilbert's epsilon function)라고 한다.

```signature
epsilon {α : Sort u} [h : Nonempty α] (p : α → Prop) : α
```

```signature
epsilon_spec {α : Sort u} {p : α → Prop}
  (hex : ∃ (y : α), p y) :
  p (@epsilon _ hex.nonempty p)
```


::::

# 배중률
%%%
tag := "the-law-of-the-excluded-middle"
%%%

배중률은 다음과 같다.

```signature
Classical.em : ∀ (p : Prop), p ∨ ¬p
```


[Diaconescu의 정리](https://en.wikipedia.org/wiki/Diaconescu%27s_theorem)는 선택 공리가 배중률을 이끌어 내기에 충분하다고 말한다. 더 정확히는 {lean}`Classical.choice`, {lean}`propext`, {lean}`funext`에서 배중률이 따라온다는 것이다. 표준 라이브러리에 있는 증명의 개요를 살펴보자.

```save emProof
-- ANCHOR: emSetup
open Classical
theorem em (p : Prop) : p ∨ ¬p := by
  let U (x : Prop) : Prop := x = True ∨ p
  let V (x : Prop) : Prop := x = False ∨ p
  have exU : ∃ x, U x := ⟨True, Or.inl rfl⟩
  have exV : ∃ x, V x := ⟨False, Or.inl rfl⟩
  -- ^ PROOF_STATE: em1
-- ANCHOR_END: emSetup
-- ANCHOR: emChoose
  let u : Prop := choose exU
  let v : Prop := choose exV
  have u_def : U u := choose_spec exU
  have v_def : V v := choose_spec exV
  -- ^ PROOF_STATE: em2
-- ANCHOR_END: emChoose
-- ANCHOR: emCases
  have not_uv_or_p : u ≠ v ∨ p := by
    match u_def, v_def with
    | Or.inr h, _ => exact Or.inr h
    | _, Or.inr h => exact Or.inr h
    | Or.inl hut, Or.inl hvf =>
      apply Or.inl
      simp [hvf, hut, true_ne_false]
-- ANCHOR_END: emCases
-- ANCHOR: emNext
  have p_implies_uv : p → u = v :=
    fun hp =>
    have hpred : U = V :=
      funext fun x =>
        have hl : (x = True ∨ p) → (x = False ∨ p) :=
          fun _ => Or.inr hp
        have hr : (x = False ∨ p) → (x = True ∨ p) :=
          fun _ => Or.inr hp
        show (x = True ∨ p) = (x = False ∨ p) from
          propext (Iff.intro hl hr)
    have h₀ : ∀ exU exV, @choose _ U exU = @choose _ V exV := by
      rw [hpred]; intros; rfl
    show u = v from h₀ _ _
-- ANCHOR_END: emNext
-- ANCHOR: emDone
  match not_uv_or_p with
  | Or.inl hne =>
    exact Or.inr (mt p_implies_uv hne)
  | Or.inr h   =>
    exact Or.inl h
-- ANCHOR_END: emDone
```

:::leanFirst
먼저 필요한 공리를 불러오고 술어 {leanRef}`U`와 {leanRef}`V`를 정의한다.

```savedAnchor emSetup
open Classical
theorem em (p : Prop) : p ∨ ¬p := by
  let U (x : Prop) : Prop := x = True ∨ p
  let V (x : Prop) : Prop := x = False ∨ p
  have exU : ∃ x, U x := ⟨True, Or.inl rfl⟩
  have exV : ∃ x, V x := ⟨False, Or.inl rfl⟩
```

:::

{leanRef}`p`가 참이면 {lean}`Prop`의 모든 원소가 {leanRef}`U`와 {leanRef}`V`에 모두 속한다. {leanRef}`p`가 거짓이면 {leanRef}`U`에는 {leanRef}`True`만, {leanRef}`V`에는 {leanRef}`False`만 속한다.

:::leanFirst
이어서 {leanRef}`choose`로 {leanRef}`U`와 {leanRef}`V`에서 원소를 하나씩 고른다.

```savedAnchor emChoose
  let u : Prop := choose exU
  let v : Prop := choose exV
  have u_def : U u := choose_spec exU
  have v_def : V v := choose_spec exV
```
:::

:::leanFirst
{leanRef}`U`와 {leanRef}`V`는 각각 논리합이므로 {leanRef}`u_def`와 {leanRef}`v_def`로 가능한 경우가 네 개 생긴다. 그중 한 경우에는 {leanRef}`u = True`이고 {leanRef}`v = False`이며, 나머지 경우에는 모두 {leanRef}`p`가 참이다. 따라서 다음을 얻는다.

```savedAnchor emCases
  have not_uv_or_p : u ≠ v ∨ p := by
    match u_def, v_def with
    | Or.inr h, _ => exact Or.inr h
    | _, Or.inr h => exact Or.inr h
    | Or.inl hut, Or.inl hvf =>
      apply Or.inl
      simp [hvf, hut, true_ne_false]
```
:::

한편 {leanRef}`p`가 참이면 함수 외연성과 명제 외연성에 따라 {leanRef}`U`와 {leanRef}`V`가 같다. 그러면 {leanRef}`u`와 {leanRef}`v`의 정의에 따라 두 원소 역시 같다.

```savedAnchor emNext
  have p_implies_uv : p → u = v :=
    fun hp =>
    have hpred : U = V :=
      funext fun x =>
        have hl : (x = True ∨ p) → (x = False ∨ p) :=
          fun _ => Or.inr hp
        have hr : (x = False ∨ p) → (x = True ∨ p) :=
          fun _ => Or.inr hp
        show (x = True ∨ p) = (x = False ∨ p) from
          propext (Iff.intro hl hr)
    have h₀ : ∀ exU exV, @choose _ U exU = @choose _ V exV := by
      rw [hpred]; intros; rfl
    show u = v from h₀ _ _
```


이 마지막 두 사실을 결합하면 원하는 결론을 얻는다.

```savedAnchor emDone
  match not_uv_or_p with
  | Or.inl hne =>
    exact Or.inr (mt p_implies_uv hne)
  | Or.inr h   =>
    exact Or.inl h
```


배중률에서 이중 부정 제거, 경우를 나누는 증명, 귀류법이 따라온다. 모두 {ref "classical-logic"}[고전 논리]에서 설명했다. 배중률과 명제 외연성은 명제의 완전성을 함의한다.

```lean (suppressNamespaces := "Hidden") (allowVisible := false)
open Classical
theorem propComplete (a : Prop) : a = True ∨ a = False :=
  match em a with
  | Or.inl ha =>
    Or.inl (propext (Iff.intro (fun _ => True.intro) (fun _ => ha)))
  | Or.inr hn =>
    Or.inr (propext (Iff.intro (fun h => hn h) (fun h => False.elim h)))
```

여기에 선택 공리를 더하면 모든 명제가 결정가능하다는 더 강한 원리를 얻는다. {lean}`Decidable` 클래스의 정의를 떠올려 보자.

```lean
namespace Hidden
------
class inductive Decidable (p : Prop) where
  | isFalse (h : ¬p) : Decidable p
  | isTrue  (h : p)  : Decidable p
------
end Hidden
```

::::setup
```
variable {p : Prop} {f : α → β} {c : Prop} [Decidable c] {t e : α}
open Classical (choose propDecidable)
```
:::leanFirst
{lean}`p ∨ ¬ p`는 {lean}`Prop`로만 제거할 수 있다. 반면 타입 {lean}`Decidable p`는 합 타입 {lit}`Sum p (¬ p)`와 동등하며 임의의 타입으로 제거할 수 있다. if-then-else 식을 쓰려면 바로 이 데이터가 필요하다.

고전적 추론의 예로 {lean}`choose`를 사용해, {lean}`f : α → β`가 단사이고 {lean}`α`에 원소가 있으면 {lean}`f`에 왼쪽 역함수가 있음을 보인다. 왼쪽 역함수 {leanRef}`linv`를 정의할 때는 의존적 if-then-else 식을 사용한다. {lean}`if h : c then t else e`가 {lean}`dite c (fun h : c => t) (fun h : ¬ c => e)`의 표기임을 떠올려 보자. {leanRef}`linv`의 정의에서는 선택 공리를 두 번 사용한다. 처음에는 {leanRef}`(∃ a : α, f a = b)`가 ‘결정가능하다’는 것을 보이고, 다음으로 {leanRef}`f a = b`가 성립하는 {leanRef}`a`를 고른다. {lean}`propDecidable`은 범위 지정 인스턴스이며 {leanRef}`open Classical` 명령으로 활성화된다. 이 인스턴스로 {kw}`if`-{kw}`then`-{kw}`else` 식을 정당화한다. ({ref "decidable-propositions"}[결정가능한 명제] 절도 참고하라.)


```lean
open Classical

noncomputable def linv [Inhabited α] (f : α → β) : β → α :=
  fun b : β => if ex : (∃ a : α, f a = b) then choose ex else default

theorem linv_comp_self {f : α → β} [Inhabited α]
                       (inj : ∀ {a b}, f a = f b → a = b)
                       : linv f ∘ f = id :=
  funext fun a =>
    have ex  : ∃ a₁ : α, f a₁ = f a := ⟨a, rfl⟩
    have feq : f (choose ex) = f a  := choose_spec ex
    calc linv f (f a)
      _ = choose ex := rfl
      _ = a         := inj feq
```

고전적 관점에서 {leanRef}`linv`는 함수다. 구성적 관점에서는 받아들일 수 없다. 일반적으로 이런 함수를 구현할 방법이 없으므로 이 구성은 계산할 방법에 관한 정보를 주지 않는다.
:::
::::
