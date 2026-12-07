-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre
open Verso.Genre.Manual hiding tactic
open TPiL

#doc (Manual) "귀납법과 재귀" =>
%%%
tag := "induction-and-recursion"
file := "Induction-and-Recursion"
%%%

앞 장에서 귀납적 정의가 Lean에 새 타입을 도입하는 강력한 수단임을 보았다. 또한 이러한 타입 위에 함수를 정의하는 수단은 생성자와 재귀자뿐이다. {tech (key := "propositions-as-types")}[타입으로서의 명제]의 대응에 따르면, 이는 귀납법이 증명의 기본 방법이라는 뜻이다.

Lean에서는 재귀 함수를 정의하고 패턴 매칭을 하며 귀납적 증명을 작성하는 방법이 자연스럽다. 함수가 만족해야 하는 등식을 지정해 함수를 정의하거나, 생길 수 있는 여러 경우의 처리 방법을 지정해 정리를 증명할 수 있다. 내부에서는 이 설명을 기본 재귀자로 ‘컴파일’한다. 이 절차를 수행하는 것이 *방정식 컴파일러*(equation compiler)다. 방정식 컴파일러는 신뢰해야 하는 코드의 일부가 아니다. 컴파일러가 출력한 항은 커널이 독립적으로 검사한다.

# 패턴 매칭
%%%
tag := "pattern-matching"
%%%

컴파일의 첫 단계는 패턴을 해석하는 것이다. 귀납적으로 정의한 타입에 어떤 생성자가 있는지에 따라, 재귀자 {lit}`casesOn`으로 경우를 나누어 함수를 정의하거나 정리를 증명할 수 있음을 보았다. 그러나 복잡한 정의에서는 {lit}`casesOn` 적용이 여러 겹으로 중첩되어 읽고 이해하기 어려울 수 있다. *패턴 매칭*(pattern matching)은 더 편리하고 함수형 프로그래밍 언어 사용자에게도 친숙한 방법이다.

:::setup
```
open Nat
variable (x : Nat)
```

귀납적으로 정의한 자연수 타입을 생각해 보자. 자연수는 모두 {lean}`zero`이거나 {lean}`succ x`이므로, 각 경우의 값을 지정하면 자연수에서 임의의 타입으로 가는 함수를 정의할 수 있다.
:::

```lean
set_option linter.unusedVariables false
--------
open Nat

def sub1 : Nat → Nat
  | zero   => zero
  | succ x => x

def isZero : Nat → Bool
  | zero   => true
  | succ x => false
```

이 함수들을 정의하는 데 사용한 등식은 정의적으로 성립한다.

```lean
open Nat
def sub1 : Nat → Nat
  | zero   => zero
  | succ x => x
def isZero : Nat → Bool
  | zero   => true
  | succ x => false
------
example : sub1 0 = 0 := rfl
example (x : Nat) : sub1 (succ x) = x := rfl

example : isZero 0 = true := rfl
example (x : Nat) : isZero (succ x) = false := rfl

example : sub1 7 = 6 := rfl
example (x : Nat) : isZero (x + 3) = false := rfl
```

{leanRef}`zero`와 {leanRef}`succ` 대신 더 익숙한 표기를 쓸 수 있다.

```lean
set_option linter.unusedVariables false
--------
def sub1 : Nat → Nat
  | 0     => 0
  | x + 1 => x

def isZero : Nat → Bool
  | 0     => true
  | x + 1 => false
```

덧셈과 0의 표기에 {attr}`[match_pattern]` 속성을 부여했으므로 패턴 매칭에 이 표기를 사용할 수 있다. Lean은 생성자 {leanRef}`zero`와 {leanRef}`succ`가 드러날 때까지 식을 정규화한다.

패턴 매칭은 곱 타입과 옵션 타입을 비롯한 모든 귀납적 타입에 적용할 수 있다.

```lean
def swap : α × β → β × α
  | (a, b) => (b, a)

def foo : Nat × Nat → Nat
  | (m, n) => m + n

def bar : Option Nat → Nat
  | some n => n + 1
  | none   => 0
```

아래에서는 패턴 매칭으로 함수를 정의할 뿐 아니라 경우를 나누어 증명한다.

```lean
namespace Hidden
------
def not : Bool → Bool
  | true  => false
  | false => true

theorem not_not : ∀ (b : Bool), not (not b) = b
  | true  => show not (not true) = true from rfl
  | false => show not (not false) = false from rfl
------
end Hidden
```

패턴 매칭을 사용해 귀납적으로 정의한 명제를 분해할 수도 있다.

```lean
example (p q : Prop) : p ∧ q → q ∧ p
  | And.intro h₁ h₂ => And.intro h₂ h₁

example (p q : Prop) : p ∨ q → q ∨ p
  | Or.inl hp => Or.inr hp
  | Or.inr hq => Or.inl hq
```

이렇게 하면 논리 연산자가 들어 있는 가정을 간결하게 분해할 수 있다.

지금까지의 예에서는 모두 패턴 매칭으로 경우를 한 번만 나누었다. 다음 예처럼 패턴에 중첩된 생성자를 넣어 더 복잡하게 나눌 수 있다.

```lean
def sub2 : Nat → Nat
  | 0     => 0
  | 1     => 0
  | x + 2 => x
```

방정식 컴파일러는 먼저 입력이 {leanRef}`zero`인지 {leanRef}`succ x` 형태인지에 따라 경우를 나눈다. 그런 다음 {leanRef}`x`가 {leanRef}`zero`인지 {leanRef}`succ x` 형태인지에 따라 다시 나눈다. 제시한 패턴을 보고 어떻게 경우를 나누어야 하는지 알아내며, 패턴이 모든 경우를 포괄하지 않으면 오류를 낸다. 아래처럼 산술 표기법을 사용할 수도 있다. 어느 방식이든 정의하는 등식은 정의적으로 성립한다.

```lean
def sub2 : Nat → Nat
  | 0   => 0
  | 1   => 0
  | x+2 => x
------
example : sub2 0 = 0 := rfl
example : sub2 1 = 0 := rfl
example : sub2 (x+2) = x := rfl

example : sub2 5 = 3 := rfl
```

:::setup
```
def sub2 : Nat → Nat
  | 0     => 0
  | 1     => 0
  | x + 2 => x
```
{leanCommand}`#print sub2`를 쓰면 함수가 재귀자로 어떻게 컴파일되었는지 볼 수 있다. (Lean은 {leanRef}`sub2`가 내부 보조 함수 {lean}`sub2.match_1`로 정의되었다고 알려 준다. 이 보조 함수도 출력할 수 있다.) Lean은 이런 보조 함수를 사용해 {kw}`match` 식을 컴파일한다. 실제로 위 정의는 다음과 같이 전개된다.
:::
```lean
def sub2 : Nat → Nat :=
  fun x =>
    match x with
    | 0     => 0
    | 1     => 0
    | x + 2 => x
```

중첩 패턴 매칭의 예를 더 살펴보자.

```lean
set_option linter.unusedVariables false
--------
example (p q : α → Prop) :
        (∃ x, p x ∨ q x) →
        (∃ x, p x) ∨ (∃ x, q x)
  | Exists.intro x (Or.inl px) => Or.inl (Exists.intro x px)
  | Exists.intro x (Or.inr qx) => Or.inr (Exists.intro x qx)

def foo : Nat × Nat → Nat
  | (0, n)     => 0
  | (m+1, 0)   => 1
  | (m+1, n+1) => 2
```

방정식 컴파일러는 여러 인수를 순서대로 처리할 수 있다. 예를 들어 앞의 예를 인수가 두 개인 함수로 정의하는 것이 더 자연스럽다.

```lean
set_option linter.unusedVariables false
--------
def foo : Nat → Nat → Nat
  | 0,     n     => 0
  | m + 1, 0     => 1
  | m + 1, n + 1 => 2
```

다른 예를 보자.

```lean
set_option linter.unusedVariables false
--------
def bar : List Nat → List Nat → Nat
  | [],      []      => 0
  | a :: as, []      => a
  | [],      b :: bs => b
  | a :: as, b :: bs => a + b
```

패턴은 쉼표로 구분한다.

다음 예에서는 다른 인수도 패턴 목록에 들어 있지만 첫 번째 인수에 대해서만 경우를 나눈다.

```lean
set_option linter.unusedVariables false
namespace Hidden
------
def and : Bool → Bool → Bool
  | true,  a => a
  | false, _ => false

def or : Bool → Bool → Bool
  | true,  _ => true
  | false, a => a

def cond : Bool → α → α → α
  | true,  x, y => x
  | false, x, y => y
------
end Hidden
```

인수의 값이 정의에 필요하지 않다면 밑줄을 쓸 수 있다. 이 밑줄을 *와일드카드 패턴*(wildcard pattern), 또는 *익명 변수*(anonymous variable)라고 한다. 방정식 컴파일러 밖에서 쓰는 경우와 달리 여기서 밑줄은 암시적 인수를 나타내지 _않는다_. 함수형 프로그래밍 언어에서 밑줄을 와일드카드로 쓰는 일이 흔하므로 Lean도 이 표기를 따른다. {ref "wildcards-and-overlapping-patterns"}[와일드카드와 겹치는 패턴]에서 와일드카드를 더 자세히 다루고, {ref "inaccessible-patterns"}[접근 불가능 패턴]에서 패턴에도 암시적 인수를 쓰는 방법을 설명한다.

::::setup
```
set_option linter.unusedVariables false
--------
def tail : List α → List α
  | []      => []
  | a :: as => as
```

:::leanFirst
{ref "inductive-types"}[귀납적 타입]에서 설명했듯이 귀납적 데이터 타입은 매개변수에 의존할 수 있다. 다음 예에서는 패턴 매칭으로 함수 {name}`tail`을 정의한다. 인수 {leanRef}`α : Type u`는 매개변수이며, 패턴 매칭에 참여하지 않음을 나타내기 위해 콜론 앞에 있다. Lean에서는 매개변수가 {leanRef}`:` 뒤에 올 수도 있지만, 그 경우 패턴 매칭을 하려면 {leanRef}`match`를 명시해야 한다.


```lean
set_option linter.unusedVariables false
--------
def tail1 {α : Type u} : List α → List α
  | []      => []
  | a :: as => as

def tail2 : {α : Type u} → List α → List α
  | α, []      => []
  | α, a :: as => as
```
:::
::::

이 두 예에서 매개변수 {leanRef}`α`의 위치는 다르지만, 두 경우 모두 이 매개변수에 대해서는 경우를 나누지 않는다.

Lean은 의존 타입에 전달한 인수가 각 경우에 추가 제약을 주는 더 복잡한 패턴 매칭도 처리할 수 있다. 이러한 *의존적 패턴 매칭*(dependent pattern matching)의 예는 {ref "dependent-pattern-matching"}[의존적 패턴 매칭]에서 다룬다.

# 와일드카드와 겹치는 패턴
%%%
tag := "wildcards-and-overlapping-patterns"
%%%

앞 절의 예 가운데 하나를 다시 살펴보자.

```lean
set_option linter.unusedVariables false
--------
def foo : Nat → Nat → Nat
  | 0,     n     => 0
  | m + 1, 0     => 1
  | m + 1, n + 1 => 2
```

다음과 같이 쓸 수도 있다.

```lean
set_option linter.unusedVariables false
--------
def foo : Nat → Nat → Nat
  | 0, n => 0
  | m, 0 => 1
  | m, n => 2
```

두 번째 표기에서는 패턴이 겹친다. 예를 들어 인수의 쌍 {lit}`0, 0`은 세 경우에 모두 맞는다. Lean은 적용할 수 있는 첫 번째 식을 선택해 모호함을 해결하므로 이 예에서 결과는 같다. 특히 다음 등식들은 정의적으로 성립한다.

```lean
def foo : Nat → Nat → Nat
  | 0, n => 0
  | m, 0 => 1
  | m, n => 2
------
example : foo 0       0       = 0 := rfl
example : foo 0       (n + 1) = 0 := rfl
example : foo (m + 1) 0       = 1 := rfl
example : foo (m + 1) (n + 1) = 2 := rfl
```

{leanRef (in:="m, n")}`m`과 {leanRef (in:="m, n")}`n`의 값이 필요하지 않으므로 와일드카드 패턴을 써도 된다.

```lean
def foo : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 1
  | _, _ => 2
```

이 {leanRef}`foo`의 정의가 전과 같은 정의적 항등식을 만족한다는 것을 확인할 수 있다.

:::setup
```
variable (α : Type u) (a : α)
```

일부 함수형 프로그래밍 언어는 _불완전한 패턴_(incomplete patterns)을 허용한다. 이런 언어의 인터프리터는 빠진 경우에 예외를 내거나 임의의 값을 반환한다. {lean}`Inhabited` 타입 클래스로 임의의 값을 반환하는 방식을 흉내 낼 수 있다. 대략 {lean}`Inhabited α`의 원소는 {lean}`α`의 원소가 존재한다는 증거다. {ref "type-classes"}[타입 클래스] 장에서 보겠지만, 적절한 기본 타입에 원소가 있음을 지정하면 Lean은 그로부터 만든 다른 타입에도 원소가 있음을 자동으로 추론할 수 있다. 이를 바탕으로 표준 라이브러리는 원소가 있는 모든 타입에 기본 원소 {lean}`default`를 제공한다.

{lean}`Option α` 타입으로 불완전한 패턴을 흉내 낼 수도 있다. 주어진 패턴에는 {lean}`some a`를 반환하고 빠진 경우에는 {lean (type:="Option α")}`none`을 반환하는 방식이다. 다음 예에서 두 접근을 모두 볼 수 있다.
:::

```lean
def f1 : Nat → Nat → Nat
  | 0, _  => 1
  | _, 0  => 2
  | _, _  => default  -- the "incomplete" case

example : f1 0     0     = 1       := rfl
example : f1 0     (a+1) = 1       := rfl
example : f1 (a+1) 0     = 2       := rfl
example : f1 (a+1) (b+1) = default := rfl

def f2 : Nat → Nat → Option Nat
  | 0, _  => some 1
  | _, 0  => some 2
  | _, _  => none     -- the "incomplete" case

example : f2 0     0     = some 1 := rfl
example : f2 0     (a+1) = some 1 := rfl
example : f2 (a+1) 0     = some 2 := rfl
example : f2 (a+1) (b+1) = none   := rfl
```

다음 정의에서 어느 경우를 빼면 방정식 컴파일러가 오류 메시지로 빠진 경우를 알려 준다.

```lean
def bar : Nat → List Nat → Bool → Nat
  | 0,   _,      false => 0
  | 0,   b :: _, _     => b
  | 0,   [],     true  => 7
  | a+1, [],     false => a
  | a+1, [],     true  => a + 1
  | a+1, b :: _, _     => a + b
```

상황에 따라 {lit}`casesOn` 대신 {kw}`if`{lit}`  ...  `{kw}`then`{lit}`  ...  `{kw}`else`를 쓰기도 한다.

```lean
set_option pp.proofs true
-------
def foo : Char → Nat
  | 'A' => 1
  | 'B' => 2
  | _   => 3

#print foo.match_1
```

# 구조적 재귀와 귀납법
%%%
tag := "structural-recursion-and-induction"
%%%

방정식 컴파일러는 재귀적 정의까지 지원한다는 점에서 강력하다. 다음 세 절에서 차례로 살펴볼 정의 방식은 다음과 같다.

- 구조적 재귀로 정의하기
- 정초 재귀로 정의하기
- 상호 재귀로 정의하기

일반적으로 방정식 컴파일러는 다음 형태의 입력을 처리한다.

```
def foo (a : α) : (b : β) → γ
  | [patterns₁] => t₁
  ...
  | [patternsₙ] => tₙ
```

여기서 {lit}`(a : α)`는 매개변수를 모아 적은 것이고, {lit}`(b : β)`는 패턴 매칭을 할 인수를 모아 적은 것이다. {lit}`γ`는 임의의 타입이며 {lit}`a`와 {lit}`b`에 의존할 수 있다. 각 줄에는 {lit}`β`의 각 요소에 해당하는 패턴이 하나씩 있어야 하므로 패턴 수가 같아야 한다. 앞서 보았듯 패턴은 변수이거나, 생성자를 다른 패턴에 적용한 것이거나, 정규화하면 그런 형태가 되는 식이다. 마지막 경우 생성자가 아닌 것에는 {attr}`[match_pattern]` 속성을 표시한다. 생성자가 나타나면 경우를 나누며, 주어진 변수들이 생성자의 인수를 나타낸다. {ref "dependent-pattern-matching"}[의존적 패턴 매칭]에서는 식이 타입 검사를 통과하도록 패턴에 명시된 일부 항의 형태가 정해지는 예를 본다. 그런 항은 패턴 매칭에서 분기에 관여하지 않으므로 ‘{deftech (key := "inaccessible patterns")}[*접근 불가능 패턴*](inaccessible patterns)’이라 한다. {ref "dependent-pattern-matching"}[의존적 패턴 매칭]을 다루기 전에는 이런 패턴을 쓸 필요가 없다.

앞 절에서 보았듯 항 {lit}`t₁, ..., tₙ`은 매개변수 {lit}`a` 중 어느 것이든 사용할 수 있고, 해당 패턴에서 도입한 변수도 쓸 수 있다. 이 항들에는 {lit}`foo`의 재귀 호출도 들어갈 수 있으므로 재귀와 귀납법이 가능하다. 이 절에서 다루는 *구조적 재귀*(structural recursion)에서는 {lit}`=>` 오른쪽에 나타나는 {lit}`foo`의 인수가 왼쪽 패턴의 부분항이다. 이들은 구조상 더 작으므로 귀납적 타입을 구성하는 과정에서 더 앞선 단계에 나타난다. 다음은 앞 장의 구조적 재귀 예제를 방정식 컴파일러로 다시 정의한 것이다.

```lean
open Nat
def add : Nat → Nat → Nat
  | m, zero   => m
  | m, succ n => succ (add m n)

theorem add_zero (m : Nat)   : add m zero = m := rfl
theorem add_succ (m n : Nat) : add m (succ n) = succ (add m n) := rfl

theorem zero_add : ∀ n, add zero n = n
  | zero   => rfl
  | succ n => congrArg succ (zero_add n)

def mul : Nat → Nat → Nat
  | n, zero   => zero
  | n, succ m => add (mul n m) n
```

{leanRef}`zero_add`의 증명에서는 Lean의 귀납적 증명이 실제로 재귀의 한 형태임을 확인할 수 있다.

위 예에서는 {leanRef}`add`를 정의하는 등식이 정의적으로 성립했다. {leanRef}`mul`도 마찬가지다. 방정식 컴파일러는 간단한 구조적 귀납법의 경우와 같이, 가능하면 등식이 정의적으로 성립하게 한다. 하지만 다른 경우에는 축약이 _명제적으로만_ 성립한다. 즉, 등식 정리로 성립하며 그 정리를 명시적으로 적용해야 한다. 방정식 컴파일러는 그런 정리를 내부적으로 생성한다. 사용자가 이 정리를 직접 사용하는 대신, 필요할 때 {tactic}`simp` 택틱이 이 정리를 사용하도록 설정되어 있다. 다음의 {leanRef}`zero_add` 증명이 그 예다.

```lean
open Nat
def add : Nat → Nat → Nat
  | m, zero   => m
  | m, succ n => succ (add m n)
-----
theorem zero_add : ∀ n, add zero n = n
  | zero   => by simp [add]
  | succ n => by simp [add, zero_add]
```

패턴 매칭으로 정의할 때와 마찬가지로 구조적 재귀나 귀납법의 매개변수는 콜론 앞에 올 수 있다. 이런 매개변수는 정의를 처리하기 전에 지역 문맥에 그대로 추가한다. 예를 들어 덧셈의 정의는 다음과 같이 쓸 수도 있다.

```lean
open Nat
def add (m : Nat) : Nat → Nat
  | zero   => m
  | succ n => succ (add m n)
```

위 예제는 {kw}`match`를 써서 작성할 수도 있다.

```lean
open Nat
def add (m n : Nat) : Nat :=
  match n with
  | zero   => m
  | succ n => succ (add m n)
```

:::leanFirst
피보나치 함수 {leanRef}`fib`는 구조적 재귀의 더 흥미로운 예다.

```lean
def fib : Nat → Nat
  | 0   => 1
  | 1   => 1
  | n+2 => fib (n+1) + fib n

example : fib 0 = 1 := rfl

example : fib 1 = 1 := rfl

example : fib (n + 2) = fib (n + 1) + fib n := rfl

example : fib 7 = 21 := rfl
```
:::
:::setup
```
variable (n : Nat)
open Nat
```

여기서 {leanRef}`n + 2`(정의적으로 {lean}`succ (succ n)`과 같다)에서의 {leanRef}`fib` 값은 {leanRef}`n + 1`(정의적으로 {lean}`succ n`과 같다) 및 {leanRef}`n`에서의 값으로 정의된다. 그러나 이 방법은 실행 시간이 {lean}`n`에 대해 지수적으로 늘어나 피보나치 함수를 계산하기에는 매우 비효율적이다. 더 나은 방법은 다음과 같다.
:::

```lean
def fibFast (n : Nat) : Nat :=
  (loop n).2
where
  loop : Nat → Nat × Nat
    | 0   => (0, 1)
    | n+1 => let p := loop n; (p.2, p.1 + p.2)

#eval fibFast 100 -- message: 573147844013817084101
```

같은 정의에서 {kw}`where` 대신 {kw}`let rec`을 쓰면 다음과 같다.

```lean
def fibFast (n : Nat) : Nat :=
  let rec loop : Nat → Nat × Nat
    | 0   => (0, 1)
    | n+1 => let p := loop n; (p.2, p.1 + p.2)
  (loop n).2
```

두 경우 모두 Lean은 보조 함수 {lit}`fibFast.loop`를 생성한다.

:::leanFirst
방정식 컴파일러는 구조적 재귀를 처리할 때 *이전 값 전체를 이용한 재귀*(course-of-values recursion)를 쓴다. 이때 귀납적 타입을 정의할 때마다 자동으로 생성되는 상수 {lit}`below`와 {lit}`brecOn`을 사용한다. {leanRef}`Nat.below`와 {leanRef}`Nat.brecOn`의 타입을 보면 어떻게 작동하는지 알 수 있다.

```lean
variable (C : Nat → Type u)

#check (@Nat.below C : Nat → Type u)

#reduce @Nat.below C (3 : Nat)

#check (@Nat.brecOn C : (n : Nat) → ((n : Nat) → @Nat.below C n → C n) → C n)
```
:::
:::setup
```
variable (C : Nat → Type u) (n : Nat)
```
타입 {lean}`@Nat.below C (3 : Nat)`은 {lean}`C 0`, {lean}`C 1`, {lean}`C 2`의 원소를 저장하는 자료구조다. {name}`Nat.brecOn`이 이전 값 전체를 이용하는 재귀를 구현한다. 이 재귀를 쓰면 타입이 {lean}`(n : Nat) → C n`인 의존 함수에 대해 특정 입력 {lean}`n`에서의 값을 앞선 모든 함수값으로 정의할 수 있다. 그 값들은 {lean}`@Nat.below C n`의 원소로 주어진다.
:::

:::leanFirst
이전 값 전체를 이용한 재귀는 방정식 컴파일러가 Lean 커널에 함수의 종료성을 정당화하는 기법 가운데 하나다. 재귀 함수를 다른 함수형 프로그래밍 언어의 컴파일러처럼 컴파일하는 코드 생성기에는 영향을 주지 않는다. {kw}`#eval`{lit}` ` {leanRef}`fib`{lit}` <n>`의 실행 시간이 {lit}`<n>`에 대해 지수적이었음을 떠올려 보자. 반면 {kw}`#reduce`{lit}` `{leanRef}`fib`{lit}` <n>`은 커널에 넘긴 {lit}`brecOn` 기반 정의를 사용하므로 효율적이다.

```lean
def fib : Nat → Nat
  | 0   => 1
  | 1   => 1
  | n+2 => fib (n+1) + fib n

-- Slow:
-- #eval fib 50
-- Fast:
#reduce fib 50

#print fib
```
:::

:::leanFirst
리스트의 {leanRef}`append` 함수도 재귀적 정의의 좋은 예다.

```lean
def append : List α → List α → List α
  | [],    bs => bs
  | a::as, bs => a :: append as bs

example : append [1, 2, 3] [4, 5] = [1, 2, 3, 4, 5] := rfl
```
:::

또 다른 예는 두 리스트 중 하나가 끝날 때까지 첫 번째 리스트의 원소와 두 번째 리스트의 원소를 하나씩 더한다.

```lean
def listAdd [Add α] : List α → List α → List α
  | [],      _       => []
  | _,       []      => []
  | a :: as, b :: bs => (a + b) :: listAdd as bs

#eval listAdd [1, 2, 3] [4, 5, 6, 6, 9, 10] -- message: [5, 7, 9]
```

아래 연습문제에서 이와 비슷한 예를 직접 시도해 보라.

# 지역 재귀 선언
%%%
tag := "local-recursive-declarations"
%%%

{kw}`let rec` 키워드로 지역 재귀 선언을 정의할 수 있다.

```lean
def replicate (n : Nat) (a : α) : List α :=
  let rec loop : Nat → List α → List α
    | 0,   as => as
    | n+1, as => loop n (a::as)
  loop n []

#check @replicate.loop -- message: @replicate.loop : {α : Type u_1} → α → Nat → List α → List α
```

Lean은 {leanRef}`let rec`마다 보조 선언을 만든다. 위 예에서 {leanRef}`replicate`에 나타나는 {leanRef}`let rec loop`를 위해 {leanRef}`replicate.loop` 선언을 만들었다. Lean은 {leanRef}`let rec` 선언에 등장하는 지역 변수를 매개변수로 더해 선언을 ‘닫는다’. 예를 들어 지역 변수 {leanRef}`a`는 {leanRef}`let rec loop`에 나온다.


택틱 모드에서도 {leanRef}`let rec`을 쓸 수 있고, 귀납적 증명을 만드는 데도 쓸 수 있다.

```lean
def replicate (n : Nat) (a : α) : List α :=
 let rec loop : Nat → List α → List α
   | 0,   as => as
   | n+1, as => loop n (a::as)
 loop n []
------
theorem length_replicate (n : Nat) (a : α) :
    (replicate n a).length = n := by
  let rec aux (n : Nat) (as : List α) :
      (replicate.loop a n as).length = n + as.length := by
    match n with
    | 0   => simp [replicate.loop]
    | n+1 => simp +arith [replicate.loop, aux n]
  exact aux n []
```

정의 뒤에 {kw}`where` 절을 써도 보조 재귀 선언을 도입할 수 있다. Lean은 이를 {kw}`let rec`으로 바꾼다.

```lean
def replicate (n : Nat) (a : α) : List α :=
  loop n []
where
  loop : Nat → List α → List α
    | 0,   as => as
    | n+1, as => loop n (a::as)

theorem length_replicate (n : Nat) (a : α) :
    (replicate n a).length = n := by
  exact aux n []
where
  aux (n : Nat) (as : List α) :
      (replicate.loop a n as).length = n + as.length := by
    match n with
    | 0   => simp [replicate.loop]
    | n+1 => simp +arith [replicate.loop, aux n]
```

# 정초 재귀와 귀납법
%%%
tag := "well-founded-recursion-and-induction"
%%%

구조적 재귀를 사용할 수 없을 때는 *정초 재귀*(well-founded recursion)로 종료성을 증명할 수 있다. 이를 위해서는 *정초 관계*(well-founded relation)와, 각 재귀 적용의 인수가 그 관계에 따라 감소한다는 증명이 필요하다. 의존 타입 이론은 정초 재귀를 표현하고 정당화할 만큼 강력하다. 작동 원리를 이해하는 데 필요한 논리적 배경부터 살펴보자.

:::setup
```
variable (α : Type u) (a : α) (r : α → α → Prop)
```

Lean의 표준 라이브러리는 술어 {lean}`Acc r a`와 {lean}`WellFounded r`를 정의한다. 여기서 {lean}`r`은 타입 {lean}`α` 위의 이항 관계이고, {lean}`a`는 타입 {lean}`α`의 원소다.
:::

```lean
variable (α : Sort u)
variable (r : α → α → Prop)

#check (Acc r : α → Prop)
#check (WellFounded r : Prop)
```

```lean (show := false)
variable {α : Sort u} (x y : α)
variable {r : α → α → Prop}

example : Acc r x = ∀ y, r y x → Acc r y := by
  simp only [eq_iff_iff]
  constructor
  . intro ⟨_, hAcc⟩
    assumption
  . intro h
    constructor
    assumption

def r' : α → α → Prop := fun x y => True
infix:50 " ≺ " => r'
example : y ≺ x := True.intro
example := WellFounded r
```


첫 번째 {leanRef}`Acc`는 귀납적으로 정의한 술어다. 정의에 따라 {leanRef}`Acc r x`는 {leanRef}`∀ y, r y x → Acc r y`와 동치다. {leanRef}`r y x`를 일종의 순서 관계 {leanRef}`y ≺ x`로 보면 {leanRef}`Acc r x`는 {leanRef}`x`보다 앞선 모든 원소가 접근 가능하므로 그 원소도 아래에서 접근할 수 있다는 뜻이다. 특히 {leanRef}`x`보다 앞선 원소가 없으면 접근 가능하다. 임의의 타입 {leanRef}`α`가 주어지면, 접근 가능한 {leanRef}`α`의 원소마다 선행 원소의 값을 모두 먼저 정하는 방식으로 값을 재귀적으로 지정할 수 있다.



관계 {leanRef}`r`이 정초라는 명제 {leanRef}`WellFounded r`는 타입의 모든 원소가 접근 가능하다는 명제와 정확히 같다. 앞의 설명에 따르면 {leanRef}`r`이 타입 {leanRef}`α` 위의 정초 관계일 때 그 관계 {leanRef}`r`에 대한 {leanRef}`α`의 정초 재귀 원리가 있어야 한다. 실제로 표준 라이브러리는 바로 이 목적을 위해 {name}`WellFounded.fix`를 정의한다.

```lean
noncomputable
def f {α : Sort u}
    (r : α → α → Prop)
    (h : WellFounded r)
    (C : α → Sort v)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) :
    (x : α) → C x :=
WellFounded.fix h F
```

등장하는 인수가 많지만, 첫 부분은 이미 보았다. 타입 {leanRef}`α`, 관계 {leanRef}`r`, 그리고 {leanRef}`r`이 정초라는 가정 {leanRef}`h`다. 변수 {leanRef}`C`는 재귀적 정의의 동기를 나타낸다. 원소 {leanRef}`x : α`마다 {leanRef}`C x`의 원소를 구성하려는 것이다. 함수 {leanRef}`F`는 이를 위한 귀납적 방법을 제공한다. 즉, {leanRef}`x`의 각 선행 원소 {leanRef}`y`에 대해 {leanRef}`C y`의 원소가 주어졌을 때 {leanRef}`C x`의 원소를 만드는 방법을 지정한다.

:::setup
```
variable {x y : α} (C : α → Sort v) (r : α → α → Prop)

```

{name}`WellFounded.fix`는 귀납 원리로도 쓸 수 있다. {leanRef}`≺`가 정초일 때 {lean}`∀ x, C x`를 증명하려면, 임의의 {lean}`x`에 대해 {lean}`∀ y, r y x → C y`가 주어지면 {lean}`C x`가 성립함을 보이면 된다.
:::

위 예에서는 코드 생성기가 현재 {name}`WellFounded.fix`를 지원하지 않으므로 수식어 {leanRef}`noncomputable`을 사용한다. 함수 {name}`WellFounded.fix`는 Lean이 함수의 종료성을 정당화하는 또 다른 도구다.

Lean은 자연수의 일반적인 순서 {lit}`<`가 정초임을 알고 있다. 사전식 순서를 쓰는 등 기존 정초 순서에서 새 정초 순서를 만드는 방법도 여러 개 알고 있다.

다음은 표준 라이브러리에서 자연수 나눗셈을 정의하는 방식의 핵심이다.

```lean
------
open Nat

theorem div_lemma {x y : Nat} : 0 < y ∧ y ≤ x → x - y < x :=
  fun h => sub_lt (Nat.lt_of_lt_of_le h.left h.right) h.left

def div.F (x : Nat) (f : (x₁ : Nat) → x₁ < x → Nat → Nat) (y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    f (x - y) (div_lemma h) y + 1
  else
    zero

noncomputable def div := WellFounded.fix (measure id).wf div.F
```

이 정의는 한눈에 이해하기 어렵다. 재귀는 {leanRef (in:="def div.F (x")}`x`에 대해 이루어지며, {lit}`div.F x f : Nat → Nat`은 이렇게 고정한 {leanRef (in:="def div.F (x")}`x`에 대해 ‘{leanRef}`y`로 나누는 함수’를 반환한다. 재귀의 방법을 지정하는 {leanRef}`div.F`의 두 번째 인수는 {leanRef}`x`보다 작은 모든 값 {leanRef}`x₁`에 대해 {leanRef}`y`로 나누는 함수를 반환해야 한다.

:::leanFirst
이 {leanRef}`div` 정의는 읽기 어렵고 {leanRef}`div 8 2`가 {leanRef}`4`와 정의적으로 같지도 않다.
```lean +error
open Nat

theorem div_lemma {x y : Nat} : 0 < y ∧ y ≤ x → x - y < x :=
  fun h => sub_lt (Nat.lt_of_lt_of_le h.left h.right) h.left

def div.F (x : Nat) (f : (x₁ : Nat) → x₁ < x → Nat → Nat) (y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    f (x - y) (div_lemma h) y + 1
  else
    zero

noncomputable def div := WellFounded.fix (measure id).wf div.F
-----
example : div 8 2 = 4 := by rfl
-- message(error): Tactic `rfl` failed: The left-hand side
--   div 8 2
-- is not definitionally equal to the right-hand side
--   4
--
-- ⊢ div 8 2 = 4
```
이 등식은 명제적으로만 성립하며, 접근 가능성 관계에 관한 표준 라이브러리의 정리로 증명해야 한다.
```lean
open Nat

theorem div_lemma {x y : Nat} : 0 < y ∧ y ≤ x → x - y < x :=
  fun h => sub_lt (Nat.lt_of_lt_of_le h.left h.right) h.left

def div.F (x : Nat) (f : (x₁ : Nat) → x₁ < x → Nat → Nat) (y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    f (x - y) (div_lemma h) y + 1
  else
    zero

noncomputable def div := WellFounded.fix (measure id).wf div.F
-----
example : div 8 2 = 4 := by
  simp [div, WellFounded.fix, WellFounded.fixF, Acc.rec_eq_recC, div.F, Acc.recC]
```
:::


정교화기는 이런 정의를 더 편하게 작성하도록 설계되었다. 다음 정의를 받아들인다.

```lean
def div (x y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    have : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1
    div (x - y) y + 1
  else
    0
```

Lean은 재귀적 정의를 만나면 먼저 구조적 재귀를 시도한다. 실패할 때에만 정초 재귀를 시도한다. Lean은 {tactic}`decreasing_tactic`을 써서 재귀 적용의 인수가 더 작음을 보인다. 위 예제의 보조 명제 {leanRef}`x - y < x`는 이 택틱에 주는 단서다. 정교화기는 재귀적 정의에 대한 등식 보조정리도 여러 개 증명한다. 이를 이용하면 접근 가능성 관계의 세부 보조정리에 의존하지 않고 정의를 다룰 수 있다.

{leanRef}`div`를 정의하는 등식은 정의적으로 성립하지 _않지만_, {tactic}`unfold` 택틱으로 {leanRef}`div`를 펼칠 수 있다. 어떤 {leanRef}`div` 적용을 펼칠지는 {ref "conv"}[{tactic}`conv`]로 고른다.

```lean
def div (x y : Nat) : Nat :=
 if h : 0 < y ∧ y ≤ x then
   have : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1
   div (x - y) y + 1
 else
   0
------
example (x y : Nat) :
    div x y =
    if 0 < y ∧ y ≤ x then
      div (x - y) y + 1
    else 0 := by
   -- unfold occurrence in the left-hand-side of the equation:
  conv => lhs; unfold div
  rfl

example (x y : Nat) (h : 0 < y ∧ y ≤ x) :
    div x y = div (x - y) y + 1 := by
  conv => lhs; unfold div
  simp [h]
```

:::leanFirst
다음도 비슷한 예다. 임의의 자연수를 이진 표기로 바꾸어 0과 1의 리스트로 나타낸다. 재귀 호출에서 인수가 감소한다는 증거를 제시해야 하며, 여기서는 그 증거 자리를 {leanRef}`sorry`로 채운다. {leanRef}`sorry`가 있어도 인터프리터가 함수를 평가하는 데 지장은 없다. 다만 항에 {leanRef}`sorry`가 들어 있으면 {kw}`#eval` 대신 {leanRef}`#eval!`을 써야 한다.

```lean
def natToBin : Nat → List Nat
  | 0     => [0]
  | 1     => [1]
  | n + 2 =>
    have : (n + 2) / 2 < n + 2 := sorry
    natToBin ((n + 2) / 2) ++ [n % 2]

#eval! natToBin 1234567
```
:::

:::leanFirst
마지막 예로, 자연수의 사전식 순서가 정초이므로 아커만 함수를 직접 정의할 수 있다. {leanRef}`termination_by` 절은 Lean에 사전식 순서를 사용하도록 지정한다. 실제로 이 절은 함수의 인수들을 타입 {lean}`Nat × Nat`의 원소로 대응시킨다. 그다음 Lean은 타입 클래스 해결로 타입 {lean}`WellFoundedRelation (Nat × Nat)`의 원소를 합성한다.

```lean
def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)
termination_by x y => (x, y)
```
:::

Lean은 적절한 사전식 순서를 자동으로 찾아낼 때가 많다. 아커만 함수가 그중 하나이므로 {leanRef}`termination_by` 절을 생략할 수 있다.

```lean
def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)
```

:::setup
```
variable {α : Type u} {β : Type v}
```

위 예제에서 사전식 순서를 사용한 것은 인스턴스 {lean}`WellFoundedRelation (α × β)`가 사전식 순서를 사용하기 때문이다. Lean은 다음 인스턴스도 정의한다.

```lean
instance (priority := low) [SizeOf α] : WellFoundedRelation α :=
  sizeOfWFRel
```
:::

:::leanFirst
다음 예에서는 재귀 적용에서 {leanRef}`as.size - i`가 감소함을 보여 종료성을 증명한다.

```lean
def takeWhile (p : α → Bool) (as : Array α) : Array α :=
  go 0 #[]
where
  go (i : Nat) (r : Array α) : Array α :=
    if h : i < as.size then
      let a := as[i]
      if p a then
        go (i+1) (r.push a)
      else
        r
    else
      r
  termination_by as.size - i
```
:::
이 예에서 보조 함수 {leanRef}`go`는 재귀적이지만 {leanRef}`takeWhile`은 재귀적이지 않다. 다시 한번 Lean이 이 패턴을 자동으로 알아챌 수 있으므로 {leanRef}`termination_by` 절은 필요하지 않다.
```lean
def takeWhile (p : α → Bool) (as : Array α) : Array α :=
  go 0 #[]
where
  go (i : Nat) (r : Array α) : Array α :=
    if h : i < as.size then
      let a := as[i]
      if p a then
        go (i+1) (r.push a)
      else
        r
    else
      r
```

:::leanFirst
기본적으로 Lean은 {tactic}`decreasing_tactic`으로 재귀 적용의 인수가 감소함을 증명한다. {leanRef}`decreasing_by` 수식어를 사용하면 원하는 택틱을 직접 줄 수 있다. 다음 예를 보자.

```lean
theorem div_lemma {x y : Nat} : 0 < y ∧ y ≤ x → x - y < x :=
  fun ⟨ypos, ylex⟩ => Nat.sub_lt (Nat.lt_of_lt_of_le ypos ylex) ypos

def div (x y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    div (x - y) y + 1
  else
    0
decreasing_by apply div_lemma; assumption
```
:::

{leanRef}`decreasing_by`와 {leanRef}`termination_by`는 서로 보완한다. {leanRef}`termination_by`는 정초 관계를 지정하고, {leanRef}`decreasing_by`는 재귀 적용의 인수가 감소함을 보이는 택틱을 직접 제공하는 데 쓴다. 다음 예에서는 둘 다 사용한다.

```lean
def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)
termination_by x y => (x, y)
decreasing_by
   -- unfolds well-founded recursion auxiliary definitions:
  all_goals simp_wf
  · apply Prod.Lex.left; simp +arith
  · apply Prod.Lex.right; simp +arith
  · apply Prod.Lex.left; simp +arith
```

:::leanFirst
{leanRef}`decreasing_by sorry`를 써서 함수가 종료한다는 우리의 주장을 Lean이 ‘믿도록’ 할 수 있다.

```lean
def natToBin : Nat → List Nat
  | 0     => [0]
  | 1     => [1]
  | n + 2 => natToBin ((n + 2) / 2) ++ [n % 2]
decreasing_by sorry

#eval! natToBin 1234567
```
:::

:::leanFirst
{leanRef}`sorry`를 쓰는 것은 새 공리를 쓰는 것과 같으므로 피해야 한다. 다음 예에서는 {leanRef}`sorry`로 {leanRef}`False`를 증명했다. {leanRef}`#print axioms unsound` 명령을 실행하면 {leanRef}`unsound`가 {leanRef}`sorry`의 구현에 쓰인 건전하지 않은 공리 {lean}`sorryAx`에 의존한다는 사실을 확인할 수 있다.

```lean
def unsound (x : Nat) : False :=
  unsound (x + 1)
decreasing_by sorry

#check unsound 0
-- `unsound 0` is a proof of `False`

#print axioms unsound -- message: 'unsound' depends on axioms: [sorryAx]
```
:::

:::setup
```
variable {α : Type w} {β  : Type u} {γ : Type v} {G : Prop}
```

정리하면 다음과 같다.

- {leanRef}`termination_by`가 없으면 인수 하나를 선택한 다음, 타입 클래스 해결로 그 인수의 타입에 대한 정초 관계를 가능할 경우 합성한다.

- {leanRef}`termination_by`를 지정하면 함수의 인수들을 타입 {lean}`α`로 대응시킨 뒤 마찬가지로 타입 클래스 해결을 사용한다. {lean}`β × γ`의 기본 인스턴스는 {lean}`β`와 {lean}`γ`의 정초 관계에 기초한 사전식 순서임을 떠올려 보자.

- {lean}`Nat`의 기본 정초 관계 인스턴스는 {lean (type := "Nat → Nat → Prop")}`(· < ·)`다.

- 기본적으로 {tactic}`decreasing_tactic`을 사용해 선택한 정초 관계에 대해 재귀 적용의 인수가 더 작음을 보인다. {tactic}`decreasing_tactic`이 실패하면 오류 메시지에 남은 목표 {lit}`... |- G`가 나온다. {tactic}`decreasing_tactic`은 {tactic}`assumption`을 사용하므로 {kw}`have` 식을 넣어 목표 {lean}`G`를 증명해 둘 수 있다. {kw}`decreasing_by`로 택틱을 직접 제공할 수도 있다.
:::

# 함수적 귀납법
%%%
tag := "functional-induction"
%%%

Lean은 재귀 함수에 맞춘 *함수적 귀납법*(functional induction)의 귀납 원리를 생성한다. 이 원리는 데이터 타입의 구조 대신 함수 정의의 재귀적 구조를 따른다. 함수에 관한 증명은 대개 함수 자체의 재귀적 구조를 따르므로, 이 원리로 함수에 관한 진술을 더 편하게 증명할 수 있다.

:::leanFirst
예를 들어 {leanRef}`ack`의 함수적 귀납 원리를 사용해 결과가 언제나 {leanRef}`0`보다 큼을 증명하려면 {leanRef}`ack`의 각 패턴 매칭 분기에 대응하는 경우가 필요하다.

```lean
def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)

theorem ack_gt_zero : ack n m > 0 := by
  fun_induction ack with
  | case1 y =>
--          ^ PROOF_STATE: case1
    simp
  | case2 x ih =>
--             ^ PROOF_STATE: case2
    exact ih
  | case3 x y ih1 ih2 =>
--                    ^ PROOF_STATE: case3
    simp [ack, *]
```
:::

{goal case1}`case1`의 목표는 다음과 같다.
```proofState case1
case case1
y : Nat
⊢ y + 1 > 0
```
목표의 {leanRef}`y + 1`은 {leanRef}`ack`의 첫 번째 경우에서 반환하는 값에 해당한다.

{goal case2}`case2`의 목표는 다음과 같다.
```proofState case2
case case2
x : Nat
ih : ack x 1 > 0
⊢ ack x 1 > 0
```
목표의 {leanRef}`ack x 1`은 {leanRef}`ack`를 패턴 변수 {leanRef}`x + 1`과 {leanRef}`0`에 적용했을 때 {leanRef}`ack`의 두 번째 경우에서 반환하는 값이다. 이 항은 자동으로 오른쪽 변으로 단순화된다. 귀납 가정 {leanRef}`ih : ack x 1 > 0`은 재귀 호출에 대응하며, 바로 그 호출이 이 경우의 반환값이다.

{goal case3}`case3`의 목표는 다음과 같다.
```proofState case3
case case3
x : Nat
y : Nat
ih1 : ack (x + 1) y > 0
ih2 : ack x (ack (x + 1) y) > 0
⊢ ack x (ack (x + 1) y) > 0
```
목표의 {leanRef}`ack x (ack (x + 1) y)`는 {leanRef}`ack`를 {leanRef}`x + 1`과 {leanRef}`y + 1`에 적용한 식을 축약했을 때 {leanRef}`ack`의 세 번째 경우에서 반환하는 값이다. 귀납 가정 {leanRef}`ih1 : ack (x + 1) y > 0`과 {leanRef}`ih2 : ack x (ack (x + 1) y) > 0`은 재귀 호출에 각각 대응한다. 이 중 {leanRef}`ih1`은 안쪽 재귀 호출에 대응한다. 이번에도 귀납 가정이 알맞다.

{leanRef}`fun_induction ack`를 쓰면 {leanRef}`ack`의 재귀 구조에 맞는 목표와 귀납 가정이 생긴다. 따라서 증명을 한 줄로 쓸 수 있다.
```lean
def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)
-------------
theorem ack_gt_zero : ack n m > 0 := by
  fun_induction ack <;> simp [*, ack]
```

:::leanFirst
{tactic}`cases` 택틱에 해당하는 {leanRef}`fun_cases` 택틱도 있다. 함수의 제어 흐름에서 분기마다 경우를 하나씩 만든다. 이 택틱과 {leanRef}`fun_induction`은 모두 선택되지 않은 경로를 배제하는 가정을 추가로 제공한다.

이 함수 {leanRef}`f`는 불리언 값 다섯 개의 논리합을 나타낸다.
```lean
def f : Bool → Bool → Bool → Bool → Bool → Bool
  | true, _, _, _ , _ => true
  | _, true, _, _ , _ => true
  | _, _, true, _ , _ => true
  | _, _, _, true, _  => true
  | _, _, _, _, x  => x

```

이 함수가 논리합임을 증명하려면 마지막 경우에 인수 중 어느 것도 {leanRef}`true`가 아님을 알아야 한다. 택틱이 이 정보를 제공한다.
```lean
def f : Bool → Bool → Bool → Bool → Bool → Bool
  | true, _, _, _ , _ => true
  | _, true, _, _ , _ => true
  | _, _, true, _ , _ => true
  | _, _, _, true, _  => true
  | _, _, _, _, x  => x
------
theorem f_or : f b1 b2 b3 b4 b5 = (b1 || b2 || b3 || b4 || b5) := by
  fun_cases f
-- ^ PROOF_STATE: fOrAll
  all_goals sorry
```
:::

각 경우에는 앞선 경우들을 배제하는 가정이 들어 있다.

```proofState fOrAll
case case1
b2 : Bool
b3 : Bool
b4 : Bool
b5 : Bool
⊢ true = (true || b2 || b3 || b4 || b5)

case case2
b1 : Bool
b3 : Bool
b4 : Bool
b5 : Bool
x✝ : b1 = true → False
⊢ true = (b1 || true || b3 || b4 || b5)

case case3
b1 : Bool
b2 : Bool
b4 : Bool
b5 : Bool
x✝¹ : b1 = true → False
x✝ : b2 = true → False
⊢ true = (b1 || b2 || true || b4 || b5)

case case4
b1 : Bool
b2 : Bool
b3 : Bool
b5 : Bool
x✝² : b1 = true → False
x✝¹ : b2 = true → False
x✝ : b3 = true → False
⊢ true = (b1 || b2 || b3 || true || b5)

case case5
b1 : Bool
b2 : Bool
b3 : Bool
b4 : Bool
b5 : Bool
x✝³ : b1 = true → False
x✝² : b2 = true → False
x✝¹ : b3 = true → False
x✝ : b4 = true → False
⊢ b5 = (b1 || b2 || b3 || b4 || b5)
```

:::leanFirst
{leanRef}`simp_all` 택틱은 모든 가정과 목표를 함께 단순화하므로 모든 경우를 해결할 수 있다.
```lean
def f : Bool → Bool → Bool → Bool → Bool → Bool
  | true, _, _, _ , _ => true
  | _, true, _, _ , _ => true
  | _, _, true, _ , _ => true
  | _, _, _, true, _  => true
  | _, _, _, _, x  => x
------
theorem f_or : f b1 b2 b3 b4 b5 = (b1 || b2 || b3 || b4 || b5) := by
  fun_cases f <;> simp_all
```
:::


# 상호 재귀
%%%
tag := "mutual-recursion"
%%%

Lean은 *상호 재귀*(mutual recursion) 정의도 지원한다. 구문은 상호 귀납적 타입의 구문과 비슷하다. 다음 예를 보자.

```lean
mutual
  def even : Nat → Bool
    | 0   => true
    | n+1 => odd n

  def odd : Nat → Bool
    | 0   => false
    | n+1 => even n
end

example : even (a + 1) = odd a := by
  simp [even]

example : odd (a + 1) = even a := by
  simp [odd]

theorem even_eq_not_odd : ∀ a, even a = not (odd a) := by
  intro a; induction a
  . simp [even, odd]
  . simp [even, odd, *]
```

{leanRef}`even`은 {leanRef}`odd`로 재귀적으로 정의하고 {leanRef}`odd`는 {leanRef}`even`으로 재귀적으로 정의하므로 상호 정의다. 내부에서는 하나의 재귀적 정의로 컴파일한다. 내부에서 정의한 함수는 합 타입의 원소를 인수로 받는다. 이는 {leanRef}`even`의 입력 또는 {leanRef}`odd`의 입력이며, 함수는 입력에 맞는 출력을 반환한다. Lean은 적절한 정초 종료성 척도로 이 함수를 정의한다. 사용자는 내부의 세부 사항을 알 필요가 없다. 위에서 본 것처럼 {leanRef}`simp` 또는 {tactic}`unfold`를 사용하는 것이 이런 정의를 이용하는 일반적인 방법이다.

:::leanFirst
상호 재귀적 정의는 상호 귀납적 타입과 중첩 귀납적 타입을 다루는 자연스러운 방법이기도 하다. 앞에서 {leanRef}`Even`과 {leanRef}`Odd`를 상호 귀납적 술어로 정의한 것을 떠올려 보자.

```lean
mutual
  inductive Even : Nat → Prop where
    | even_zero : Even 0
    | even_succ : ∀ n, Odd n → Even (n + 1)

  inductive Odd : Nat → Prop where
    | odd_succ : ∀ n, Even n → Odd (n + 1)
end
```
:::

:::leanFirst
생성자 {leanRef}`even_zero`, {leanRef}`even_succ`, {leanRef}`odd_succ`를 사용하면 어떤 수가 짝수 또는 홀수임을 보일 수 있다. 0이 홀수가 아니고 뒤의 두 함의는 그 역도 성립함을 알려면, 귀납적 타입이 이 생성자들로 생성된다는 사실을 사용해야 한다. 여느 때처럼 생성자는 정의하는 타입과 이름이 같은 이름 공간에 들어 있으며, {leanRef}`open Even Odd` 명령을 써서 더 편하게 접근할 수 있다.

```lean
mutual
 inductive Even : Nat → Prop where
   | even_zero : Even 0
   | even_succ : ∀ n, Odd n → Even (n + 1)
 inductive Odd : Nat → Prop where
   | odd_succ : ∀ n, Even n → Odd (n + 1)
end
------
open Even Odd

theorem not_odd_zero : ¬ Odd 0 :=
  fun h => nomatch h

theorem even_of_odd_succ : ∀ n, Odd (n + 1) → Even n
  | _, odd_succ n h => h

theorem odd_of_even_succ : ∀ n, Even (n + 1) → Odd n
  | _, even_succ n h => h
```
:::

또 다른 예로 중첩 귀납적 타입으로 항의 집합을 귀납적으로 정의한다고 하자. 항은 문자열로 이름을 붙인 상수이거나 상수를 상수 리스트에 적용한 결과다.

```lean
inductive Term where
  | const : String → Term
  | app   : String → List Term → Term
```

그러면 상호 재귀적 정의를 사용해 항 하나에 나오는 상수의 수와 항의 리스트에 나오는 상수의 수를 셀 수 있다.

```lean
inductive Term where
 | const : String → Term
 | app   : String → List Term → Term
------
namespace Term

mutual
  def numConsts : Term → Nat
    | const _ => 1
    | app _ cs => numConstsLst cs

  def numConstsLst : List Term → Nat
    | [] => 0
    | c :: cs => numConsts c + numConstsLst cs
end

def sample := app "f" [app "g" [const "x"], const "y"]

#eval numConsts sample

end Term
```

:::leanFirst
마지막으로, 항 {leanRef (in := "replaceConst a b e")}`e`에서 상수 {leanRef (in := "replaceConst a b e")}`a`를 {leanRef (in := "replaceConst a b e")}`b`로 바꾸는 함수 {leanRef}`replaceConst a b e`를 정의한다. 그런 다음 상수의 수가 변하지 않는다는 것을 증명한다. 이 증명에서는 상호 재귀, 즉 귀납법을 쓴다.

```lean
inductive Term where
 | const : String → Term
 | app   : String → List Term → Term
namespace Term
mutual
 def numConsts : Term → Nat
   | const _ => 1
   | app _ cs => numConstsLst cs
  def numConstsLst : List Term → Nat
   | [] => 0
   | c :: cs => numConsts c + numConstsLst cs
end
------
mutual
  def replaceConst (a b : String) : Term → Term
    | const c => if a == c then const b else const c
    | app f cs => app f (replaceConstLst a b cs)

  def replaceConstLst (a b : String) : List Term → List Term
    | [] => []
    | c :: cs => replaceConst a b c :: replaceConstLst a b cs
end

mutual
  theorem numConsts_replaceConst (a b : String) (e : Term) :
      numConsts (replaceConst a b e) = numConsts e := by
    match e with
    | const c =>
      simp [replaceConst]; split <;> simp [numConsts]
    | app f cs =>
      simp [replaceConst, numConsts, numConsts_replaceConstLst a b cs]

  theorem numConsts_replaceConstLst (a b : String) (es : List Term) :
      numConstsLst (replaceConstLst a b es) = numConstsLst es := by
    match es with
    | [] => simp [replaceConstLst, numConstsLst]
    | c :: cs =>
      simp [replaceConstLst, numConstsLst, numConsts_replaceConst a b c,
            numConsts_replaceConstLst a b cs]
end
```
:::

# 의존적 패턴 매칭
%%%
tag := "dependent-pattern-matching"
%%%


::::setup
```
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)

def map (f : α → β) : Vect α n → Vect β n
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

def zip : Vect α n → Vect β n → Vect (α × β) n
  | .nil, .nil => .nil
  | .cons x xs, .cons y ys => .cons (x, y) (zip xs ys)

def unzip : Vect (α × β) n → (Vect α n × Vect β n)
  | .nil => (.nil, .nil)
  | .cons (x, y) xys =>
    let (xs, ys) := unzip xys
    (.cons x xs, .cons y ys)

def tail : Vect α (n + 1) → Vect α n
  | .cons x xs => xs

variable {v : Vect α (n + 1)}
open Vect
```

:::leanFirst
{ref "pattern-matching"}[패턴 매칭]에서 본 예제는 모두 {lit}`casesOn`과 {lit}`recOn`으로 쉽게 작성할 수 있다. 그러나 {leanRef}`Vect α n`처럼 인덱스가 붙은 귀납적 타입족에서는 항상 그렇지는 않다. 경우를 나누면 인덱스 값이 제약되기 때문이다. 방정식 컴파일러가 없으면 {lean}`map`, {lean}`zip`, {lean}`unzip`처럼 아주 단순한 함수도 재귀자로 정의하느라 반복되는 코드가 많이 필요하다. 어떤 점이 어려운지 알아보기 위해 벡터 {lean}`v : Vect α (n + 1)`를 받아 첫 원소를 삭제하는 함수 {lean}`tail`을 어떻게 정의할지 생각해 보자.

```lean
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n + 1)
```
:::



먼저 함수 {name}`Vect.casesOn`을 쓰는 방법을 생각할 수 있다.

```signature
Vect.casesOn.{u, v}
  {α : Type v} {motive : (a : Nat) → Vect α a → Sort u}
  {a : Nat}
  (t : Vect α a)
  (nil : motive 0 nil)
  (cons : (a : α) → {n : Nat} → (a_1 : Vect α n) →
    motive (n + 1) (cons a a_1)) :
  motive a t
```


그런데 {name}`nil`의 경우에는 어떤 값을 반환해야 할까? {lean}`v`의 타입이 {lean}`Vect α (n + 1)`이면 {name}`nil`일 수 _없다_. 문제는 이를 {name}`Vect.casesOn`에 어떻게 알려 줄지 분명하지 않다는 점이다.

::::

한 가지 해결 방법은 보조 함수를 정의하는 것이다.

```lean
set_option linter.unusedVariables false
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def tailAux (v : Vect α m) : m = n + 1 → Vect α n :=
  Vect.casesOn (motive := fun x _ => x = n + 1 → Vect α n) v
    (fun h : 0 = n + 1 => Nat.noConfusion h)
    (fun (a : α) (m : Nat) (as : Vect α m) =>
     fun (h : m + 1 = n + 1) =>
       Nat.noConfusion h (fun h1 : m = n => h1 ▸ as))

def tail (v : Vect α (n+1)) : Vect α n :=
  tailAux v rfl
-----
end Vect
```

{leanRef}`nil`인 경우 {leanRef (in := "m = n + 1")}`m`에는 {leanRef}`0`이 들어가고, {leanRef}`Nat.noConfusion`은 {leanRef}`0 = n + 1`이 불가능하다는 사실을 사용한다. 그 밖의 경우 {leanRef}`v`는 {lit}`cons `{leanRef}`a`{lit}` `{leanRef}`as` 형태다. 따라서 {leanRef}`as`를 길이 {leanRef (in := "m + 1 = n + 1")}`m`인 벡터에서 길이 {leanRef (in := "m + 1= n + 1")}`n`인 벡터로 변환해 반환하면 된다.

{leanRef}`tail`을 정의할 때 어려운 점은 인덱스 사이의 관계를 유지하는 것이다. {leanRef}`tailAux`에서 가정 {leanRef}`m = n + 1`은 {leanRef (in:="m = n + 1")}`n`과 소전제에 해당하는 인덱스 사이의 관계를 전달한다. 또 {leanRef}`0 = n + 1`인 경우에는 도달할 수 없으므로, 그런 경우를 없애는 표준 방법인 {leanRef}`Nat.noConfusion`을 쓴다.

:::leanFirst
하지만 함수 {leanRef}`tail`은 재귀 등식으로 쉽게 정의할 수 있다. 방정식 컴파일러가 반복적인 코드를 모두 자동으로 생성해 준다. 비슷한 예를 몇 가지 더 살펴보자.

```lean
set_option linter.unusedVariables false
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def head : {n : Nat} → Vect α (n+1) → α
  | n, cons a as => a

def tail : {n : Nat} → Vect α (n+1) → Vect α n
  | n, cons a as => as

theorem eta : ∀ {n : Nat} (v : Vect α (n+1)), cons (head v) (tail v) = v
  | n, cons a as => rfl

def map (f : α → β → γ) : {n : Nat} → Vect α n → Vect β n → Vect γ n
  | 0,   nil,       nil       => nil
  | n+1, cons a as, cons b bs => cons (f a b) (map f as bs)

def zip : {n : Nat} → Vect α n → Vect β n → Vect (α × β) n
  | 0,   nil,       nil       => nil
  | n+1, cons a as, cons b bs => cons (a, b) (zip as bs)
------
end Vect
```
:::

{leanRef}`head`{lit}` `{leanRef}`nil`처럼 ‘도달할 수 없는’ 경우의 재귀 등식은 생략할 수 있다. 인덱스가 붙은 타입족에 대해 자동으로 생성한 정의는 상당히 복잡하다. 예를 들어 다음과 같다.

```lean
set_option linter.unusedVariables false
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
-------
def zipWith (f : α → β → γ) : {n : Nat} → Vect α n → Vect β n → Vect γ n
  | 0,   nil,       nil       => nil
  | n+1, cons a as, cons b bs => cons (f a b) (zipWith f as bs)

#print zipWith
#print zipWith.match_1
------
end Vect
```

:::setup
```
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
```

함수 {leanRef}`zipWith`를 직접 정의하는 일은 {leanRef}`tail`보다 더 번거롭다. {name}`Vect.recOn`, {name}`Vect.casesOn`, {name}`Vect.noConfusion`을 사용해 직접 정의해 보라.
:::

# 접근 불가능 패턴
%%%
tag := "inaccessible-patterns"
%%%

의존적 매칭 패턴에서 어떤 인수는 정의에 꼭 필요하지 않더라도 식의 타입을 올바르게 특수화하려면 포함해야 한다. Lean에서는 그런 부분항을 패턴 매칭에서 _접근 불가능_한 것으로 표시할 수 있다. 예를 들어 왼쪽에 나타나는 항이 변수도 생성자 적용도 아닐 때는 패턴 매칭의 대상으로 적절하지 않으므로 이 표시가 필요하다. 이런 접근 불가능 패턴은 패턴에서 ‘어떤 값이든 상관없는’ 부분으로 볼 수 있다. {lit}`.(t)`를 써서 부분항을 접근 불가능하게 지정할 수 있다. 접근 불가능 패턴을 추론할 수 있다면 {lit}`_`로 써도 된다.

:::leanFirst
다음 예에서는 ‘{leanRef (in := "(f :")}`f`의 상에 속한다’는 성질을 정의하는 귀납적 타입을 선언한다. 타입 {leanRef}`ImageOf f b`의 원소는 {leanRef (in := "ImageOf f b")}`b`가 {leanRef (in := "ImageOf f b")}`f`의 상에 속한다는 증거로 볼 수 있으며, 생성자 {leanRef}`imf`가 그런 증거를 만든다. 그러면 임의의 함수 {leanRef (in := "inverse {f")}`f`에 대해, {leanRef (in := "inverse {f")}`f`의 상에 속하는 값을 받아 그 값으로 보내지는 원소를 돌려주는 ‘역함수’를 정의할 수 있다. 타입 규칙에 따라 첫 번째 인수에 {leanRef (in := ".(f a)")}`f a`를 써야 한다. 하지만 이 항은 변수도 생성자 적용도 아니므로 패턴 매칭으로 정의하는 데 관여하지 않는다. 아래 함수 {leanRef}`inverse`를 정의하려면 {leanRef (in := ".(f a)")}`f a`를 접근 불가능하다고 표시해야 한다.

```lean
inductive ImageOf {α β : Type u} (f : α → β) : β → Type u where
  | imf : (a : α) → ImageOf f (f a)

open ImageOf

def inverse {f : α → β} : (b : β) → ImageOf f b → α
  | .(f a), imf a => a

def inverse' {f : α → β} : (b : β) → ImageOf f b → α
  | _, imf a => a
```
:::

위 예에서 접근 불가능 표기는 {leanRef (in := ".(f a)")}`f`가 패턴 매칭의 변수가 _아님_을 명확히 나타낸다.

:::leanFirst
접근 불가능 패턴은 의존적 패턴 매칭을 쓰는 정의의 뜻을 명확히 하고 동작을 제어하는 데 쓸 수 있다. 두 벡터의 원소를 각각 더하는 함수 {leanRef}`Vect.add`의 다음 정의를 살펴보자. 원소 타입에는 해당 덧셈 함수가 있다고 가정한다.

```lean
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)

def Vect.add [Add α] : {n : Nat} → Vect α n → Vect α n → Vect α n
  | 0,   nil,       nil       => nil
  | n+1, cons a as, cons b bs => cons (a + b) (add as bs)
```
:::

인수 {leanRef}`{n : Nat}`은 정의 전체에 걸쳐 고정될 수 없으므로 콜론 뒤에 나온다. 이 정의를 구현할 때 방정식 컴파일러는 첫 인수가 {leanRef}`0`인지 {leanRef}`n+1` 형태인지부터 나눈다. 이어서 다음 두 인수에 대해 중첩된 경우 분할을 수행하고, 각 경우에서 첫 패턴과 양립할 수 없는 경우를 제외한다.

사실 첫 인수에 대해 경우를 나눌 필요는 없다. 두 번째 인수에 대해 경우를 나누면 {leanRef}`Vect`의 제거자 {lit}`casesOn`이 첫 인수를 자동으로 추상화해 {leanRef}`0`과 {leanRef}`n + 1`로 바꾼다. 접근 불가능 패턴을 사용하면 방정식 컴파일러가 {leanRef}`n`에 대해 경우를 나누지 않도록 할 수 있다.

```lean
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def add [Add α] : {n : Nat} → Vect α n → Vect α n → Vect α n
  | .(_), nil,       nil       => nil
  | .(_), cons a as, cons b bs => cons (a + b) (add as bs)
-------
end Vect
```

한 위치를 접근 불가능 패턴으로 표시하면 방정식 컴파일러에 두 가지를 알려 준다. 첫째, 다른 인수의 제약으로 해당 인수의 형태를 추론해야 한다. 둘째, 첫 인수는 패턴 매칭에 참여하지 _않는다_.

편의상 접근 불가능 패턴 {leanRef}`.(_)`는 {lit}`_`로 쓸 수 있다.

```lean
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def add [Add α] : {n : Nat} → Vect α n → Vect α n → Vect α n
  | _, nil,       nil       => nil
  | _, cons a as, cons b bs => cons (a + b) (add as bs)
-------
end Vect
```

앞서 말했듯 인수 {leanRef}`{n : Nat}`은 정의 전체에서 고정할 수 없으므로 패턴 매칭에 참여한다. Lean은 이런 추가 매칭 대상을 명시적으로 적도록 요구하는 대신 자동으로 포함한다.

```lean
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def add [Add α] {n : Nat} : Vect α n → Vect α n → Vect α n
  | nil,       nil       => nil
  | cons a as, cons b bs => cons (a + b) (add as bs)
-------
end Vect
```

자동 바인딩 암시적 인수 기능을 함께 쓰면 선언을 더 단순화하여 다음과 같이 적을 수 있다.

```lean
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def add [Add α] : Vect α n → Vect α n → Vect α n
  | nil,       nil       => nil
  | cons a as, cons b bs => cons (a + b) (add as bs)
-------
end Vect
```

이 기능을 이용하면 앞 절에서 정의한 다른 벡터 함수도 다음과 같이 더 간결하게 적을 수 있다.

```lean
set_option linter.unusedVariables false
inductive Vect (α : Type u) : Nat → Type u
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n+1)
namespace Vect
------
def head : Vect α (n+1) → α
  | cons a as => a

def tail : Vect α (n+1) → Vect α n
  | cons a as => as

theorem eta : (v : Vect α (n+1)) → cons (head v) (tail v) = v
  | cons a as => rfl

def map (f : α → β → γ) : Vect α n → Vect β n → Vect γ n
  | nil,       nil       => nil
  | cons a as, cons b bs => cons (f a b) (map f as bs)

def zip : Vect α n → Vect β n → Vect (α × β) n
  | nil,       nil       => nil
  | cons a as, cons b bs => cons (a, b) (zip as bs)
-------
end Vect
```

# 매치 식
%%%
tag := "match-expressions"
%%%

Lean은 여러 함수형 언어에서 쓰이는 {kw}`match`-{kw}`with` 식을 컴파일하는 기능도 제공한다.

```lean
set_option linter.unusedVariables false
------
def isNotZero (m : Nat) : Bool :=
  match m with
  | 0     => false
  | n + 1 => true
```

일반적인 패턴 매칭 정의와 크게 다르지 않아 보인다. 중요한 것은 {kw}`match`가 식의 어느 위치에도 올 수 있고, 임의의 인수를 받을 수 있다는 점이다.

```lean
set_option linter.unusedVariables false
-------
def isNotZero (m : Nat) : Bool :=
  match m with
  | 0     => false
  | n + 1 => true

def filter (p : α → Bool) : List α → List α
  | []      => []
  | a :: as =>
    match p a with
    | true => a :: filter p as
    | false => filter p as

example : filter isNotZero [1, 0, 0, 3, 0] = [1, 3] := rfl
```

다른 예를 보자.

```lean
def foo (n : Nat) (b c : Bool) :=
  5 + match n - 5, b && c with
      | 0,     true  => 0
      | m + 1, true  => m + 7
      | 0,     false => 5
      | m + 1, false => m + 3

#eval foo 7 true false

example : foo 7 true false = 9 := rfl
```

Lean은 내부에서 {kw}`match` 구문으로 시스템 전반의 패턴 매칭을 구현한다. 따라서 다음 네 정의는 결과적으로 모두 같은 효과를 낸다.

```lean
def bar₁ : Nat × Nat → Nat
  | (m, n) => m + n

def bar₂ (p : Nat × Nat) : Nat :=
  match p with
  | (m, n) => m + n

def bar₃ : Nat × Nat → Nat :=
  fun (m, n) => m + n

def bar₄ (p : Nat × Nat) : Nat :=
  let (m, n) := p; m + n
```

이 여러 형태는 명제를 분해하는 데도 마찬가지로 유용하다.

```lean
variable (p q : Nat → Prop)

example : (∃ x, p x) → (∃ y, q y) → ∃ x y, p x ∧ q y
  | ⟨x, px⟩, ⟨y, qy⟩ => ⟨x, y, px, qy⟩

example (h₀ : ∃ x, p x) (h₁ : ∃ y, q y)
        : ∃ x y, p x ∧ q y :=
  match h₀, h₁ with
  | ⟨x, px⟩, ⟨y, qy⟩ => ⟨x, y, px, qy⟩

example : (∃ x, p x) → (∃ y, q y) → ∃ x y, p x ∧ q y :=
  fun ⟨x, px⟩ ⟨y, qy⟩ => ⟨x, y, px, qy⟩

example (h₀ : ∃ x, p x) (h₁ : ∃ y, q y)
        : ∃ x y, p x ∧ q y :=
  let ⟨x, px⟩ := h₀
  let ⟨y, qy⟩ := h₁
  ⟨x, y, px, qy⟩
```


# 연습문제
%%%
tag := none
xrefTag := some (.provided "Lean-4___-_________-______-______--Induction-and-Recursion--Exercises")
%%%

```setup

open List

variable {xs : List α} {n : Nat}

```

1. 이름 충돌을 피하기 위해 이름 공간 {lit}`Hidden`을 열고, 방정식 컴파일러로 자연수의 덧셈, 곱셈, 거듭제곱을 정의하라. 그런 다음 방정식 컴파일러로 이 연산들의 기본 성질을 몇 가지 이끌어 내라.

2. 마찬가지로 방정식 컴파일러로 {lean}`reverse` 같은 기본적인 리스트 연산을 몇 가지 정의하고, 리스트에 관한 정리를 귀납법으로 증명하라. 예를 들어 임의의 리스트 {lean}`xs`에 대해 {lean}`reverse (reverse xs) = xs`임을 증명할 수 있다.

3. 자연수에서 이전 값 전체를 이용해 재귀하는 함수를 직접 정의하라. 마찬가지로 {name}`WellFounded.fix`를 직접 어떻게 정의할 수 있을지도 생각해 보라.

4. {ref "dependent-pattern-matching"}[의존적 패턴 매칭]의 예에 따라 두 벡터를 이어 붙이는 함수를 정의하라. 까다로운 문제로, 보조 함수를 정의해야 한다.

5.  :::leanFirst

    다음 산술 식의 타입을 살펴보라. {leanRef}`var`{lit}` `{lean}`n`은 변수 {lit}`vₙ`을 나타내고, {leanRef}`const`{lit}` `{lean}`n`은 값이 {lean}`n`인 상수를 나타낸다.

    ```lean
    inductive Expr where
      | const : Nat → Expr
      | var : Nat → Expr
      | plus : Expr → Expr → Expr
      | times : Expr → Expr → Expr
    deriving Repr

    open Expr

    def sampleExpr : Expr :=
      plus (times (var 0) (const 7)) (times (const 2) (var 1))
    ```
    :::

    여기서 {leanRef}`sampleExpr`는 {lit}`(v₀ * 7) + (2 * v₁)`을 나타낸다.

    :::leanFirst
    각 {leanRef}`var n`을 {leanRef}`v n`으로 평가하여 이런 식의 값을 구하는 함수를 작성하라.

    ```lean
    inductive Expr where
      | const : Nat → Expr
      | var : Nat → Expr
      | plus : Expr → Expr → Expr
      | times : Expr → Expr → Expr
      deriving Repr
    open Expr
    def sampleExpr : Expr :=
      plus (times (var 0) (const 7)) (times (const 2) (var 1))
    ------
    def eval (v : Nat → Nat) : Expr → Nat
      | const n     => sorry
      | var n       => v n
      | plus e₁ e₂  => sorry
      | times e₁ e₂ => sorry

    def sampleVal : Nat → Nat
      | 0 => 5
      | 1 => 6
      | _ => 0

    -- Try it out. You should get 47 here.
    -- #eval eval sampleVal sampleExpr
    ```
    :::

    :::leanFirst
    {lean}`5 + 7`과 같은 부분항을 {lean}`12`로 단순화하는 ‘상수 결합’을 구현하라. 보조 함수 {leanRef}`simpConst`로 함수 ‘fuse’를 정의하라. 덧셈이나 곱셈을 단순화할 때 먼저 인수들을 재귀적으로 단순화한 뒤 {leanRef}`simpConst`를 적용해 그 결과를 단순화하라.

    ```lean
    inductive Expr where
      | const : Nat → Expr
      | var : Nat → Expr
      | plus : Expr → Expr → Expr
      | times : Expr → Expr → Expr
      deriving Repr
    open Expr
    def eval (v : Nat → Nat) : Expr → Nat
      | const n     => sorry
      | var n       => v n
      | plus e₁ e₂  => sorry
      | times e₁ e₂ => sorry
    ------
    def simpConst : Expr → Expr
      | plus (const n₁) (const n₂)  => const (n₁ + n₂)
      | times (const n₁) (const n₂) => const (n₁ * n₂)
      | e                           => e

    def fuse : Expr → Expr := sorry

    theorem simpConst_eq (v : Nat → Nat)
            : ∀ e : Expr, eval v (simpConst e) = eval v e :=
      sorry

    theorem fuse_eq (v : Nat → Nat)
            : ∀ e : Expr, eval v (fuse e) = eval v e :=
      sorry
    ```
    :::

    마지막 두 정리는 이 정의가 값을 보존함을 보인다.
