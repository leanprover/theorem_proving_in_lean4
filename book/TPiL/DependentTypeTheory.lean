-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual

import TPiL.Examples

open TPiL

open Verso.Genre Manual

#doc (Manual) "의존 타입 이론" =>
%%%
tag := "dependent-type-theory"
file := "Dependent-Type-Theory"
htmlSplit := .never
%%%

의존 타입 이론은 표현력이 뛰어난 언어다. 복잡한 수학적 주장을 표현하고 복잡한 하드웨어나 소프트웨어의 명세를 작성할 수 있다. 또 이 둘에 관해 같은 방식으로 자연스럽게 추론할 수 있다. Lean은 구성 계산법의 한 형태를 바탕으로 한다. 여기에는 가산 개의 *비누적 유니버스*(non-cumulative universe)로 이루어진 계층과 귀납적 타입이 있다. 이 장을 마칠 때쯤이면 이 말이 뜻하는 바를 상당 부분 이해하게 될 것이다.

# 단순 타입 이론
%%%
tag := "simple-type-theory"
%%%

‘타입 이론’이라는 이름은 모든 식에 대응하는 *타입*(type)이 있다는 데서 나왔다. 예를 들어 주어진 문맥에서 {lit}`x + 0`은 자연수를, {lit}`f`는 자연수에 대한 함수를 나타낼 수 있다. 좀 더 정확하게 말하면 Lean에서 *자연수*(natural number)는 *임의 정밀도*(arbitrary precision)의 *부호 없는 정수*(unsigned integer)다.

다음 예제에서는 Lean에서 대상을 선언하고 그 타입을 확인하는 방법을 살펴본다.

```lean
/- Define some constants. -/

def m : Nat := 1       -- m is a natural number
def n : Nat := 0
def b1 : Bool := true  -- b1 is a Boolean
def b2 : Bool := false

/- Check their types. -/

#check m            -- message: m : Nat
#check n
#check n + 0        -- message: n + 0 : Nat
#check m * (n + 0)  -- message: m * (n + 0) : Nat
#check b1           -- message: b1 : Bool
-- "&&" is the Boolean and
#check b1 && b2     -- message: b1 && b2 : Bool
-- Boolean or
#check b1 || b2     -- message: b1 || b2 : Bool
-- Boolean "true"
#check true         -- message: Bool.true : Bool

/- Evaluate -/

#eval 5 * 4         -- message: 20
#eval m + 2         -- message: 3
#eval b1 && b2      -- message: false
```

{lit}`/-`와 {lit}`-/` 사이에 적은 내용은 블록 주석이므로 Lean이 무시한다. 마찬가지로 두 대시 {lean}`--` 뒤부터 줄 끝까지도 Lean이 무시하는 주석이다. 블록 주석 안에 다른 블록 주석을 넣을 수 있으므로, 여러 프로그래밍 언어에서처럼 코드의 일부를 통째로 주석 처리할 수 있다.

{kw}`def` 키워드로 현재 Lean 환경에 새 상수 기호를 선언할 수 있다. 위 예제에서 {leanRef}`def m : Nat := 1`은 타입이 {lean}`Nat`이고 값이 {leanRef}`1`인 새 *상수*(constant) {leanRef}`m`을 정의한다. {kw}`#check`를 써서 각 상수의 타입을 확인할 수 있다. Lean에서 시스템에 정보를 요청하는 보조 명령은 보통 해시 기호(#)로 시작한다. {kw}`#eval`은 주어진 식을 평가하라는 명령이다. 직접 상수를 선언하고 여러 식의 타입을 확인해 보자. 이렇게 Lean에서 새 대상을 선언해 보면 시스템의 동작을 익힐 수 있다.

:::setup
```
variable (a b : Type)
```
*단순 타입 이론*(simple type theory)의 장점은 기존 타입으로 새 타입을 만들 수 있다는 점이다. 예를 들어 {lean}`a`와 {lean}`b`가 타입이면 {lean}`a -> b`는 {lean}`a`에서 {lean}`b`로 가는 함수를 나타내는 *함수 타입*(function type)이다. {lean}`a × b`는 {lean}`a`의 원소 하나와 {lean}`b`의 원소 하나로 이루어진 쌍의 타입이며, 이를 *데카르트 곱*(Cartesian product)이라고 한다. 여기서 {lit}`×`는 유니코드 기호다. 유니코드를 적절히 쓰면 읽기 쉬워지고, 오늘날의 편집기는 모두 유니코드를 잘 지원한다. Lean 표준 라이브러리에서는 타입을 그리스 문자로 나타내거나 {lit}`->`를 더 간결한 유니코드 기호 {lit}`→`로 나타내는 경우가 많다.
:::

```lean (check := false)
#check Nat → Nat      -- type the arrow as “\to” or "\r"
#check Nat -> Nat     -- alternative ASCII notation

#check Nat × Nat      -- type the product as "\times"
#check Prod Nat Nat   -- alternative notation

#check Nat → Nat → Nat
#check Nat → (Nat → Nat)  -- same type as above

#check Nat × Nat → Nat
#check (Nat → Nat) → Nat -- a "functional"
```
```lean
#check Nat.succ     -- message: Nat.succ (n : Nat) : Nat
#check (0, 1)       -- message: (0, 1) : Nat × Nat
#check Nat.add      -- message: Nat.add : Nat → Nat → Nat

#check Nat.succ 2   -- message: Nat.succ 2 : Nat
#check Nat.add 3    -- message: Nat.add 3 : Nat → Nat
#check Nat.add 5 2  -- message: Nat.add 5 2 : Nat
#check (5, 9).1     -- message: (5, 9).fst : Nat
#check (5, 9).2     -- message: (5, 9).snd : Nat

#eval Nat.succ 2   -- message: 3
#eval Nat.add 5 2  -- message: 7
#eval (5, 9).1     -- message: 5
#eval (5, 9).2     -- message: 9
```

이번에도 직접 몇 가지 예제를 시도해 보자.

기본 구문을 살펴보자. 유니코드 화살표 {lit}`→`를 입력하려면 {kbd}`\to`, {kbd}`\r`, {kbd}`\->` 가운데 하나를 입력한다. ASCII 표기인 {lit}`->`를 써도 된다. 따라서 {lean}`Nat -> Nat`과 {lean}`Nat → Nat`은 같은 뜻이다. 둘 다 자연수를 입력받아 자연수를 반환하는 함수의 타입이다. 데카르트 곱을 나타내는 유니코드 기호 {lit}`×`를 입력하려면 {kbd}`\times`를 입력한다. 여러 타입을 두루 나타낼 때는 보통 {lit}`α`, {lit}`β`, {lit}`γ`처럼 소문자 그리스 문자를 쓴다. 이 세 문자는 각각 {kbd}`\a`, {kbd}`\b`, {kbd}`\g`로 입력할 수 있다.

::::setup
```
variable (α β : Type) (f : α → β) (x : α) (m n : Nat) (p : Nat × Nat)
```
여기서 몇 가지를 더 살펴보자. 먼저 함수 {lean}`f`를 값 {lean}`x`에 적용하는 *함수 적용*(function application)은 {lean}`f x`로 나타낸다. {lean}`Nat.succ 2`가 그 예다.

타입 식에서 화살표는 오른쪽부터 묶인다. 예를 들어 {lean}`Nat.add`의 타입인 {lean}`Nat → Nat → Nat`은 {lean}`Nat → (Nat → Nat)`과 같다. 따라서 {lean}`Nat.add`는 자연수를 하나 받아 그다음 자연수를 받아 자연수를 반환하는 함수를 돌려준다고 볼 수 있다. 타입 이론에서는 자연수의 쌍을 입력받아 자연수를 반환하는 함수로 {lean}`Nat.add`를 쓰는 것보다 이런 방식이 대체로 편리하다. 예를 들어 {lean}`Nat.add`에 인수를 일부만 줄 수 있다. 앞 예제에서 {lean}`Nat.add 3`의 타입은 {lean}`Nat → Nat`이다. 즉, {lean}`Nat.add 3`은 두 번째 인수 {lean}`n`을 기다리는 함수를 반환한다. 그 함수에 이 인수를 적용하는 것은 {lean}`Nat.add 3 n`을 쓰는 것과 같다.
:::comment
```
<!-- Taking a function ``h`` of type ``Nat
× Nat → Nat`` and “redefining” it to look like ``g`` is a process
known as _currying_. -->
```
:::


앞에서 {lean}`m : Nat`과 {lean}`n : Nat`이 주어지면 {lean}`(m, n)`이 {lean}`m`과 {lean}`n`을 그 순서대로 담은 *순서쌍*(ordered pair)을 나타내고, 그 타입이 {lean}`Nat × Nat`임을 확인했다. 이렇게 자연수의 쌍을 만들 수 있다. 거꾸로 {lean}`p : Nat × Nat`이 주어지면 {lean}`p.1 : Nat`과 {lean}`p.2 : Nat`으로 두 성분을 꺼낼 수 있다.
::::

# 대상으로서의 타입
%%%
tag := "types-as-objects"
%%%

Lean의 의존 타입 이론이 단순 타입 이론을 확장하는 한 가지 방식은 타입 자체를 대상으로 다룬다는 것이다. 즉, {lean}`Nat`이나 {lean}`Bool` 같은 타입도 다른 대상과 마찬가지로 다룰 수 있다. 그러려면 이들 각각에도 타입이 있어야 한다.

```lean
#check Nat
#check Bool
#check Nat → Bool
#check Nat × Bool
#check Nat → Nat
#check Nat × Nat → Nat
#check Nat → Nat → Nat
#check Nat → (Nat → Nat)
#check Nat → Nat → Bool
#check (Nat → Nat) → Nat
```

위의 각 식은 타입이 {lean}`Type`인 대상이다. 타입에 새 상수를 선언할 수도 있다.

```lean
def α : Type := Nat
def β : Type := Bool
def F : Type → Type := List
def G : Type → Type → Type := Prod

#check α        -- message: α : Type
#check F α      -- message: F α : Type
#check F Nat    -- message: F Nat : Type
#check G α      -- message: G α : Type → Type
#check G α β    -- message: G α β : Type
#check G α Nat  -- message: G α Nat : Type
```

위 예제에서 알 수 있듯이 타입이 {lean}`Type → Type → Type`인 함수의 예를 이미 보았다. 바로 데카르트 곱 {lean}`Prod`다.

```lean
def α : Type := Nat
def β : Type := Bool

#check Prod α β       -- message: α × β : Type
#check α × β          -- message: α × β : Type

#check Prod Nat Nat   -- message: Nat × Nat : Type
#check Nat × Nat      -- message: Nat × Nat : Type
```

:::leanFirst
다른 예로, 임의의 타입 {leanRef}`α`가 주어지면 {leanRef}`List α`는 타입이 {leanRef}`α`인 원소로 이루어진 리스트의 타입을 나타낸다.

```lean
def α : Type := Nat

#check List α    -- message: List α : Type
#check List Nat  -- message: List Nat : Type
```
:::

Lean의 모든 식에 타입이 있다면, {lean}`Type` 자체의 타입은 무엇일까?

```lean
#check Type      -- message: Type : Type 1
```

이는 Lean 타입 체계에서 특히 미묘한 부분이다. Lean의 바탕에는 다음과 같은 무한한 타입 계층이 있다.

```lean
#check Type     -- message: Type : Type 1
#check Type 1   -- message: Type 1 : Type 2
#check Type 2   -- message: Type 2 : Type 3
#check Type 3   -- message: Type 3 : Type 4
#check Type 4   -- message: Type 4 : Type 5
```

:::setup
```
universe n
variable (n : Nat)
```
{lean}`Type 0`을 ‘작은’ 타입 또는 ‘보통의’ 타입이 속하는 *타입 유니버스*(type universe)라고 생각하자. {lean}`Type 1`은 {lean}`Type 0`을 원소로 포함하는 더 큰 유니버스이고, {lean}`Type 2`는 {lean}`Type 1`을 원소로 포함하는 더 큰 유니버스다. 이 계층은 무한히 이어진다. 자연수 {lean}`n`마다 {lean}`Type n`이 있다. {lean}`Type`은 {lean}`Type 0`을 줄여 쓴 것이다.
:::

```lean
#check Type
#check Type 0
```


다음 표에서 이 관계를 구체적으로 확인할 수 있다. 가로 방향으로는 유니버스가 달라지고, 세로 방향으로는 흔히 ‘차수’라고 부르는 것이 달라진다.

:::table

*
 * 소트
 * {lean}`Prop` ({lean}`Sort 0`)
 * {lean}`Type` ({lean}`Sort 1`)
 * {lean}`Type 1` ({lean}`Sort 2`)
 * {lean}`Type 2` ({lean}`Sort 3`)
 * ...

*
 * 타입
 * {lean}`True`
 * {lean}`Bool`
 * {lean}`Nat -> Type`
 * {lean}`Type -> Type 1`
 * ...

*
 * 항
 * {lean}`True.intro`
 * {lean}`true`
 * {lean}`fun n => Fin n`
 * {lean}`fun (_ : Type) => Type`
 * ...

:::

:::setup

```
universe u
variable (α : Type u)
```

어떤 연산은 여러 타입 유니버스에서 쓸 수 있도록 *유니버스 다형적*(universe polymorphic)이어야 한다. 예를 들어 {lean}`α`가 어떤 유니버스에 속하든, 그 타입 {lean}`α`로 만든 {lean}`List α`는 의미가 있어야 한다. 그래서 함수 {lean}`List`의 타입 시그니처는 다음과 같다.


```lean
#check List    -- message: List.{u} (α : Type u) : Type u
```

여기서 {lit}`u`는 여러 유니버스 수준을 나타내는 변수다. {kw}`#check`의 출력은 {lean}`α`의 타입이 {lean}`Type u`이면 {lean}`List α`의 타입도 {lean}`Type u`라는 뜻이다. 함수 {lean}`Prod`도 마찬가지로 유니버스 다형적이다.
:::

```lean
#check Prod    -- message: Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v)
```

유니버스 다형적인 상수를 정의하려면 {kw}`universe` 명령으로 *유니버스 변수*(universe variable)를 명시적으로 선언할 수 있다.

```lean
universe u

def F (α : Type u) : Type u := Prod α α

#check F    -- message: F.{u} (α : Type u) : Type u
```

:::leanFirst
{leanRef}`F`를 정의할 때 *유니버스 매개변수*(universe parameter)를 함께 지정하면 {kw}`universe` 명령을 생략할 수 있다.

```lean
def F.{u} (α : Type u) : Type u := Prod α α

#check F    -- message: F.{u} (α : Type u) : Type u
```
:::

# 함수 추상화와 평가
%%%
tag := "function-abstraction-and-evaluation"
%%%

Lean에서는 다음과 같이 {kw}`fun`이나 {kw}`λ` 키워드로 식에서 함수를 만들 수 있다.

```lean
#check fun (x : Nat) => x + 5   -- message: fun x => x + 5 : Nat → Nat
-- λ and fun mean the same thing
#check λ (x : Nat) => x + 5     -- message: fun x => x + 5 : Nat → Nat
```

이 예제에서는 Lean이 타입 {lean}`Nat`을 추론할 수 있다.
```lean
#check fun x => x + 5   -- message: fun x => x + 5 : Nat → Nat
#check λ x => x + 5     -- message: fun x => x + 5 : Nat → Nat
```

람다 함수에 필요한 인수를 전달하면 그 결과를 구하는 *평가*(evaluation)를 수행할 수 있다.

```lean
#eval (λ x : Nat => x + 5) 10    -- message: 15
```

:::setup
```
variable {x : α} {t : β}
```

다른 식으로부터 함수를 만드는 과정을 *람다 추상화*(lambda abstraction)라고 한다. 변수 {lean}`x : α`가 있고 식 {lean}`t : β`를 만들 수 있다고 하자. 그러면 {lean}`fun (x : α) => t`와 같은 뜻인 {lean}`λ (x : α) => t`는 타입이 {lean}`α → β`인 대상이다. 이 함수는 {lean}`α`에서 {lean}`β`로 가며 임의의 값 {leanRef}`x`를 값 {leanRef}`t`에 대응시킨다.
:::

예제를 더 살펴보자.

```lean
#check fun x : Nat => fun y : Bool => if not y then x + 1 else x + 2
#check fun (x : Nat) (y : Bool) => if not y then x + 1 else x + 2
#check fun x y => if not y then x + 1 else x + 2   -- message: fun x y => if (!y) = true then x + 1 else x + 2 : Nat → Bool → Nat
```

Lean은 위의 세 예제를 모두 같은 식으로 해석한다. 마지막 식에서는 {leanRef}`if not y then x + 1 else x + 2`를 보고 {leanRef}`x`와 {leanRef}`y`의 타입을 추론한다.

수학에서 자주 쓰는 함수 연산 몇 가지도 람다 추상화로 표현할 수 있다.

```lean
def f (n : Nat) : String := toString n
def g (s : String) : Bool := s.length > 0

#check fun x : Nat => x        -- message: fun x => x : Nat → Nat
#check fun x : Nat => true     -- message: fun x => true : Nat → Bool
#check fun x : Nat => g (f x)  -- message: fun x => g (f x) : Nat → Bool
#check fun x => g (f x)        -- message: fun x => g (f x) : Nat → Bool
```

각 식이 무엇을 뜻하는지 생각해 보자. {lean}`fun x : Nat => x`는 입력을 그대로 반환하는 {lean}`Nat`의 *항등 함수*(identity function)다. {lean}`fun x : Nat => true`는 항상 {lean}`true`를 반환하는 *상수 함수*(constant function)이고, {leanRef}`fun x : Nat => g (f x)`는 {leanRef}`f`를 적용한 뒤 {leanRef}`g`를 적용하는 합성 함수다. 일반적으로 *타입 명시*(type annotation)를 생략하면 Lean이 타입을 추론할 수 있다. 예를 들어 {leanRef}`fun x : Nat => g (f x)`를 {leanRef}`fun x => g (f x)`로 쓸 수 있다.

:::leanFirst
함수를 매개변수로 받아 {leanRef}`f`와 {leanRef}`g`라는 이름을 붙이면 본문에서 그 함수를 사용할 수 있다.

```lean
#check fun (g : String → Bool) (f : Nat → String) (x : Nat) => g (f x)
```
:::

타입도 매개변수로 받을 수 있다.

```lean
#check fun (α β γ : Type) (g : β → γ) (f : α → β) (x : α) => g (f x)
```
마지막 식은 타입 {leanRef}`α`, {leanRef}`β`, {leanRef}`γ`와 함수 {leanRef}`g : β → γ`, {leanRef}`f : α → β`를 받아 {leanRef}`g`와 {leanRef}`f`의 합성 함수를 반환하는 함수를 나타낸다. (이 함수의 타입을 이해하려면 아래에서 설명하는 의존 곱을 알아야 한다.)

:::setup
```
variable (α : Type) (t : β)
-- Avoid warnings
axiom whatever : α
def b : γ := whatever
```

*람다 식*(lambda expression)의 일반적인 형태는 {lean}`fun (x : α) => t`이다. 변수 {leanRef}`x`는 *묶인 변수*(bound variable)다. 다른 값이 들어갈 자리를 나타내는 이름이며, 그 이름을 쓸 수 있는 *범위*(scope)는 식 {leanRef}`t` 안으로 한정된다. 예를 들어 {lean}`fun (b : β) (x : α) => b`에 나오는 변수 {lit}`b`는 앞에서 선언한 상수 {lean}`b`와 관계가 없다. 이 식은 {lean}`fun (u : β) (z : α) => u`와 같은 함수를 나타낸다.


형식적으로는 묶인 변수의 이름만 바꾸어 같아지는 두 식을 *알파 동치*(alpha equivalent)라고 하며, 같은 식으로 간주한다. Lean도 이 동치를 인식한다.
:::

:::setup
```
variable (t : α → β) (s : α)
```
*항*(term) {lean}`t : α → β`를 항 {lean}`s : α`에 적용하면 식 {lean}`t s : β`를 얻는다. 앞의 예제로 돌아가 묶인 변수의 이름을 더 분명하게 바꾼 뒤, 다음 식의 타입을 확인해 보자.
:::

```lean
#check (fun x : Nat => x) 1     -- message: (fun x => x) 1 : Nat
#check (fun x : Nat => true) 1  -- message: (fun x => true) 1 : Bool

def f (n : Nat) : String := toString n
def g (s : String) : Bool := s.length > 0

#check
  (fun (α β γ : Type) (u : β → γ) (v : α → β) (x : α) => u (v x)) Nat String Bool g f 0
```

예상대로 {lean}`(fun x : Nat =>  x) 1`의 타입은 {lean}`Nat`이다. 한 걸음 더 나아가면, 식 {lean}`(fun x : Nat => x)`를 {lean}`1`에 적용했을 때 값 {lean}`1`이 나와야 한다. 실제로 아래에서 그 결과를 확인할 수 있다.

```lean
#eval (fun x : Nat => x) 1     -- message: 1
#eval (fun x : Nat => true) 1  -- message: true
```

이런 항이 어떻게 평가되는지는 뒤에서 살펴본다. 여기서는 의존 타입 이론의 중요한 특징에 주목하자. 모든 항에는 계산 동작이 있으며, 그 동작에 따라 항을 일정한 형태로 바꾸는 *정규화*(normalization)를 생각할 수 있다. 원칙적으로 두 항을 축약한 값이 같으면 두 항이 *정의적으로 같다*(definitionally equal)고 한다. Lean의 타입 검사기는 이런 항을 같은 것으로 취급하며, 가능한 한 이런 같음을 알아내고 활용한다.

Lean은 완전한 프로그래밍 언어다. 바이너리 실행 파일을 만드는 컴파일러와 대화형 인터프리터가 있다. 식은 {kw}`#eval` 명령으로 실행할 수 있으며, 작성한 함수를 시험할 때 이 명령을 쓰는 것이 좋다.

:::comment
```
<!--
Note that `#eval` and
`#reduce` are _not_ equivalent. The command `#eval` first compiles
Lean expressions into an intermediate representation (IR) and then
uses an interpreter to execute the generated IR. Some builtin types
(e.g., `Nat`, `String`, `Array`) have a more efficient representation
in the IR. The IR has support for using foreign functions that are
opaque to Lean.

In contrast, the ``#reduce`` command relies on a reduction engine
similar to the one used in Lean's trusted kernel, the part of Lean
that is responsible for checking and verifying the correctness of
expressions and proofs. It is less efficient than ``#eval``, and
treats all foreign functions as opaque constants. You will learn later
that there are some other differences between the two commands.
-->
```
:::

# 정의
%%%
tag := "definitions"
%%%

{kw}`def` 키워드는 새 대상에 이름을 붙여 선언하는 주요 방법 가운데 하나다.

```lean
def double (x : Nat) : Nat :=
  x + x
```

다른 프로그래밍 언어의 함수에 익숙하다면 이 형태가 더 친숙할 수 있다. {leanRef}`double`은 타입이 {lean}`Nat`인 *매개변수*(parameter) {leanRef}`x`를 받는 함수로 정의한다. 호출 결과는 {leanRef}`x + x`이므로 반환 타입은 {lean}`Nat`이다. 다음과 같이 함수를 호출할 수 있다.

```lean
def double (x : Nat) : Nat :=
 x + x
-----
#eval double 3    -- message: 6
```

이 경우 {kw}`def`로 이름 붙인 {kw}`fun`을 만든다고 생각할 수 있다. 아래 코드는 같은 결과를 낸다.

```lean
def double : Nat → Nat :=
  fun x => x + x

#eval double 3    -- message: 6
```

Lean이 타입을 추론하기에 충분한 정보가 있으면 타입 표기를 생략할 수 있다. 타입 추론은 Lean에서 중요한 기능이다.

```lean
def double :=
  fun (x : Nat) => x + x
```

정의의 일반적인 형태는 {lit}`def foo : α := bar`이다. 여기서 {lit}`α`는 식 {lit}`bar`의 타입이다. 대개 Lean이 {lit}`α`를 추론할 수 있지만, 타입을 명시하는 편이 좋을 때가 많다. 의도가 분명해지고, 정의의 오른쪽에 있는 식의 타입이 명시한 타입과 맞지 않으면 Lean이 오류를 표시한다.

오른쪽의 {lit}`bar`에는 람다 식을 포함해 어떤 식이든 쓸 수 있다. 따라서 다음처럼 {kw}`def`로 값에 이름만 붙일 수도 있다.

```lean
def pi := 3.141592654
```

{kw}`def`로 정의하는 함수는 매개변수를 여러 개 받을 수 있다. 두 자연수를 더하는 함수를 만들어 보자.

```lean
def add (x y : Nat) :=
  x + y

#eval add 3 2               -- message: 5
```

매개변수 목록을 다음과 같이 나누어 쓸 수도 있다.

```lean
def double (x : Nat) : Nat :=
  x + x
-----
def add (x : Nat) (y : Nat) :=
  x + y

#eval add (double 3) (7 + 9)  -- message: 22
```

여기서는 {leanRef}`double`을 호출해 {leanRef}`add`에 넘길 첫 번째 *인수*(argument)를 구했다.

{kw}`def`의 본문에는 더 복잡한 식도 쓸 수 있다.

```lean
def greater (x y : Nat) :=
  if x > y then x
  else y
```

이 함수가 어떤 값을 반환할지 짐작해 보자.

다른 함수를 입력으로 받는 함수도 정의할 수 있다. 아래 함수는 받은 함수를 두 번 호출하며, 첫 번째 호출의 결과를 두 번째 호출의 입력으로 넘긴다.

```lean
def double (x : Nat) : Nat :=
 x + x
-----
def doTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

#eval doTwice double 2   -- message: 8
```

좀 더 추상화해 아래와 같이 타입을 매개변수로 둘 수도 있다.

```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
```

{leanRef}`compose`는 각각 입력을 하나씩 받는 함수 두 개를 인수로 받는다. 함수의 타입이 {leanRef}`β → γ`와 {leanRef}`α → β`이므로, 두 번째 함수의 출력 타입과 첫 번째 함수의 입력 타입이 일치해야 한다. 그래야 두 함수를 합성할 수 있다.

{leanRef}`compose`는 타입이 {leanRef}`α`인 세 번째 인수도 받는다. 이 인수를 두 번째 함수(여기서 이름이 {leanRef}`f`인 함수)에 넘기고, 타입이 {leanRef}`β`인 결과를 첫 번째 함수(여기서 이름이 {leanRef}`g`인 함수)에 넘긴다. 첫 번째 함수가 반환하는 값의 타입은 {leanRef}`γ`이므로, {leanRef}`compose`의 반환 타입도 이 타입이다.

{leanRef}`compose`는 타입 {leanRef}`α β γ`를 어떻게 정하든 쓸 수 있다. 두 함수가 각각 매개변수를 하나씩 받고 두 번째 함수의 출력 타입과 첫 번째 함수의 입력 타입이 일치하면, {leanRef}`compose`로 이 두 함수를 합성할 수 있다. 다음 예를 보자.

```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
def double (x : Nat) : Nat :=
  x + x
-----
def square (x : Nat) : Nat :=
  x * x

#eval compose Nat Nat Nat double square 3  -- message: 18
```

:::leanFirst
Lean은 정의한 이름과 그 정의를 펼친 결과를 기본적으로 같은 것으로 취급한다. 이름을 실제로 펼칠지는 문맥에 따라 다르다. {leanRef}`Natural`을 {leanRef}`Nat`의 다른 이름으로 정의하는 다음 예를 보자.
```lean
def Natural := Nat
```

```lean +error
def Natural := Nat
------
def five : Natural := 5
-- message: failed to synthesize instance of type class
--   OfNat Natural 5
-- numerals are polymorphic in Lean, but the numeral `5` cannot be used in a context where the expected type is
--   Natural
-- due to the absence of the instance above
--
-- Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
```
:::

{kw}`def`로 정의한 이름을 *반축약 가능한*(semireducible) 이름이라고 한다. 두 항이 정의적으로 같다는 것을 확인하는 데 꼭 필요할 때는 Lean이 정의를 펼치지만, 대부분의 자동화 기능은 정의한 이름을 그대로 둔다.


# 지역 정의
%%%
tag := "local-definitions"
%%%

:::setup
```
variable (t1 : α) (t2 : β)
```

Lean에서는 {kw}`let` 키워드로 *지역 정의*(local definition)를 도입할 수 있다. 식 {lean}`let a := t1; t2`는 {leanRef}`t2`에 나타나는 모든 {leanRef}`a`를 {leanRef}`t1`으로 바꾼 결과와 정의적으로 같다.
:::

```lean
#check let y := 2 + 2; y * y   -- message: let y := 2 + 2; y * y : Nat
#eval  let y := 2 + 2; y * y   -- message: 16

def twice_double (x : Nat) : Nat :=
  let y := x + x; y * y

#eval twice_double 2   -- message: 16
```

:::setup
```
def twice_double (x : Nat) : Nat :=
  let y := x + x; y * y

variable (x : Nat)
```

여기서 {lean}`twice_double x`는 항 {lean}`(x + x) * (x + x)`와 정의적으로 같다.

:::

{kw}`let` 문을 이어 여러 값을 할당할 수 있다.

```lean
#check let y := 2 + 2; let z := y + y; z * z
#eval  let y := 2 + 2; let z := y + y; z * z   -- message: 64
```

줄을 바꾸면 {lit}`;`를 생략할 수 있다.
```lean
def t (x : Nat) : Nat :=
  let y := x + x
  y * y
```

::::leanFirst
:::setup
```
variable (t1 : α) (t2 : β)
```

식 {lean}`let a := t1; t2`와 {lean}`(fun a => t2) t1`의 의미는 매우 비슷하지만 같지는 않다. 첫 번째 식에서 {leanRef (in:="let a := t1; t2")}`t2`에 나오는 각각의 {leanRef (in:="let a := t1; t2")}`a`는 {leanRef (in:="let a := t1; t2")}`t1`을 줄여 쓴 것으로 생각하면 된다. 두 번째 식에서 {leanRef (in:="(fun a => t2) t1")}`a`는 변수다. 식 {leanRef (in:="(fun a => t2) t1")}`fun a => t2`는 그 변수 {leanRef (in:="(fun a => t2) t1")}`a`의 값과 관계없이 의미가 있어야 한다. {kw}`let`은 더 강력한 축약 수단이다. {lean}`let a := t1; t2` 형태의 식 중에는 {lean}`(fun a => t2) t1` 형태로 표현할 수 없는 것도 있다. 아래에서 {leanRef}`foo`의 정의는 타입 검사를 통과하지만 {lit}`bar`의 정의는 통과하지 못하는 이유를 생각해 보라.
:::

```lean
def foo := let a := Nat; fun x : a => x + 2
/-
  def bar := (fun a => fun x : a => x + 2) Nat
-/
```
::::



# 변수와 섹션
%%%
tag := "variables-and-sections"
%%%

다음 세 함수 정의를 살펴보자.
```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def doTwice (α : Type) (h : α → α) (x : α) : α :=
  h (h x)

def doThrice (α : Type) (h : α → α) (x : α) : α :=
  h (h (h x))
```

Lean에서 {kw}`variable` 명령을 쓰면 이런 선언을 더 간결하게 적을 수 있다.

```lean
variable (α β γ : Type)

def compose (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

def doTwice (h : α → α) (x : α) : α :=
  h (h x)

def doThrice (h : α → α) (x : α) : α :=
  h (h (h x))
```
{lean}`Type` 외에 다른 어떤 타입의 변수도 선언할 수 있다.
```lean
variable (α β γ : Type)
variable (g : β → γ) (f : α → β) (h : α → α)
variable (x : α)

def compose := g (f x)
def doTwice := h (h x)
def doThrice := h (h (h x))

#print compose
#print doTwice
#print doThrice
```
정의를 출력해 보면 세 가지 방식으로 작성한 정의가 각각 같은 결과를 낸다는 것을 확인할 수 있다.

{kw}`variable` 명령으로 변수를 선언하면 Lean은 그 변수의 이름을 참조하는 정의에 해당 변수를 묶인 변수로 넣는다. Lean은 정의에서 어떤 변수를 명시적으로 또는 암시적으로 사용하는지 알아낼 수 있다. 따라서 {leanRef}`α`, {leanRef}`β`, {leanRef}`γ`, {leanRef}`g`, {leanRef}`f`, {leanRef}`h`, {leanRef}`x`가 고정된 대상인 것처럼 정의를 작성하면 Lean이 해당 변수에 대해 자동으로 추상화한다.

이 방식으로 선언한 변수는 작업 중인 파일의 끝까지 유효하다. 변수를 쓸 수 있는 범위를 제한하려면 {kw}`section`으로 *섹션*(section)을 만든다.

```lean
section useful
  variable (α β γ : Type)
  variable (g : β → γ) (f : α → β) (h : α → α)
  variable (x : α)

  def compose := g (f x)
  def doTwice := h (h x)
  def doThrice := h (h (h x))
end useful
```

섹션을 닫으면 변수가 유효 범위를 벗어나 더 이상 참조할 수 없다.

섹션 안의 줄을 들여쓸 필요는 없다. 섹션에 이름을 붙일 필요도 없으므로, 이름 없는 {kw}`section`과 {kw}`end`를 짝지어 쓸 수 있다. 섹션에 이름을 붙였다면 닫을 때 같은 이름을 써야 한다. 섹션 안에 또 다른 섹션을 열어 새 변수를 단계적으로 선언할 수도 있다.

# 이름 공간
%%%
tag := "namespaces"
%%%

Lean에서는 정의를 *이름 공간*(namespace)으로 묶을 수 있다. 이름 공간은 계층을 이루며, 그 안에 다른 이름 공간을 둘 수 있다.

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a
  def ffa : Nat := f (f a)

  #check a
  #check f
  #check fa
  #check ffa
  #check Foo.fa
end Foo

-- #check a  -- error
-- #check f  -- error
#check Foo.a
#check Foo.f
#check Foo.fa
#check Foo.ffa

open Foo

#check a
#check f
#check fa
#check Foo.fa
```

이름 공간 {leanRef}`Foo` 안에서 선언한 식별자의 전체 이름에는 접두어 ‘{lit}`Foo.`’가 붙는다. 이름 공간 안에서는 짧은 이름으로 식별자를 참조할 수 있지만, 이름 공간을 닫은 뒤에는 전체 이름을 써야 한다. {kw}`section`과 달리 이름 공간에는 이름이 필요하다. 이름 없는 이름 공간은 최상위에 하나뿐이다.

{leanRef}`open` 명령을 쓰면 현재 문맥에서도 짧은 이름을 사용할 수 있다. 모듈을 불러올 때는 짧은 식별자에 접근할 수 있도록 그 모듈의 이름 공간을 하나 이상 여는 경우가 많다. 다른 이름 공간의 식별자와 충돌할 때처럼 전체 이름을 그대로 쓰는 편이 나을 때도 있다. 이러한 방식으로 이름 공간을 이용하면 작업 환경의 이름을 관리할 수 있다.

예를 들어 Lean은 리스트와 관련된 정의와 정리를 이름 공간 {lit}`List`에 묶어 둔다.
```lean
#check List.nil
#check List.cons
#check List.map
```
:::leanFirst
{leanRef}`open List`를 실행하면 짧은 이름을 사용할 수 있다.
```lean
open List

#check nil
#check cons
#check map
```
:::
섹션과 마찬가지로 이름 공간도 중첩할 수 있다.
```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a

  namespace Bar
    def ffa : Nat := f (f a)

    #check fa
    #check ffa
  end Bar

  #check fa
  #check Bar.ffa
end Foo

#check Foo.fa
#check Foo.Bar.ffa

open Foo

#check fa
#check Bar.ffa
```
닫은 이름 공간을 나중에 다시 열 수 있으며, 다른 파일에서 열어도 된다.

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a
end Foo

#check Foo.a
#check Foo.f

namespace Foo
  def ffa : Nat := f (f a)
end Foo
```

섹션과 마찬가지로 중첩된 이름 공간은 안쪽부터 닫아야 한다. 이름 공간은 데이터를 정리하는 데 쓰고, 섹션은 정의에 넣을 변수를 선언하는 데 쓴다. 섹션은 {kw}`set_option`과 {kw}`open` 같은 명령의 적용 범위를 제한하는 데도 쓸 수 있다.

여러 면에서 {kw}`namespace`{lit}`  ...  `{kw}`end` 블록은 {kw}`section`{lit}`  ...  `{kw}`end` 블록과 같은 방식으로 동작한다. 이름 공간 안에서 {kw}`variable` 명령으로 선언한 변수의 범위는 그 이름 공간 안으로 제한된다. {kw}`open` 명령도 이름 공간 안에서 사용하면 이름 공간을 닫을 때 효력이 사라진다.

# 의존 타입 이론에서 타입은 무엇에 의존하는가?
%%%
tag := "what-makes-dependent-type-theory-dependent"
%%%

:::setup
```
variable (α : Type) (n : Nat)
```

간단히 말하면 타입이 매개변수에 의존할 수 있다는 뜻이다. 앞서 본 {lean}`List α`가 좋은 예다. 이 타입은 인수 {lean}`α`에 의존하므로 {lean}`List Nat`과 {lean}`List Bool`은 서로 다른 타입이다. 다른 예로 {lean}`Vector α n`은 {lean}`α`의 원소를 담는 길이 {lean}`n`의 *벡터*(vector) 타입이다. 이 타입은 벡터의 원소 타입({lean}`α : Type`)과 길이({lean}`n : Nat`)라는 두 매개변수에 의존한다.
:::

::::setup
```
def cons (α : Type) (a : α) (as : List α) : List α :=
  List.cons a as
variable (α : Type) (a : α) (as : List α)
```
:::leanFirst

리스트의 맨 앞에 새 원소를 넣는 함수 {leanRef}`cons`를 만들려고 하자. {leanRef}`cons`의 타입은 무엇이어야 할까? 이런 함수는 *다형적*(polymorphic)이다. {leanRef}`cons`는 {lean}`Nat`, {lean}`Bool`, 또는 임의의 타입 {leanRef}`α`에 대해 같은 방식으로 동작해야 한다. 따라서 {leanRef}`cons`의 첫 인수로 타입을 받는 것이 자연스럽다. 어떤 타입 {lean}`α`를 주든 {lean}`cons α`는 타입이 {lean}`α`인 원소의 리스트에 새 원소를 넣는 함수가 된다. 즉, 임의의 {lean}`α`에 대해 {lean}`cons α`는 원소 {lean}`a : α`와 리스트 {lean}`as : List α`를 받아 새 리스트를 반환하므로 {lean}`cons α a as : List α`가 된다.

{lean}`cons α`의 타입은 {lean}`α → List α → List α`여야 한다. 그러면 {leanRef}`cons` 자체의 타입은 무엇이어야 할까? 처음에는 {lean}`Type → α → List α → List α`를 생각할 수 있지만, 이 식의 {leanRef}`α`가 가리키는 대상이 없다. 이 이름은 타입이 {lean}`Type`인 인수를 가리켜야 한다. 다시 말해 {lean}`α : Type`을 함수의 첫 인수로 두면, 이어지는 두 인수의 타입은 각각 {lean}`α`와 {lean}`List α`가 된다. 이 두 타입은 첫 번째 인수인 {leanRef}`α`에 따라 달라진다.

```lean
def cons (α : Type) (a : α) (as : List α) : List α :=
  List.cons a as

#check cons Nat        -- message: cons Nat : Nat → List Nat → List Nat
#check cons Bool       -- message: cons Bool : Bool → List Bool → List Bool
#check cons            -- message: cons (α : Type) (a : α) (as : List α) : List α
```
:::
::::

:::setup
```
variable (α : Type) (β : α → Type) (a : α) (f : (a : α) → β a)
```

이것은 *의존 함수 타입*(dependent function type), 또는 *의존 화살표 타입*(dependent arrow type)의 한 예다. {lean}`α : Type`과 {lean}`β : α → Type`이 주어지면, {lean}`β`를 {lean}`α`를 기준으로 정해지는 타입들의 모임으로 생각할 수 있다. 즉, {lean}`a : α`마다 타입 {lean}`β a`가 하나씩 있다. 이때 {lean}`(a : α) → β a`는 각 {lean}`a : α`에 대해 {lean}`f a`가 {lean}`β a`의 원소가 되는 함수 {lean}`f`의 타입이다. 따라서 {lean}`f`가 반환하는 값의 타입은 입력에 의존한다.
:::

:::setup
```
variable (α : Type) (β : Type) (a : α) (f : (a : α) → β a)
```
임의의 식 {lean}`β : Type`에 대해 {lean}`(a : α) → β`라는 타입을 쓸 수 있다. 바로 앞 문단의 {leanRef}`β a`처럼 {lean}`β`의 값이 {leanRef}`a`에 의존하면, {leanRef}`(a : α) → β`는 의존 함수 타입이다. {lean}`β`가 {leanRef}`a`에 의존하지 않으면 {leanRef}`(a : α) → β`는 {lean}`α → β`와 같은 타입이다. 실제로 의존 타입 이론과 Lean에서 {lean}`α → β`는 {lean}`β`가 {leanRef (in := "a : α")}`a`에 의존하지 않을 때 {lean}`(a : α) → β`를 나타내는 표기다.
:::

다시 리스트 예제로 돌아가 {kw}`#check` 명령으로 다음 {lean}`List` 함수의 타입을 살펴보자. 기호 {lit}`@`와 소괄호와 중괄호의 차이는 곧 설명한다.

```lean
#check @List.cons    -- message: @List.cons : {α : Type u_1} → α → List α → List α
#check @List.nil     -- message: @List.nil : {α : Type u_1} → List α
#check @List.length  -- message: @List.length : {α : Type u_1} → List α → Nat
#check @List.append  -- message: @List.append : {α : Type u_1} → List α → List α → List α
```

:::setup
```
variable (α : Type) (β : α → Type) (a : α) (b : β a)
```
의존 함수 타입 {lean}`(a : α) → β a`는 {leanRef (in := "α → β")}`β`가 {lean}`a`에 의존할 수 있게 하여 함수 타입 {leanRef}`α → β`를 일반화한다. 마찬가지로 *의존 곱 타입*(dependent product type) {lean}`(a : α) × β a`는 데카르트 곱 {lit}`α × β`를 일반화한다. 의존 곱은 시그마 타입이라고도 하며, {lean}`Σ a : α, β a`로도 쓸 수 있다. {lean (type := "(a : α) × β a")}`⟨a, b⟩`나 {lean}`Sigma.mk a b`를 써서 *의존 쌍*(dependent pair)을 만들 수 있다. 문자 {lit}`⟨`와 {lit}`⟩`는 각각 {kbd}`\langle`과 {kbd}`\rangle`로 입력하거나, {kbd}`\<`와 {kbd}`\>`로 입력할 수 있다.
:::

```lean
universe u v

def f (α : Type u) (β : α → Type v) (a : α) (b : β a) : (a : α) × β a :=
  ⟨a, b⟩

def g (α : Type u) (β : α → Type v) (a : α) (b : β a) : Σ a : α, β a :=
  Sigma.mk a b

def h1 (x : Nat) : Nat :=
  (f Type (fun α => α) Nat x).2

#eval h1 5 -- message: 5

def h2 (x : Nat) : Nat :=
  (g Type (fun α => α) Nat x).2

#eval h2 5 -- message: 5
```
위의 {leanRef}`f`와 {leanRef}`g`는 같은 함수를 나타낸다.


# 암시적 인수
%%%
tag := "implicit-arguments"
%%%

리스트를 다음과 같이 구현했다고 하자.

```lean
universe u
def Lst (α : Type u) : Type u := List α
def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil (α : Type u) : Lst α := List.nil
def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs
-----
#check Lst          -- message: Lst.{u} (α : Type u) : Type u
#check Lst.cons     -- message: Lst.cons.{u} (α : Type u) (a : α) (as : Lst α) : Lst α
#check Lst.nil      -- message: Lst.nil.{u} (α : Type u) : Lst α
#check Lst.append   -- message: Lst.append.{u} (α : Type u) (as bs : Lst α) : Lst α
```

그러면 {lean}`Nat`의 원소를 담은 리스트를 다음과 같이 만들 수 있다.

```lean
universe u
def Lst (α : Type u) : Type u := List α
def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil (α : Type u) : Lst α := List.nil
def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs
-----
#check Lst.cons Nat 0 (Lst.nil Nat)

def as : Lst Nat := Lst.nil Nat
def bs : Lst Nat := Lst.cons Nat 5 (Lst.nil Nat)

#check Lst.append Nat as bs
```
:::setup
```
def Lst (α : Type u) : Type u := List α
variable (α : Type)
```
생성자가 원소 타입에 대해 다형적이므로 {lean}`Nat`을 인수로 여러 번 주어야 한다. 하지만 이 정보는 이미 다른 곳에 있다. {leanRef}`Lst.cons Nat 5 (Lst.nil Nat)`에서는 두 번째 인수인 {leanRef}`5`의 타입이 {lean}`Nat`이므로 인수 {leanRef}`α`를 추론할 수 있다. {leanRef}`Lst.nil Nat`에서도 타입 인수를 추론할 수 있다. 이 식 안의 다른 정보로 추론하는 것이 아니라, 이 식을 인수로 받는 {leanRef}`Lst.cons`가 그 자리에 타입이 {lean}`Lst α`인 원소를 기대한다는 점에서 추론한다.
:::

이는 의존 타입 이론의 핵심 특징이다. 항은 많은 정보를 담으며, 그중 일부는 문맥에서 추론할 수 있다. Lean에서는 밑줄 {lit}`_`을 써서 해당 정보를 자동으로 채우도록 지정한다. 이를 *암시적 인수*(implicit argument)라고 한다.

```lean
universe u
def Lst (α : Type u) : Type u := List α
def Lst.cons (α : Type u) (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil (α : Type u) : Lst α := List.nil
def Lst.append (α : Type u) (as bs : Lst α) : Lst α := List.append as bs
#check Lst
#check Lst.cons
#check Lst.nil
#check Lst.append
-----
#check Lst.cons _ 0 (Lst.nil _)

def as : Lst Nat := Lst.nil _
def bs : Lst Nat := Lst.cons _ 5 (Lst.nil _)

#check Lst.append _ as bs -- message: Lst.append Nat as bs : Lst Nat
```

밑줄을 일일이 입력하는 일도 번거롭다. 함수가 받는 인수를 대개 문맥에서 알아낼 수 있다면, Lean에서는 기본적으로 그 인수를 생략하도록 지정할 수 있다. 다음과 같이 해당 매개변수를 중괄호로 감싸면 된다.

```lean
universe u
def Lst (α : Type u) : Type u := List α

def Lst.cons {α : Type u} (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil {α : Type u} : Lst α := List.nil
def Lst.append {α : Type u} (as bs : Lst α) : Lst α := List.append as bs

#check Lst.cons 0 Lst.nil

def as : Lst Nat := Lst.nil
def bs : Lst Nat := Lst.cons 5 Lst.nil

#check Lst.append as bs
```

달라진 것은 변수 선언에서 {leanRef}`α : Type u`를 감싼 괄호뿐이다. 함수 정의에서도 이 방법을 쓸 수 있다.

```lean
universe u
def ident {α : Type u} (x : α) := x
```

{leanRef}`ident`의 시그니처 대신 타입을 확인하려면 이름을 소괄호로 감싼다.
```lean
universe u
def ident {α : Type u} (x : α) := x
---------
#check (ident)       -- message: ident : ?m.22 → ?m.22
#check ident 1       -- message: ident 1 : Nat
#check ident "hello" -- message: ident "hello" : String
#check @ident        -- message: @ident : {α : Type u_1} → α → α
```

이렇게 하면 {leanRef}`ident`의 첫 번째 인수가 암시적 인수가 된다. 타입을 지정하는 부분이 표기에서 보이지 않으므로, {leanRef}`ident`는 그저 임의의 타입의 인수를 받는 것처럼 보인다. 표준 라이브러리의 함수 {lean}`id`도 정확히 이 방식으로 정의되어 있다. 여기서는 이름이 충돌하지 않도록 보통과 다른 이름을 골랐다.

{kw}`variable` 명령으로 변수를 선언할 때도 해당 변수를 암시적으로 지정할 수 있다.

```lean
universe u

section
  variable {α : Type u}
  variable (x : α)
  def ident := x
end

#check ident
#check ident 4
#check ident "hello"
```

이렇게 정의한 {leanRef}`ident`는 앞의 정의와 같은 효과를 낸다.

Lean에는 암시적 인수를 구체적인 값으로 채우는 복잡한 기능이 있다. 뒤에서 이 기능을 이용해 함수 타입, 술어, 심지어 증명까지 추론하는 것을 살펴본다. 항의 ‘빈칸’이나 ‘자리표시자’를 채우는 과정은 흔히 정교화라고 한다. 암시적 인수가 있으면 주변 정보가 부족해서 식의 의미를 정확히 정할 수 없을 때도 있다. {lean}`id`나 {lean}`List.nil`과 같은 식은 문맥에 따라 뜻이 달라질 수 있으므로 다형적이라고 한다.

:::setup
```
variable (T : Type) (e : T)
```

식 {lean}`e`의 타입 {lean}`T`를 명시하려면 언제든 {lean}`(e : T)`라고 쓸 수 있다. 이렇게 하면 Lean의 *정교화기*(elaborator)가 암시적 인수를 알아낼 때 {lean}`T`를 {lean}`e`의 타입으로 사용한다. 아래에서 뒤의 두 예제는 이 방법으로 식 {lean}`id`와 {lean}`List.nil`의 타입을 지정한다.
:::

```lean
#check (List.nil)             -- message: [] : List ?m.2
#check (id)                   -- message: id : ?m.1 → ?m.1

#check (List.nil : List Nat)  -- message: [] : List Nat
#check (id : Nat → Nat)       -- message: id : Nat → Nat
```

Lean에서 *수 리터럴*(numeral)은 여러 타입으로 해석할 수 있다. 타입을 추론할 수 없으면 기본적으로 자연수로 해석한다. 따라서 아래에서 처음 두 {kw}`#check` 명령의 식은 같은 방식으로 정교화되지만, 세 번째 {kw}`#check` 명령에서는 {lean (type := "Int")}`2`를 정수로 해석한다.

```lean
#check 2            -- message: 2 : Nat
#check (2 : Nat)    -- message: 2 : Nat
#check (2 : Int)    -- message: 2 : Int
```

:::setup
```
variable (foo : {α : Type} → α → β)
```

함수의 인수를 암시적으로 선언한 뒤 명시적으로 줄 필요가 생길 때도 있다. 그런 함수가 {lean}`foo`라면, {lean}`@foo`는 모든 인수를 명시적으로 받는 형태로 그 함수를 사용한다는 뜻이다.
:::

```lean
#check @id        -- message: @id : {α : Sort u_1} → α → α
#check @id Nat    -- message: id : Nat → Nat
#check @id Bool   -- message: id : Bool → Bool

#check @id Nat 1     -- message: id 1 : Nat
#check @id Bool true -- message: id true : Bool
```

이제 첫 번째 {kw}`#check` 명령은 자리표시자를 삽입하지 않고 식별자 {leanRef}`id`의 타입을 보여 준다. 출력에서 첫 번째 인수가 암시적임도 확인할 수 있다.
