-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre
open Verso.Genre.Manual hiding tactic
open TPiL

#doc (Manual) "귀납적 타입" =>
%%%
tag := "inductive-types"
file := "Inductive-Types"
%%%

:::setup
```
variable {α : Sort u} {β : Sort v}
```


Lean의 형식적 토대에는 {lean}`Prop`, {lean}`Type 0`, {lean}`Type 1`, {lean}`Type 2`, … 같은 기본 타입이 있으며, {lean}`(x : α) → β`와 같은 의존 함수 타입을 만들 수 있다. 예제에서는 {lean}`Bool`, {lean}`Nat`, {lean}`Int` 같은 다른 타입과 {lean}`List`나 곱 {lit}`×`처럼 타입으로부터 새 타입을 만드는 *타입 생성자*(type constructor)도 사용했다. 실제로 Lean 라이브러리에서 유니버스 이외의 모든 구체적인 타입과 의존 화살표 이외의 모든 타입 생성자는 *귀납적 타입*(inductive type)이라고 부르는 일반적인 타입 구성 방식의 사례다. 타입 유니버스와 의존 화살표 타입, 귀납적 타입만을 바탕으로도 상당한 분량의 수학을 구축할 수 있다. 다른 구성은 모두 이 셋으로부터 얻어진다.
:::

직관적으로 귀납적 타입은 지정한 생성자 목록으로 구성한다. Lean에서 그러한 타입을 지정하는 구문은 다음과 같다.

:::setup
```
variable {α β ω : Type}

inductive Foo where
  | constructor₁ : α → Foo
  | constructor₂ : β → Foo
  | constructorₙ : ω → Foo

```

```
inductive Foo where
  | constructor₁ : ... → Foo
  | constructor₂ : ... → Foo
  ...
  | constructorₙ : ... → Foo
```

각 생성자는 새 {lean}`Foo` 대상을 만드는 한 가지 방법을 지정한다. 이미 만든 값을 사용해 새 대상을 만들 수도 있다. 타입 {lean}`Foo`는 오직 이렇게 만든 대상들로만 이루어진다.



아래에서 보겠지만 일정한 ‘양성’ 조건을 만족하면 생성자의 인수에 타입 {lean}`Foo`인 대상이 포함될 수 있다. 이 조건 덕분에 {lean}`Foo`의 원소는 밑에서부터 쌓아 올리는 방식으로 만들어진다. 대략 각 {lit}`...`에는 {lean}`Foo`와 앞서 정의한 타입으로 구성한 화살표 타입을 쓸 수 있다. 그 안에 {lean}`Foo`가 나타난다면 의존 화살표 타입의 ‘목표 타입’에만 나타나야 한다.
:::

귀납적 타입의 예를 여러 가지 살펴본다. 위의 방식을 조금 일반화하여 서로를 참조하도록 정의한 귀납적 타입과 이른바 *귀납적 타입족*(inductive family)도 다룬다.

논리 연산자와 마찬가지로 귀납적 타입마다 원소를 만드는 방법을 나타내는 도입 규칙과, 그 원소를 다른 구성에 ‘사용하는’ 방법을 나타내는 제거 규칙이 있다. 이런 유사성은 자연스럽다. 뒤에서 확인하듯 논리 연산자도 귀납적 타입으로 구성하기 때문이다. 귀납적 타입의 도입 규칙은 이미 살펴보았다. 타입을 정의할 때 지정하는 생성자들이 바로 도입 규칙이다. 제거 규칙은 해당 타입에 대한 재귀 원리를 제공하며, 그 특수한 경우로 귀납 원리도 제공한다.

다음 장에서는 귀납적 타입 위의 함수를 더 편리하게 정의하고 귀납적 증명을 수행하도록 돕는 Lean의 함수 정의 기능을 설명한다. 귀납적 타입은 워낙 기초적인 개념이므로, 먼저 내부 동작을 구체적인 예로 익히는 것이 중요하다. 기본적인 귀납적 타입에서 시작해 더 정교하고 복잡한 예로 나아간다.

# 열거 타입
%%%
tag := "enumerated-types"
%%%

가장 단순한 귀납적 타입은 유한한 원소를 하나씩 나열할 수 있는 *열거 타입*(enumerated type)이다.

```lean
inductive Weekday where
  | sunday : Weekday
  | monday : Weekday
  | tuesday : Weekday
  | wednesday : Weekday
  | thursday : Weekday
  | friday : Weekday
  | saturday : Weekday
```

{kw}`inductive` 명령은 새 타입 {leanRef}`Weekday`를 만든다. 생성자는 모두 이름 공간 {lit}`Weekday`에 속한다.

```lean
inductive Weekday where
 | sunday : Weekday
 | monday : Weekday
 | tuesday : Weekday
 | wednesday : Weekday
 | thursday : Weekday
 | friday : Weekday
 | saturday : Weekday
------
#check Weekday.sunday

#check Weekday.monday

open Weekday

#check sunday

#check monday
```

귀납적 타입 {leanRef}`Weekday`를 선언할 때 {leanRef}`: Weekday`를 생략할 수 있다.

```lean
inductive Weekday where
  | sunday
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
```

:::setup
```
inductive Weekday where
  | sunday
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
```

{leanRef}`sunday`, {leanRef}`monday`, …, {leanRef}`saturday`는 {leanRef}`Weekday`의 서로 다른 원소다. 서로 다르다는 점 외에 원소를 구별하는 다른 성질은 없다. Lean은 타입 {leanRef}`Weekday`와 생성자들을 정의하면서 *제거 원리*(elimination principle) {name}`Weekday.rec`도 함께 정의한다. 이를 *재귀자*(recursor)라고도 한다. 이 기능으로 각 생성자에 해당하는 값을 지정해 {leanRef}`Weekday` 위의 함수를 정의할 수 있으며, 바로 이 기능이 해당 타입을 ‘귀납적’으로 만든다. 직관적으로 귀납적 타입의 모든 원소는 생성자로 만들 수 있다. 생성자로 만든 것 외에는 원소가 없다.

```signature
Weekday.rec.{u} {motive : Weekday → Sort u}
  (sunday : motive Weekday.sunday)
  (monday : motive Weekday.monday)
  (tuesday : motive Weekday.tuesday)
  (wednesday : motive Weekday.wednesday)
  (thursday : motive Weekday.thursday)
  (friday : motive Weekday.friday)
  (saturday : motive Weekday.saturday)
  (t : Weekday) :
  motive t
```

:::

:::leanFirst
{kw}`match` 식을 써서 {leanRef}`Weekday`에서 자연수로 가는 함수를 정의하자.

```lean
inductive Weekday where
 | sunday : Weekday
 | monday : Weekday
 | tuesday : Weekday
 | wednesday : Weekday
 | thursday : Weekday
 | friday : Weekday
 | saturday : Weekday
------
open Weekday

def numberOfDay (d : Weekday) : Nat :=
  match d with
  | sunday    => 1
  | monday    => 2
  | tuesday   => 3
  | wednesday => 4
  | thursday  => 5
  | friday    => 6
  | saturday  => 7

#eval numberOfDay Weekday.sunday  -- message: 1

#eval numberOfDay Weekday.monday  -- message: 2

#eval numberOfDay Weekday.tuesday -- message: 3
```

Lean의 논리 안에서 {kw}`match` 식을 처리할 때는 귀납적 타입을 선언하면서 만들어진 재귀자 {leanRef}`Weekday.rec`를 사용해 컴파일한다. 따라서 그 결과로 나온 항이 타입 이론 안에서 올바르게 정의되었음을 보장할 수 있다. 실행 코드를 컴파일할 때 {kw}`match`는 다른 함수형 프로그래밍 언어에서처럼 컴파일한다.
:::

```lean
inductive Weekday where
 | sunday : Weekday
 | monday : Weekday
 | tuesday : Weekday
 | wednesday : Weekday
 | thursday : Weekday
 | friday : Weekday
 | saturday : Weekday
------
open Weekday

def numberOfDay (d : Weekday) : Nat :=
  match d with
  | sunday    => 1
  | monday    => 2
  | tuesday   => 3
  | wednesday => 4
  | thursday  => 5
  | friday    => 6
  | saturday  => 7

set_option pp.all true
#print numberOfDay

#print numberOfDay.match_1

#print Weekday.casesOn

#check @Weekday.rec
```

:::leanFirst
귀납적 데이터 타입을 선언할 때 {leanRef}`deriving Repr`라고 적으면 Lean은 {leanRef}`Weekday` 대상을 텍스트로 변환하는 함수를 생성한다. {kw}`#eval` 명령은 이 함수를 사용해 {leanRef}`Weekday` 대상을 표시한다. {lean}`Repr`가 없으면 {kw}`#eval`이 그 자리에서 생성하려고 시도한다.

```lean
inductive Weekday where
  | sunday
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
deriving Repr

open Weekday

#eval tuesday   -- message: Weekday.tuesday
```
:::

구조체와 관련된 정의와 정리를 구조체와 이름이 같은 이름 공간에 모아 두면 유용할 때가 많다. 예를 들어 함수 {leanRef}`numberOfDay`를 이름 공간 {lit}`Weekday`에 둘 수 있다. 그 이름 공간을 열면 짧은 이름으로 함수를 참조할 수 있다.

:::leanFirst
{leanRef}`Weekday`에서 {leanRef}`Weekday`로 가는 함수도 정의할 수 있다.

```lean
inductive Weekday where
 | sunday : Weekday
 | monday : Weekday
 | tuesday : Weekday
 | wednesday : Weekday
 | thursday : Weekday
 | friday : Weekday
 | saturday : Weekday
 deriving Repr
------
namespace Weekday
def next (d : Weekday) : Weekday :=
  match d with
  | sunday    => monday
  | monday    => tuesday
  | tuesday   => wednesday
  | wednesday => thursday
  | thursday  => friday
  | friday    => saturday
  | saturday  => sunday

def previous (d : Weekday) : Weekday :=
  match d with
  | sunday    => saturday
  | monday    => sunday
  | tuesday   => monday
  | wednesday => tuesday
  | thursday  => wednesday
  | friday    => thursday
  | saturday  => friday

#eval next (next tuesday)      -- message: Weekday.thursday

#eval next (previous tuesday)  -- message: Weekday.tuesday

example : next (previous tuesday) = tuesday :=
  rfl

end Weekday
```
:::

:::leanFirst
임의의 요일 {leanRef}`d`에 대해 {leanRef}`next (previous d) = d`라는 일반적인 정리를 어떻게 증명할 수 있을까? {kw}`match`를 사용해 생성자마다 해당 주장의 증명을 제시할 수 있다.

```lean
inductive Weekday where
 | sunday : Weekday
 | monday : Weekday
 | tuesday : Weekday
 | wednesday : Weekday
 | thursday : Weekday
 | friday : Weekday
 | saturday : Weekday
 deriving Repr
namespace Weekday
def next (d : Weekday) : Weekday :=
 match d with
 | sunday    => monday
 | monday    => tuesday
 | tuesday   => wednesday
 | wednesday => thursday
 | thursday  => friday
 | friday    => saturday
 | saturday  => sunday
def previous (d : Weekday) : Weekday :=
 match d with
 | sunday    => saturday
 | monday    => sunday
 | tuesday   => monday
 | wednesday => tuesday
 | thursday  => wednesday
 | friday    => thursday
 | saturday  => friday
------
theorem next_previous (d : Weekday) : next (previous d) = d :=
  match d with
  | sunday    => rfl
  | monday    => rfl
  | tuesday   => rfl
  | wednesday => rfl
  | thursday  => rfl
  | friday    => rfl
  | saturday  => rfl
```
:::

택틱 증명을 사용하면 더 간결하게 쓸 수 있다.

```lean
inductive Weekday where
 | sunday : Weekday
 | monday : Weekday
 | tuesday : Weekday
 | wednesday : Weekday
 | thursday : Weekday
 | friday : Weekday
 | saturday : Weekday
 deriving Repr
namespace Weekday
def next (d : Weekday) : Weekday :=
 match d with
 | sunday    => monday
 | monday    => tuesday
 | tuesday   => wednesday
 | wednesday => thursday
 | thursday  => friday
 | friday    => saturday
 | saturday  => sunday
def previous (d : Weekday) : Weekday :=
 match d with
 | sunday    => saturday
 | monday    => sunday
 | tuesday   => monday
 | wednesday => tuesday
 | thursday  => wednesday
 | friday    => thursday
 | saturday  => friday
------
theorem next_previous (d : Weekday) : next (previous d) = d := by
  cases d <;> rfl
```

아래 {ref "tactics-for-inductive-types"}[귀납적 타입을 위한 택틱]에서는 귀납적 타입을 다루는 데 특화된 택틱을 더 소개한다.

{tech (key := "propositions-as-types")}[타입으로서의 명제]의 대응에 따르면 {kw}`match`로 함수를 정의할 뿐 아니라 정리도 증명할 수 있다. 다시 말해 {tech (key := "propositions-as-types")}[타입으로서의 명제] 관점에서 경우를 나누는 증명은 경우를 나누는 정의의 한 종류다. 여기서 ‘정의하는’ 것은 데이터가 아니라 증명이다.

Lean 라이브러리의 {lean}`Bool`은 열거 타입의 한 예다.

```lean
namespace Hidden
------
inductive Bool where
  | false : Bool
  | true  : Bool
------
end Hidden
```

(이 예제를 실행하려고 이름 공간 {lit}`Hidden`에 넣었다. 그래야 {leanRef}`Bool`과 같은 이름이 표준 라이브러리의 {lean}`Bool`과 충돌하지 않는다. 이 타입들은 시스템을 시작할 때 자동으로 불러오는 Lean의 ‘프렐류드’에 포함되므로 이름 공간을 따로 두어야 한다.)


연습 삼아 이 타입들의 도입 규칙과 제거 규칙이 어떤 일을 하는지 생각해 보라. 더 나아가 타입 {leanRef}`Bool`의 불리언 연산 {lean}`and`, {lean}`or`, {lean}`not`을 정의하고 자주 쓰는 항등식을 검증해 보라. {leanRef}`and`와 같은 이항 연산은 {kw}`match`를 써서 정의할 수 있다.

```lean
namespace Hidden
------
def and (a b : Bool) : Bool :=
  match a with
  | true  => b
  | false => false
-------
end Hidden
```

마찬가지로 대부분의 항등식은 적절한 {kw}`match`를 도입한 뒤 {lean}`rfl`로 증명할 수 있다.

# 인수가 있는 생성자
%%%
tag := "constructors-with-arguments"
%%%

:::setup
```
variable (α : Type u) (β : Type v) (a : α) (b : β)
```


열거 타입은 생성자가 인수를 전혀 받지 않는, 귀납적 타입의 특수한 경우다. 일반적으로 대상을 구성할 때 데이터를 인수로 받을 수 있으며, 그 데이터는 만들어진 값에 담긴다. 라이브러리의 곱 타입과 합 타입 정의를 살펴보자.

```lean
namespace Hidden
------
inductive Prod (α : Type u) (β : Type v)
  | mk : α → β → Prod α β

inductive Sum (α : Type u) (β : Type v) where
  | inl : α → Sum α β
  | inr : β → Sum α β
-------
end Hidden
```

이 예들의 동작을 살펴보자. 곱 타입에는 두 인수를 받는 생성자 {lean}`Prod.mk`가 하나 있다. {leanRef}`Prod α β` 위에 함수를 정의하려면 입력이 {lean}`Prod.mk a b` 형태라고 가정하고, {leanRef}`a`와 {leanRef}`b`를 사용해 출력값을 지정한다. 이 방식으로 {leanRef}`Prod`의 두 사영을 정의할 수 있다. 표준 라이브러리에서는 {leanRef}`Prod α β`를 {lean}`α × β`로, {lean}`Prod.mk a b`를 {lean}`(a, b)`로 표기한다.

```lean
namespace Hidden
inductive Prod (α : Type u) (β : Type v)
  | mk : α → β → Prod α β
------
def fst {α : Type u} {β : Type v} (p : Prod α β) : α :=
  match p with
  | Prod.mk a b => a

def snd {α : Type u} {β : Type v} (p : Prod α β) : β :=
  match p with
  | Prod.mk a b => b
--------
end Hidden
```

함수 {leanRef}`fst`는 쌍 {leanRef}`p`를 받는다. {kw}`match`는 {leanRef}`p`를 쌍 {leanRef}`Prod.mk a b`로 해석한다. {ref "dependent-type-theory"}[의존 타입 이론]에서 본 것처럼, 정의를 최대한 일반적으로 만들기 위해 타입 {leanRef}`α`와 {leanRef}`β`가 임의의 유니버스에 속할 수 있도록 했다.

:::
:::setup
```
universe u_2 u_3 u_1
variable (b : Bool) {α : Type u} {t1 t2 : α}
```

다음 예에서는 {kw}`match` 대신 재귀자 {lean (type := "{α : Type u_2} → {β : Type u_3} → {motive : α × β → Sort u_1} → (t : α × β) → ((fst : α) → (snd : β) → motive (fst, snd)) → motive t")}`Prod.casesOn`을 사용한다.

```lean
def prod_example (p : Bool × Nat) : Nat :=
  Prod.casesOn (motive := fun _ => Nat) p
    (fun b n => cond b (2 * n) (2 * n + 1))

#eval prod_example (true, 3)

#eval prod_example (false, 3)
```

인수 {leanRef}`motive`는 만들 대상의 타입을 지정한다. 그 타입이 쌍의 값에 의존할 수 있으므로 이 인수는 함수다. {leanRef}`cond`는 불리언 조건 함수다. {lean}`cond b t1 t2`는 {lean}`b`가 참이면 {lean}`t1`을, 거짓이면 {lean}`t2`를 반환한다. 함수 {leanRef}`prod_example`은 불리언 {leanRef}`b`와 수 {leanRef}`n`으로 이루어진 쌍을 받아, {leanRef}`b`가 참인지 거짓인지에 따라 {leanRef}`2 * n` 또는 {leanRef}`2 * n + 1`을 반환한다.
:::

:::setup
```
open Sum
variable {α : Type u} {β : Type v} (a : α) (b : β)
```

합 타입에는 생성자가 _두_ 개 있다. {lean}`inl`은 ‘왼쪽에 넣기’, {lean}`inr`은 ‘오른쪽에 넣기’를 뜻하며, 각각 명시적 인수를 _하나_ 받는다. {lean}`Sum α β` 위에 함수를 정의하려면 두 경우를 다루어야 한다. 입력이 {lean}`inl a` 형태이면 {leanRef}`a`로 출력값을 정하고, 입력이 {lean}`inr b` 형태이면 {leanRef}`b`로 출력값을 정한다.

```lean
def sum_example (s : Sum Nat Nat) : Nat :=
  Sum.casesOn (motive := fun _ => Nat) s
    (fun n => 2 * n)
    (fun n => 2 * n + 1)

#eval sum_example (Sum.inl 3)

#eval sum_example (Sum.inr 3)
```

:::

:::setup
```
open Sum
variable (n : Nat)
```

앞 예와 비슷하지만 이번에 {leanRef}`sum_example`의 입력은 {lean}`inl n`과 {lean}`inr n` 형태 가운데 하나다. 첫 번째 경우에는 {lean}`2 * n`을, 두 번째 경우에는 {lean}`2 * n + 1`을 반환한다.

:::

:::setup
```
variable {α β : Type} {a : α} {b : β}
open Sum
```


곱 타입은 매개변수 {lean}`α β : Type`에 의존한다. 이는 {lean}`Prod`의 인수이면서 생성자의 인수이기도 하다. Lean은 생성자의 뒤쪽 인수나 반환 타입으로부터 이 인수를 알아낼 수 있는지 판단하고, 그럴 수 있으면 암시적 인수로 만든다.

{ref "defining-the-natural-numbers"}[자연수 정의하기]에서는 귀납적 타입의 생성자가 자기 타입의 값을 인수로 받을 때 어떻게 되는지 살펴본다. 이 절의 예에서는 생성자마다 앞서 지정한 타입에만 의존한다.

생성자가 여러 개인 타입은 논리합과 비슷하다. {lean}`Sum α β`의 원소는 {lean}`inl a` 형태_이거나_ {lean}`inl b` 형태다. 여러 인수를 받는 생성자는 논리곱에 해당하는 정보를 넣는다. {lean}`Prod α β`의 원소 {lean}`Prod.mk a b`에서 {leanRef}`a`_와_ {leanRef}`b`를 모두 꺼낼 수 있다. 귀납적 타입에는 생성자마다 임의 개수의 인수를 둘 수 있고 생성자 수도 임의로 정할 수 있으므로 두 특징이 함께 나타날 수 있다.

:::

함수 정의에서와 같이 Lean의 귀납적 정의 구문에서도 생성자에 이름 붙인 인수를 콜론 앞에 적을 수 있다.

```lean
namespace Hidden
------
inductive Prod (α : Type u) (β : Type v) where
  | mk (fst : α) (snd : β) : Prod α β

inductive Sum (α : Type u) (β : Type v) where
  | inl (a : α) : Sum α β
  | inr (b : β) : Sum α β
-------
end Hidden
```

이 정의들의 결과는 이 절 앞에서 본 정의의 결과와 본질적으로 같다.

{leanRef}`Prod`처럼 생성자가 하나뿐인 타입은 순전히 논리곱과 비슷하다. 생성자가 인수 목록을 데이터 하나로 묶는다. 본질적으로 뒤쪽 인수의 타입이 앞 인수의 타입에 의존할 수 있는 튜플이다. 이런 타입을 ‘레코드’ 또는 ‘구조체’로 볼 수도 있다. Lean에서는 {kw}`structure` 키워드로 이런 귀납적 타입과 그 사영을 한꺼번에 정의할 수 있다.

```lean
namespace Hidden
------
structure Prod (α : Type u) (β : Type v) where
  mk ::
  fst : α
  snd : β
-------
end Hidden
```

이 예제는 귀납적 타입 {leanRef}`Prod`, 그 생성자 {leanRef}`mk`, 일반적인 *제거자*(eliminator)인 {lit}`rec`과 {lit}`recOn`, 위에서 정의한 사영 {leanRef}`fst`와 {leanRef}`snd`를 한꺼번에 도입한다.

생성자에 이름을 주지 않으면 Lean은 기본값으로 {lit}`mk`를 쓴다. 예를 들어 다음은 색을 RGB의 세 값으로 저장하는 레코드를 정의한다.

```lean
structure Color where
  red : Nat
  green : Nat
  blue : Nat
deriving Repr

def yellow := Color.mk 255 255 0

#eval Color.red yellow
```

{leanRef}`yellow`의 정의는 표시된 값 세 개로 레코드를 만들고, 사영 {leanRef}`Color.red`는 빨간색 성분을 반환한다.

{kw}`structure` 명령은 대수 구조를 정의할 때 특히 유용하며, Lean은 이를 다루는 데 필요한 기능을 폭넓게 제공한다. 예를 들어 다음은 반군의 정의다.

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
```

{ref "structures-and-records"}[구조체와 레코드] 장에서는 예를 더 살펴본다.

:::leanFirst
의존 곱 타입 {leanRef}`Sigma`는 이미 살펴보았다.

```lean
namespace Hidden
------
inductive Sigma {α : Type u} (β : α → Type v) where
  | mk : (a : α) → β a → Sigma β
-------
end Hidden
```
:::

라이브러리에 있는 귀납적 타입의 예를 두 가지 더 보자.

```lean
namespace Hidden
------
inductive Option (α : Type u) where
  | none : Option α
  | some : α → Option α

inductive Inhabited (α : Type u) where
  | mk : α → Inhabited α
-------
end Hidden
```

:::setup
```
variable {α : Type u} {β : Type v} {γ : Type u'} (b : β) (f : α → Option β) (a : α)
```

의존 타입 이론의 의미론에는 *부분 함수*(partial function) 개념이 기본으로 들어 있지 않다. 함수 타입 {lean}`α → β`나 의존 함수 타입 {lean}`(a : α) → β`의 원소는 모든 입력에서 값을 갖는다고 가정한다. {lean}`Option` 타입으로 부분 함수를 표현할 수 있다. {lean}`Option β`의 원소는 {lean}`none`이거나 어떤 값 {lean}`b : β`에 대한 {lean}`some b` 형태다. 따라서 타입 {lean}`α → Option β`의 원소 {lean}`f`를 {lean}`α`에서 {lean}`β`로 가는 부분 함수로 생각할 수 있다. 각 {lean}`a : α`에 대해 {lean}`f a`가 {lean (type := "Option β")}`none`을 반환하면 {lean}`f a`의 결과가 ‘정의되지 않음’을 뜻하고, 값이 있으면 {lean}`some b`를 반환한다.

{lean}`Inhabited α`의 원소는 {lean}`α`의 원소가 존재함을 보여 주는 구체적인 값, 즉 *증인*(witness)이다. 뒤에서 보겠지만 {lean}`Inhabited`는 Lean의 타입 클래스의 한 예다. 적절한 기본 타입에 원소가 있다고 Lean에 알려 주면, Lean은 이를 바탕으로 다른 구성된 타입에도 원소가 있음을 자동으로 추론할 수 있다.

연습 삼아 {lean}`α`에서 {lean}`β`로 가는 부분 함수와 {lean}`β`에서 {lean}`γ`로 가는 부분 함수의 합성을 정의하고, 예상대로 동작함을 보여라. 또 {lean}`Bool`과 {lean}`Nat`에 원소가 있고, 원소가 있는 두 타입의 곱에도 원소가 있으며, 원소가 있는 타입을 공역으로 갖는 함수 타입에도 원소가 있음을 보여라.

:::

# 귀납적으로 정의한 명제
%%%
tag := "inductively-defined-propositions"
%%%

귀납적으로 정의한 타입은 가장 낮은 {lean}`Prop`를 포함해 어느 타입 유니버스에나 속할 수 있다. 실제로 논리 연산자를 바로 이 방식으로 정의한다.

```lean
namespace Hidden
------
inductive False : Prop

inductive True : Prop where
  | intro : True

inductive And (a b : Prop) : Prop where
  | intro : a → b → And a b

inductive Or (a b : Prop) : Prop where
  | inl : a → Or a b
  | inr : b → Or a b
-------
end Hidden
```

:::setup
```
variable (p : Prop) (hp : p) (α : Type u) (β : Type v)
```

이 정의에서 이미 본 도입 규칙과 제거 규칙이 어떻게 나오는지 생각해 보라. 귀납적 타입의 제거자가 어떤 타입으로 제거할 수 있는지, 즉 어떤 타입을 재귀자의 목표로 삼을 수 있는지는 규칙으로 정해져 있다. 대략 말하면 {lean}`Prop`에 속하는 귀납적 타입은 {lean}`Prop`에 속하는 다른 타입으로만 제거할 수 있다. 이는 {lean}`p : Prop`의 원소 {lean}`hp : p`에 데이터가 들어 있지 않다는 점과 일치한다. 다만 이 규칙에는 작은 예외가 있으며, 아래 {ref "inductive-families"}[귀납적 타입족]에서 살펴본다.


존재 양화사도 귀납적으로 정의한다.

```lean
namespace Hidden
------
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p
-------
end Hidden
```

표기 {lean}`∃ x : α, p`는 {lean}`Exists (fun x : α => p)`의 구문 설탕임을 기억하자.


{lean}`False`, {lean}`True`, {lean}`And`, {lean}`Or`의 정의는 각각 {lean}`Empty`, {lean}`Unit`, {lean}`Prod`, {lean}`Sum`의 정의와 같은 구조다. 차이는 앞의 그룹이 {lean}`Prop`의 원소를, 뒤의 그룹이 어떤 {leanRef}`u`에 대한 {lean}`Type u`의 원소를 만든다는 점이다. 마찬가지로 {leanRef}`∃ x : α, p`는 {lean}`Σ x : α, β`에 대응하지만 결과가 {lean}`Prop`에 속한다.

:::

::::setup
```
variable (α : Type u) (β : Type v) (p : Prop)
```

여기서 또 다른 귀납적 타입 {lean}`{x : α // p}`를 소개하자. 이 타입은 {lean}`∃ x : α, p`와 {lean}`Σ x : α, β`의 성격을 함께 갖는다.

```lean
namespace Hidden
------
inductive Subtype {α : Type u} (p : α → Prop) where
  | mk : (x : α) → p x → Subtype p
-------
end Hidden
```
::::
::::setup
```
variable {α : Type u} {p : α → Prop}
```

:::leanFirst
Lean에서 *서브타입*(subtype) {leanRef}`Subtype`은 구조체 명령으로 정의한다.

```lean
namespace Hidden
------
structure Subtype {α : Sort u} (p : α → Prop) where
  val : α
  property : p val
-------
end Hidden
```


표기 {lean}`{x : α // p x}`는 {lean}`Subtype (fun x : α => p x)`의 구문 설탕이다. 집합론의 부분집합 표기를 본뜬 것으로, {leanRef}`{x : α // p x}`는 성질 {leanRef}`p`를 갖는 {leanRef}`α`의 원소를 모은 타입을 나타낸다.
:::

::::

# 자연수 정의하기
%%%
tag := "defining-the-natural-numbers"
%%%

지금까지 본 귀납적 타입은 ‘평평하다’. 생성자가 데이터를 묶어 타입에 넣으면 해당 재귀자는 데이터를 풀어 사용한다. 반면 생성자가 지금 정의하는 타입의 원소에 작용하면 더 흥미로운 일이 생긴다. 대표적인 예가 자연수 타입 {lean}`Nat`이다.

```lean
namespace Hidden
------
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
-------
end Hidden
```

:::setup
```
open Nat
variable {motive : Nat → Sort u} {f : (n : Nat) → motive n} {n : Nat}
```

생성자는 두 개다. 먼저 {lean}`zero : Nat`은 인수를 받지 않으므로 처음부터 쓸 수 있다. 한편 생성자 {lean}`succ`는 이미 만든 {lean}`Nat` 값에만 적용할 수 있다. 이를 {lean}`zero`에 적용하면 {lean}`succ zero : Nat`을 얻고, 한 번 더 적용하면 {lean}`succ (succ zero) : Nat`을 얻는다. 같은 방식으로 계속 진행할 수 있다. 직관적으로 {lean}`Nat`은 이 두 생성자를 가진 ‘가장 작은’ 타입이다. 즉, {lean}`zero`에서 시작해 {lean}`succ`를 반복해 적용하면 그 원소가 모두 자유롭게 생성된다.


앞선 예와 마찬가지로 {lean}`Nat`의 재귀자는 {lean}`Nat` 위의 의존 함수 {lean}`f`를 정의하기 위한 것이다. 즉, 어떤 {lean}`motive : Nat → Sort u`에 대해 {lean}`(n : Nat) → motive n`에 속하는 원소 {lean}`f`를 만든다. 입력이 {lean}`zero`인 경우와, 어떤 {lean}`n : Nat`에 대해 입력이 {lean}`succ n`인 경우를 다루어야 한다. 첫 경우에는 이전과 같이 적절한 타입의 출력값을 지정하면 된다. 두 번째 경우에는 재귀자가 {lean}`n`에서의 {lean}`f` 값을 이미 계산했다고 가정할 수 있다. 따라서 재귀자의 다음 인수는 {lean}`n`과 {lean}`f n`을 사용해 {lean}`f (succ n)`의 값을 지정한다. 재귀자의 타입을 확인하면 다음과 같다.
:::

```signature
Nat.rec.{u} :
  {motive : Nat → Sort u} →
  (zero : motive Nat.zero) →
  (succ : (n : Nat) → motive n → motive (Nat.succ n)) →
  (t : Nat) → motive t
```

암시적 인수 {leanRef}`motive`는 정의하는 함수의 공역을 정한다. 우리가 어떤 종류의 대상을 만들 것인지 나타내므로 타입 이론에서는 보통 {leanRef}`motive`를 제거 또는 재귀의 *동기*(motive)라고 한다. 이어지는 두 인수는 위에서 설명한 것처럼 영과 후속자에 대해 값을 구하는 방법을 지정한다. 이들을 *소전제*(minor premises)라고도 한다. 마지막 {leanRef}`t : Nat`은 함수의 입력이며, *대전제*(major premise)라고도 한다.

{name}`Nat.recOn`은 {name}`Nat.rec`와 비슷하지만 대전제가 소전제보다 앞에 온다.

```signature
Nat.recOn.{u} :
  {motive : Nat → Sort u} →
  (t : Nat) →
  (zero : motive Nat.zero) →
  (succ : ((n : Nat) → motive n → motive (Nat.succ n))) →
  motive t
```

:::setup
```
def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)
variable {n m : Nat}
open Nat
```

예를 들어 자연수 덧셈 함수 {lean}`add m n`을 생각해 보자. {lean}`m`을 고정하면 {lean}`n`에 대한 재귀로 덧셈을 정의할 수 있다. *기저 사례*(base case)에서는 {lean}`add m zero`를 {lean}`m`으로 정한다. 후속자 단계에서는 {lean}`add m n`의 값이 이미 정해졌다고 가정하고 {lean}`add m (succ n)`을 {lean}`succ (add m n)`으로 정의한다.
:::

```lean
namespace Hidden
------
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
deriving Repr

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

open Nat

#eval add (succ (succ zero)) (succ zero)
-------
end Hidden
```


이러한 정의는 이름 공간 {lean}`Nat`에 두면 유용하다. 이어서 그 이름 공간 안에서 익숙한 표기법을 정의할 수 있다. 이제 덧셈을 정의하는 두 등식은 정의적으로 성립한다.

```lean
namespace Hidden
inductive Nat where
 | zero : Nat
 | succ : Nat → Nat
deriving Repr
------
namespace Nat

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

instance : Add Nat where
  add := add

theorem add_zero (m : Nat) : m + zero = m := rfl
theorem add_succ (m n : Nat) : m + succ n = succ (m + n) := rfl

end Nat
-------
end Hidden
```

{kw}`instance` 명령의 동작은 {ref "type-classes"}[타입 클래스] 장에서 설명한다. 다음 예제에서는 Lean이 제공하는 자연수를 쓴다.

::::leanFirst

:::setup
```
variable {n : Nat} {motive : Nat → Sort u} {ih : motive n}
```

하지만 {lean}`0 + n = n`과 같은 사실을 보이려면 귀납적 증명이 필요하다. 앞서 보았듯 귀납 원리는 공역 {lean}`motive n`이 {lean}`Prop`에 속할 때의 재귀 원리다. 익숙한 귀납적 증명의 절차를 나타낸다. {lean}`∀ n, motive n`을 증명하려면 우선 {lean}`motive 0`을 증명한다. 그런 다음 임의의 {lean}`n`에 대해 {lean}`ih : motive n`을 가정하고 {lean}`motive (n + 1)`을 증명한다.
:::

```lean
namespace Hidden
------
open Nat

theorem zero_add (n : Nat) : 0 + n = n :=
  Nat.recOn (motive := fun x => 0 + x = x)
   n
   (show 0 + 0 = 0 from rfl)
   (fun (n : Nat) (ih : 0 + n = n) =>
    show 0 + (n + 1) = n + 1 from
    calc 0 + (n + 1)
      _ = (0 + n) + 1 := rfl
      _ = n + 1       := by rw [ih])
-------
end Hidden
```

::::

다시 한번, {name}`Nat.recOn`을 증명에서 쓰면 실제로는 귀납 원리를 적용하는 것임에 주목하자. {tactic}`rw`와 {tactic}`simp`는 이런 증명에서 특히 효과적이다. 이 예에서는 어느 쪽을 쓰든 증명을 다음과 같이 줄일 수 있다.


```lean
namespace Hidden
------
open Nat

theorem zero_add (n : Nat) : 0 + n = n :=
  Nat.recOn (motive := fun x => 0 + x = x) n
    rfl
    (fun n ih => by simp [ih])
-------
end Hidden
```

:::setup
```
variable (m n k : Nat)
```

다른 예로 덧셈의 결합성 {lean}`∀ m n k, m + n + k = m + (n + k)`을 증명해 보자. (우리가 정의한 표기 {leanRef}`+`는 왼쪽부터 묶이므로 {leanRef}`m + n + k`는 실제로 {lean}`(m + n) + k`다.) 가장 어려운 부분은 어느 변수에 대해 귀납법을 적용할지 판단하는 일이다. 덧셈은 두 번째 인수에 대한 재귀로 정의했으므로 {leanRef (in := "n k,")}`k`가 적절한 후보다. 일단 이 선택을 하면 나머지 증명은 쉽게 작성할 수 있다.
:::

```lean
namespace Hidden
------
open Nat
theorem add_assoc (m n k : Nat) : m + n + k = m + (n + k) :=
  Nat.recOn (motive := fun k => m + n + k = m + (n + k)) k
    (show m + n + 0 = m + (n + 0) from rfl)
    (fun k (ih : m + n + k = m + (n + k)) =>
      show m + n + (k + 1) = m + (n + (k + 1)) from
      calc m + n + (k + 1)
        _ = (m + n + k) + 1   := rfl
        _ = (m + (n + k)) + 1 := by rw [ih]
        _ = m + ((n + k) + 1) := rfl
        _ = m + (n + (k + 1)) := rfl)
-------
end Hidden
```

이번에도 증명을 다음과 같이 줄일 수 있다.

```lean
open Nat
theorem add_assoc (m n k : Nat) : m + n + k = m + (n + k) :=
  Nat.recOn (motive := fun k => m + n + k = m + (n + k)) k
    rfl
    (fun k ih => by simp [add_succ (m + n) k, ih]; rfl)
```

덧셈의 교환법칙을 증명해 보자. 두 번째 인수에 대해 귀납법을 적용하면 다음과 같이 시작할 수 있다.

```lean
open Nat
theorem add_comm (m n : Nat) : m + n = n + m :=
  Nat.recOn (motive := fun x => m + x = x + m) n
   (show m + 0 = 0 + m by rw [Nat.zero_add, Nat.add_zero])
   (fun (n : Nat) (ih : m + n = n + m) =>
    show m + succ n = succ n + m from
    calc m + succ n
      _ = succ (m + n) := rfl
      _ = succ (n + m) := by rw [ih]
      _ = succ n + m   := sorry)
```

여기서는 보조 사실이 하나 더 필요하다. 바로 {leanRef}`succ (n + m)`{lit}`  =  `{leanRef}`succ n + m`이다. 이를 {leanRef}`m`에 대한 귀납법으로 증명할 수 있다.

```lean
open Nat

theorem succ_add (n m : Nat) : succ n + m = succ (n + m) :=
  Nat.recOn (motive := fun x => succ n + x = succ (n + x)) m
    (show succ n + 0 = succ (n + 0) from rfl)
    (fun (m : Nat) (ih : succ n + m = succ (n + m)) =>
     show succ n + succ m = succ (n + succ m) from
     calc succ n + succ m
       _ = succ (succ n + m)   := rfl
       _ = succ (succ (n + m)) := by rw [ih]
       _ = succ (n + succ m)   := rfl)
```

이제 앞 증명에서 {leanRef}`sorry`를 {leanRef}`succ_add`로 바꿀 수 있다. 이번에도 증명을 더 짧게 쓸 수 있다.

```lean
namespace Hidden
inductive Nat where
 | zero : Nat
 | succ : Nat → Nat
deriving Repr

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

instance : Add Nat where
  add := add

namespace Nat
theorem add_zero (m : Nat) : m + zero = m := rfl

theorem add_succ (m n : Nat) : m + succ n = succ (m + n) := rfl

theorem zero_add (n : Nat) : zero + n = n :=
  Nat.recOn (motive := fun x => zero + x = x) n
    rfl
    (fun n ih => by simpa [add_zero, add_succ])

end Nat
------
open Nat
theorem succ_add (n m : Nat) : succ n + m = succ (n + m) :=
  Nat.recOn (motive := fun x => succ n + x = succ (n + x)) m
    rfl
    (fun m ih => by simpa [add_succ (succ n)])

theorem add_comm (m n : Nat) : m + n = n + m :=
  Nat.recOn (motive := fun x => m + x = x + m) n
    (by simp [add_zero, zero_add])
    (fun m ih => by simp_all [succ_add, add_succ])
-------
end Hidden
```

# 그 밖의 재귀적 데이터 타입
%%%
tag := "other-recursive-data-types"
%%%

:::leanFirst
귀납적으로 정의한 타입의 예를 더 살펴보자. 임의의 타입 {leanRef}`α`에 대해 {leanRef}`α`의 원소를 담은 리스트 타입 {leanRef}`List α`가 라이브러리에 정의되어 있다.

```lean
namespace Hidden
------
inductive List (α : Type u) where
  | nil  : List α
  | cons (h : α) (t : List α) : List α

namespace List

def append (as bs : List α) : List α :=
  match as with
  | nil       => bs
  | cons a as => cons a (append as bs)

theorem nil_append (as : List α) : append nil as = as :=
  rfl

theorem cons_append (a : α) (as bs : List α) :
    append (cons a as) bs = cons a (append as bs) :=
  rfl

end List
-------
end Hidden
```

타입 {leanRef}`α`의 원소를 담은 리스트는 *빈 리스트*(empty list) {leanRef}`nil`이거나, 원소 {leanRef}`h : α` 뒤에 리스트 {leanRef}`t : List α`가 이어진 것이다. 첫 원소 {leanRef}`h`는 보통 리스트의 ‘머리’라고 하고, 나머지 {leanRef}`t`는 ‘꼬리’라고 한다.
:::

연습 삼아 다음을 증명하라.

```lean
namespace Hidden
inductive List (α : Type u) where
| nil  : List α
| cons : α → List α → List α
namespace List
def append (as bs : List α) : List α :=
 match as with
 | nil       => bs
 | cons a as => cons a (append as bs)
theorem nil_append (as : List α) : append nil as = as :=
 rfl
theorem cons_append (a : α) (as bs : List α)
                    : append (cons a as) bs = cons a (append as bs) :=
 rfl
------
theorem append_nil (as : List α) :
    append as nil = as :=
  sorry

theorem append_assoc (as bs cs : List α) :
    append (append as bs) cs = append as (append bs cs) :=
  sorry
-------
end List
end Hidden
```

:::setup
```
universe u
def length : {α : Type u} → List α → Nat := List.length
def append : {α : Type u} → List α → List α → List α := List.append
variable (as bs : List α)
```

리스트의 길이를 반환하는 함수 {lean}`length : {α : Type u} → List α → Nat`도 정의하고 예상대로 동작함을 증명하라. 예를 들어 {lean}`length (append as bs) = length as + length bs`를 보일 수 있다.
:::

또 다른 예로 이진 트리의 타입을 정의할 수 있다.

```lean
inductive BinaryTree where
  | leaf : BinaryTree
  | node : BinaryTree → BinaryTree → BinaryTree
```

가산 개의 가지를 갖는 트리의 타입까지 정의할 수 있다.

```lean
inductive CBTree where
  | leaf : CBTree
  | sup : (Nat → CBTree) → CBTree

namespace CBTree

def succ (t : CBTree) : CBTree :=
  sup (fun _ => t)

def toCBTree : Nat → CBTree
  | 0 => leaf
  | n+1 => succ (toCBTree n)

def omega : CBTree :=
  sup toCBTree

end CBTree
```

# 귀납적 타입을 위한 택틱
%%%
tag := "tactics-for-inductive-types"
%%%

귀납적 타입은 Lean에서 기초적인 역할을 하므로, 이런 타입을 효과적으로 다루는 택틱이 여럿 있다. 여기서는 그중 몇 가지를 살펴본다.

:::setup
```
variable {x : InductiveType}
```

{tactic}`cases`는 귀납적으로 정의한 타입의 원소에 작용한다. 이름 그대로 가능한 생성자에 따라 원소를 분해한다. 가장 기본적인 형태로는 지역 문맥에 있는 원소 {lean}`x`에 적용한다. 그러면 {lean}`x`를 각 생성자가 만든 값으로 대체한 경우들로 목표를 나눈다.
:::

```lean
example (p : Nat → Prop)
    (hz : p 0) (hs : ∀ n, p (Nat.succ n)) :
    ∀ n, p n := by
  intro n
  cases n
  . exact hz
--^ PROOF_STATE: A
  . apply hs
--^ PROOF_STATE: B
```

첫 번째 분기의 증명 상태는 다음과 같다.
```proofState A
case zero
p : Nat → Prop
hz : p 0
hs : ∀ (n : Nat), p n.succ
⊢ p 0
```
두 번째 분기의 증명 상태는 다음과 같다.
```proofState B
case succ
p : Nat → Prop
hz : p 0
hs : ∀ (n : Nat), p n.succ
n✝ : Nat
⊢ p (n✝ + 1)
```

:::leanFirst
더 편리한 기능도 있다. {leanRef}`cases`에서 {leanRef}`with` 절로 각 경우에 쓸 이름을 정할 수 있다. 아래 예에서는 {leanRef}`succ`의 인수에 {leanRef}`m`이라는 이름을 주어 두 번째 경우가 {leanRef}`succ m`을 가리키게 한다. 나아가 cases는 지역 문맥에서 대상 변수에 의존하는 요소를 찾아낸다. 이 요소들을 목표로 되돌리고 경우를 나눈 뒤 다시 문맥에 도입한다. 아래 예에서 가정 {leanRef}`h : n ≠ 0`은 첫 번째 분기에서 {leanRef}`h : 0 ≠ 0`으로, 두 번째 분기에서 {leanRef}`h : m + 1 ≠ 0`으로 바뀐다.

```lean (showProofStates := "C D")
open Nat

example (n : Nat) (h : n ≠ 0) : succ (pred n) = n := by
  cases n with
  | zero =>
  --     ^ PROOF_STATE: C
    apply absurd rfl h
  | succ m =>
  --       ^ PROOF_STATE: D
    rfl
```
:::

{leanRef}`cases`는 명제를 증명할 때뿐 아니라 데이터를 만들 때도 쓸 수 있다.

```lean
def f (n : Nat) : Nat := by
  cases n; exact 3; exact 7

example : f 0 = 3 := rfl
example : f 5 = 7 := rfl
```

여기서도 cases는 문맥의 의존 요소를 목표로 되돌리고, 경우를 나눈 뒤 다시 도입한다.

```lean
def Tuple (α : Type) (n : Nat) :=
  { as : List α // as.length = n }

def f {n : Nat} (t : Tuple α n) : Nat := by
  cases n; exact 3; exact 7

def myTuple : Tuple Nat 3 :=
  ⟨[0, 1, 2], rfl⟩

example : f myTuple = 7 :=
  rfl
```

다음은 인수를 받는 생성자가 여러 개인 예다.

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo

def silly (x : Foo) : Nat := by
  cases x with
  | bar1 a b => exact b
  | bar2 c d e => exact e
```

각 생성자의 경우는 생성자를 선언한 순서대로 해결할 필요가 없다.

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
------
def silly (x : Foo) : Nat := by
  cases x with
  | bar2 c d e => exact e
  | bar1 a b => exact b
```

:::leanFirst
{leanRef}`with` 구문은 구조적인 증명을 작성하는 데 편리하다. Lean은 한 목표에 집중하고 변수 이름을 지정할 수 있는 보완 수단인 {leanRef}`case` 택틱도 제공한다.

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
------
def silly (x : Foo) : Nat := by
  cases x
  case bar1 a b => exact b
  case bar2 c d e => exact e
```
:::

{leanRef}`case` 택틱은 생성자에 알맞은 목표를 찾는다. 예를 들어 위의 목표를 반대 순서로 해결할 수 있다.

```lean
inductive Foo where
  | bar1 : Nat → Nat → Foo
  | bar2 : Nat → Nat → Nat → Foo
------
def silly (x : Foo) : Nat := by
  cases x
  case bar2 c d e => exact e
  case bar1 a b => exact b
```

{leanRef}`cases`는 임의의 식에도 적용할 수 있다. 그 식이 목표에 있다면 cases는 해당 식에 대해 목표를 일반화한다. 그 결과 전칭 양화된 변수를 도입하고 그 변수에 대해 경우를 나눈다.

```lean
open Nat

example (p : Nat → Prop) (hz : p 0) (hs : ∀ n, p (succ n)) (m k : Nat)
        : p (m + 3 * k) := by
  cases m + 3 * k
  exact hz   -- goal is p 0
  apply hs   -- goal is a : Nat ⊢ p (succ a)
```

이는 ‘{leanRef}`m + 3 * k`가 0인지 어떤 수의 후속자인지에 따라 경우를 나누라’는 뜻으로 생각할 수 있다. 다음과 같은 효과를 낸다.

```lean (showProofStates := "Z S")
open Nat

example (p : Nat → Prop) (hz : p 0) (hs : ∀ n, p (succ n)) (m k : Nat)
        : p (m + 3 * k) := by
  generalize m + 3 * k = n
  cases n
  -- ^ PROOF_STATE: Z
  exact hz
  -- ^ PROOF_STATE: S
  apply hs
```

{leanRef}`generalize`는 식 {leanRef}`m + 3 * k`를 없앤다. 중요한 것은 식이 {leanRef}`0` 형태인지 {leanRef}`n✝ + 1` 형태인지뿐이다. 이 형태의 {leanRef}`cases`는 등식의 식, 이 경우에는 {leanRef}`m + 3 * k`를 언급하는 가정은 목표로 되돌리지 _않는다_. 그런 항이 가정에도 있고 그 가정까지 일반화하려면 {tactic}`revert`로 직접 되돌려야 한다.

경우를 나눌 식이 목표에 나타나지 않으면 {tactic}`cases` 택틱은 {tactic}`have`를 써서 식의 타입을 문맥에 넣는다. 다음 예를 보자.

```lean
example (p : Prop) (m n : Nat)
        (h₁ : m < n → p) (h₂ : m ≥ n → p) : p := by
  cases Nat.lt_or_ge m n
  case inl hlt => exact h₁ hlt
  --           ^ PROOF_STATE: one
  case inr hge => exact h₂ hge
  --           ^ PROOF_STATE: two
```

정리 {leanRef}`Nat.lt_or_ge m n`은 {leanRef}`m < n`{lit}`  ∨  `{leanRef}`m ≥ n`을 말한다. 위의 증명은 이 두 경우를 나누는 것으로 보는 것이 자연스럽다. 첫 분기에는 가정 {leanRef}`hlt : m < n`이, 두 번째 분기에는 가정 {leanRef}`hge : m ≥ n`이 있다. 위 증명은 다음과 같은 방식으로 동작한다.

```lean
example (p : Prop) (m n : Nat)
        (h₁ : m < n → p) (h₂ : m ≥ n → p) : p := by
  have h : m < n ∨ m ≥ n := Nat.lt_or_ge m n
  cases h
  case inl hlt => exact h₁ hlt
  case inr hge => exact h₂ hge
```

처음 두 줄을 지나면 가정 {leanRef}`h : m < n ∨ m ≥ n`이 생긴다. 이 가정에 대해 경우를 나누면 된다.

:::leanFirst
또 다른 예로 자연수 등식의 판정 가능성을 이용해 {leanRef}`m = n`과 {leanRef}`m ≠ n`의 두 경우로 나누어 보자.

```lean
#check Nat.sub_self

example (m n : Nat) : m - n = 0 ∨ m ≠ n := by
  cases Decidable.em (m = n) with
  | inl heq => rw [heq]; apply Or.inl; exact Nat.sub_self n
  | inr hne => apply Or.inr; exact hne
```
:::

{kw}`open `{lit}`Classical`을 쓰면 모든 명제에 대해 배중률을 사용한다는 점을 떠올려 보자. 그러나 Lean은 타입 클래스 추론({ref "type-classes"}[타입 클래스] 참고)으로 적절한 결정 절차를 찾을 수 있다. 따라서 계산 가능한 함수에서도 이 경우 분할을 쓸 수 있다.

:::leanFirst
{leanRef}`cases` 택틱으로 경우를 나누어 증명하듯 {leanRef}`induction` 택틱으로 귀납법을 써서 증명할 수 있다. 구문은 {leanRef}`cases`와 비슷하지만, 인수로는 지역 문맥에 있는 항만 줄 수 있다. 다음 예를 보자.

```lean
namespace Hidden
------
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih]
-------
end Hidden
```
:::

:::leanFirst
{leanRef}`cases`와 마찬가지로 {leanRef}`with` 대신 {leanRef}`case` 택틱을 쓸 수 있다.

```lean
namespace Hidden
------
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n
  case zero => rfl
  case succ n ih => rw [Nat.add_succ, ih]
-------
end Hidden
```
:::

예를 더 살펴보자.
:::TODO
FIXME
:::
```lean
namespace Hidden
inductive Nat where
  | zero
  | succ : Nat → Nat

def Nat.toNat : Nat → _root_.Nat
  | .zero => .zero
  | .succ n => .succ n.toNat

def Nat.ofNat : _root_.Nat → Nat
  | .zero => .zero
  | .succ n => .succ (.ofNat n)

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

instance : Add Nat where
  add := add

instance : OfNat Nat n where
  ofNat := .ofNat n

@[simp]
theorem zero_zero : (.zero : Nat) = 0 := rfl
theorem add_zero (n : Nat) : n + 0 = n := rfl
theorem add_succ (n k : Nat) : n + k.succ = (n + k).succ := rfl
------
open Nat

theorem zero_add (n : Nat) : 0 + n = n := by
  induction n <;> simp [*, add_zero, add_succ]

theorem succ_add (m n : Nat) : succ m + n = succ (m + n) := by
  induction n <;> simp [*, add_zero, add_succ]

theorem add_comm (m n : Nat) : m + n = n + m := by
  induction n <;> simp [*, add_zero, add_succ, succ_add, zero_add]

theorem add_assoc (m n k : Nat) : m + n + k = m + (n + k) := by
  induction k <;> simp [*, add_zero, add_succ]
-------
end Hidden
```

{leanRef}`induction` 택틱은 대상(대전제)이 여러 개인 사용자 정의 귀납 원리도 지원한다. 다음 예에서는 시그니처가 아래와 같은 {name}`Nat.mod.inductionOn`을 쓴다.
```signature
Nat.mod.inductionOn
  {motive : Nat → Nat → Sort u}
  (x y  : Nat)
  (ind  : ∀ x y, 0 < y ∧ y ≤ x → motive (x - y) y → motive x y)
  (base : ∀ x y, ¬(0 < y ∧ y ≤ x) → motive x y) :
  motive x y
```


```lean
example (x : Nat) {y : Nat} (h : y > 0) : x % y < y := by
  induction x, y using Nat.mod.inductionOn with
  | ind x y h₁ ih =>
    rw [Nat.mod_eq_sub_mod h₁.2]
    exact ih h
  | base x y h₁ =>
    have : ¬ 0 < y ∨ ¬ y ≤ x := Iff.mp (Decidable.not_and_iff_or_not ..) h₁
    match this with
    | Or.inl h₁ => exact absurd h h₁
    | Or.inr h₁ =>
      have hgt : y > x := Nat.gt_of_not_le h₁
      rw [← Nat.mod_eq_of_lt hgt] at hgt
      assumption
```

택틱 안에서도 {kw}`match` 표기법을 사용할 수 있다.

```lean
example : p ∨ q → q ∨ p := by
  intro h
  match h with
  | Or.inl _  => apply Or.inr; assumption
  | Or.inr h2 => apply Or.inl; exact h2
```

:::leanFirst
편의를 위해 {leanRef}`intro`나 {leanRef}`funext` 같은 택틱에도 패턴 매칭을 통합해 두었다.

```lean
example : s ∧ q ∧ r → p ∧ r → q ∧ p := by
  intro ⟨_, ⟨hq, _⟩⟩ ⟨hp, _⟩
  exact ⟨hq, hp⟩

example :
    (fun (x : Nat × Nat) (y : Nat × Nat) => x.1 + y.2)
    =
    (fun (x : Nat × Nat) (z : Nat × Nat) => z.2 + x.1) := by
  funext (a, b) (c, d)
  show a + d = d + a
  rw [Nat.add_comm]
```
:::

:::leanFirst
마지막으로 귀납적 타입을 다루는 또 다른 택틱인 {leanRef}`injection`을 살펴보자. 귀납적 타입의 원소는 자유롭게 생성되도록 설계되어 있다. 즉, 생성자는 단사 함수이며 서로 다른 생성자의 치역은 겹치지 않는다. {leanRef}`injection` 택틱은 이 사실을 활용한다.

```lean
open Nat

example (m n k : Nat) (h : succ (succ m) = succ (succ n))
        : n + k = m + k := by
  injection h with h'
  injection h' with h''
  rw [h'']
```
:::

첫 번째 택틱 실행은 문맥에 {leanRef}`h' : m + 1 = n + 1`을 추가하고 두 번째는 {leanRef}`h'' : m = n`을 추가한다.

{leanRef}`injection` 택틱은 서로 다른 생성자가 만든 값이 같다고 가정했을 때 생기는 모순도 발견해 목표를 닫는다.

```lean
open Nat

example (m n : Nat) (h : succ m = 0) : n = n + 7 := by
  injection h

example (m n : Nat) (h : succ m = 0) : n = n + 7 := by
  contradiction

example (h : 7 = 4) : False := by
  contradiction
```

두 번째 예에서 보듯 {leanRef}`contradiction` 택틱도 이런 형태의 모순을 발견한다.

# 귀납적 타입족
%%%
tag := "inductive-families"
%%%

Lean이 받아들이는 귀납적 정의의 범위를 거의 다 살펴보았다. 지금까지 Lean에서는 재귀적 생성자의 개수에 제한 없이 귀납적 타입을 도입할 수 있음을 보았다. 사실 귀납적 정의 하나로 인덱스가 붙은 귀납적 타입 _족_을 도입할 수도 있다. 그 방법을 알아보자.

귀납적 타입족은 다음과 같은 형태의 동시 귀납으로 정의하는 인덱스가 붙은 타입들의 모임이다.

```
inductive foo : ... → Sort u where
  | constructor₁ : ... → foo ...
  | constructor₂ : ... → foo ...
  ...
  | constructorₙ : ... → foo ...
```
::::setup
```
universe u
```

:::leanFirst
일반적인 귀납적 정의가 어떤 {leanRef}`Sort u`의 원소를 구성하는 데 비해 이 일반화된 형태는 함수 {lit}`... → `{lean}`Sort u`를 구성한다. 여기서 ‘{lit}`...`’은 인수 타입의 나열이며, 이 인수들을 *인덱스*(index)라고도 한다. 생성자마다 타입족에 속하는 타입 가운데 하나의 원소를 구성한다. 한 가지 예가 {leanRef}`α`의 원소를 담는 길이 {leanRef}`n`의 벡터 타입 {leanRef}`Vect α n`이다.

```lean
inductive Vect (α : Type u) : Nat → Type u where
  | nil  : Vect α 0
  | cons : α → {n : Nat} → Vect α n → Vect α (n + 1)
```
:::
::::

생성자 {leanRef}`cons`는 {leanRef}`Vect α n`의 원소를 받아 {leanRef}`Vect α (n + 1)`의 원소를 반환한다. 이렇게 타입족의 한 타입에 속하는 원소로 다른 타입의 원소를 만든다.

좀 더 특별한 예는 Lean의 등식 타입 정의다.

```lean
namespace Hidden
------
inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a
-------
end Hidden
```

:::setup
```
variable (α : Sort u) (a : α) (x : α)
```

이 정의는 고정된 {leanRef}`α : Sort u`와 {leanRef}`a : α`마다 {lean}`x : α`를 인덱스로 하는 타입족 {lean}`Eq a x`를 만든다. 그런데 생성자는 {leanRef}`Eq a a`의 원소인 {leanRef}`refl` 하나뿐이다. 직관적으로 {lean}`Eq a x`의 증명을 만드는 유일한 방법은 {lean}`x`가 {lean}`a`일 때 반사성을 적용하는 것이다. 타입족 {lean}`Eq a x`에서 원소가 있는 유일한 타입은 {lean}`Eq a a`다. Lean이 생성한 제거 원리는 다음과 같다.
:::

```lean
set_option pp.proofs true
--------
universe u v

#check (@Eq.rec : {α : Sort u} → {a : α} →
                  {motive : (x : α) → a = x → Sort v} →
                  motive a rfl →
                  {b : α} → (h : a = b) → motive b h)
```

생성자 {leanRef}`refl`과 제거자 {leanRef}`Eq.rec`만으로 등식의 기본 공리가 모두 따라온다는 것은 주목할 만하다. 다만 등식의 정의는 일반적인 귀납적 정의와는 조금 다르다. {ref "axiomatic-details"}[공리적 세부 사항]에서 살펴본다.

재귀자 {leanRef}`Eq.rec`는 대입을 정의하는 데도 쓰인다.

```lean
namespace Hidden
------
theorem subst {α : Type u} {a b : α} {p : α → Prop}
    (h₁ : Eq a b) (h₂ : p a) : p b :=
  Eq.rec (motive := fun x _ => p x) h₂ h₁
-------
end Hidden
```

{kw}`match`를 사용해 {leanRef}`subst`를 정의할 수도 있다.

```lean
namespace Hidden
------
theorem subst {α : Type u} {a b : α} {p : α → Prop}
    (h₁ : Eq a b) (h₂ : p a) : p b :=
  match h₁ with
  | rfl => h₂
-------
end Hidden
```

실제로 Lean은 {name}`Eq.casesOn`과 {name}`Eq.ndrec` 같은 자동 생성 보조 선언에 기반한 정의를 사용해 {kw}`match` 식을 컴파일한다. 이 보조 선언도 {leanRef}`Eq.rec`로 정의한다.

```lean
theorem subst {α : Type u} {a b : α} {p : α → Prop}
    (h₁ : a = b) (h₂ : p a) : p b :=
  match h₁ with
  | rfl => h₂

set_option pp.all true
#print subst

#print subst.match_1_1

#print Eq.casesOn

#print Eq.ndrec
```

{leanRef}`h₁ : a = b`에 재귀자나 {kw}`match`를 쓰면 {leanRef}`a`와 {leanRef}`b`가 같다고 놓을 수 있다. 그 경우 {leanRef}`p a`와 {leanRef}`p b`도 같다.

:::leanFirst
{leanRef}`Eq`가 대칭적이고 추이적임을 증명하기는 어렵지 않다. 다음 예에서는 {leanRef}`symm`을 증명하고, 정리 {leanRef}`trans`와 {leanRef}`congr`(*합동성*(congruence))의 증명은 연습문제로 남긴다.

```lean
namespace Hidden
------
variable {α β : Type u} {a b c : α}

theorem symm (h : Eq a b) : Eq b a :=
  match h with
  | rfl => rfl

theorem trans (h₁ : Eq a b) (h₂ : Eq b c) : Eq a c :=
  sorry

theorem congr (f : α → β) (h : Eq a b) : Eq (f a) (f b) :=
  sorry
-------
end Hidden
```
:::

타입 이론 문헌에는 귀납적 정의를 일반화한 방식이 더 있다. 예를 들어 _귀납-재귀_(induction-recursion)와 _귀납-귀납_(induction-induction) 원리가 있다. Lean은 이들을 지원하지 않는다.

# 공리적 세부 사항
%%%
tag := "axiomatic-details"
%%%

지금까지 예를 들어 귀납적 타입과 그 구문을 설명했다. 이 절에서는 공리적 토대에 관심 있는 독자를 위해 세부 내용을 더 설명한다.

귀납적 타입의 생성자는 _매개변수_와 _인덱스_를 받는다. 직관적으로 매개변수는 귀납적 구성 내내 고정되는 인수이고, 인덱스는 동시에 구성하는 타입족의 각 타입을 지정하는 인수다. 생성자 각각에는 타입이 있어야 하며, 인수의 타입은 이전에 정의한 타입, 매개변수와 인덱스의 타입, 지금 정의하는 귀납적 타입족으로 구성한다. 지금 정의하는 타입족이 나타난다면 반드시 *엄격히 양인*(strictly positive) 방식으로만 나타나야 한다. 즉, 그 타입족이 나타나는 생성자 인수는 의존 화살표 타입이고, 정의 중인 타입은 그 화살표의 결과 타입에만 나타난다. 이때 인덱스는 상수와 앞선 인수로 지정한다.

귀납적 타입은 어떤 {leanRef}`u`에 대한 {leanRef}`Sort u`에 속한다. 그러면 {leanRef}`u`에 어떤 유니버스 수준을 넣을 수 있을까? 귀납적 타입족 {lit}`C`의 정의에 들어 있는 각 생성자 {lit}`c`는 다음 형태다.

```
  c : (a : α) → (b : β[a]) → C a p[a,b]
```

여기서 {lit}`a`는 데이터 타입 매개변수의 나열, {lit}`b`는 생성자 인수의 나열, {lit}`p[a, b]`는 결과가 귀납적 타입족의 어느 타입에 속하는지 정하는 인덱스다. (이 설명은 다소 오해를 부를 수 있다. 의존 관계가 맞는다면 생성자의 인수는 어떤 순서로든 나타날 수 있기 때문이다.) 귀납적 타입이 {lean}`Prop`, 즉 {lean}`Sort 0`에 속하도록 지정했는지에 따라 {lit}`C`의 유니버스 수준에 두 가지 제약이 적용된다.

먼저 귀납적 타입이 {lean}`Prop`에 속하도록 지정하지 _않은_ 경우를 살펴보자. 이때 유니버스 수준 {leanRef}`u`는 다음 제약을 만족해야 한다.

> 위와 같은 각 생성자 {lit}`c`와 나열 {lit}`β[a]`의 각 {lit}`βk[a]`에 대해, {lit}`βk[a] : Sort v`이면 {leanRef}`u` ≥ {leanRef}`v`이다.

다시 말해 유니버스 수준 {leanRef}`u`는 생성자의 각 인수 타입의 유니버스 수준 이상이어야 한다.

귀납적 타입이 {lean}`Prop`에 속하도록 지정하면 생성자 인수의 유니버스 수준에는 제약이 없다. 다만 이 수준은 제거 규칙에 영향을 준다. 일반적으로 귀납적 타입이 {lean}`Prop`에 속하면 제거 규칙의 동기도 {lean}`Prop`에 속해야 한다.

마지막 규칙에는 예외가 있다. 생성자가 하나뿐이고 그 인수 각각이 {lean}`Prop`에 속하거나 인덱스일 때는, 귀납적으로 정의한 {lean}`Prop`에서 임의의 {leanRef}`Sort`로 제거할 수 있다. 직관적으로 이때의 제거에는 인수 타입에 원소가 있다는 사실 외에 다른 정보가 필요하지 않다. 이 특수한 경우를 *단일 원소 제거*(singleton elimination)라고 한다.

귀납적으로 정의한 등식 타입의 제거자 {name}`Eq.rec`를 적용하면서 이미 단일 원소 제거를 보았다. {leanRef}`p a`와 {leanRef}`p b`가 임의의 타입이어도, 원소 {leanRef}`h : Eq a b`를 통해 {leanRef}`h₂ : p a`를 {leanRef}`p b`로 변환할 수 있다. 이 변환은 새 데이터를 만들지 않고 기존 데이터를 다시 해석하기 때문이다. 이종 등식과 정초 재귀에도 단일 원소 제거를 사용한다. 이는 {ref "well-founded-recursion-and-induction"}[귀납법과 재귀] 장에서 다룬다.

# 상호 귀납적 타입과 중첩 귀납적 타입
%%%
tag := "mutual-and-nested-inductive-types"
%%%

Lean이 귀납적 타입을 일반화한 두 가지 방식을 자주 쓴다. Lean은 이를 앞에서 설명한 더 기본적인 귀납적 타입으로 ‘컴파일’한다. 즉, 일반화된 정의를 구문 분석해 보조 귀납적 타입을 정의하고, 그 보조 타입으로 실제로 원하는 타입을 정의한다. 이 타입들을 효과적으로 쓰려면 다음 장에서 설명할 Lean의 방정식 컴파일러가 필요하다. 선언 자체는 일반적인 귀납적 정의에서 조금 달라진 형태이므로 여기서 설명한다.

먼저 Lean은 _상호 귀납적 타입_을 지원한다. 둘 이상의 귀납적 타입을 동시에 정의하면서 각각 다른 타입을 참조하는 방식이다.

```lean
mutual
  inductive Even : Nat → Prop where
    | even_zero : Even 0
    | even_succ : (n : Nat) → Odd n → Even (n + 1)

  inductive Odd : Nat → Prop where
    | odd_succ : (n : Nat) → Even n → Odd (n + 1)
end
```

이 예에서는 두 타입을 동시에 정의한다. 자연수 {leanRef}`n`이 {lean}`0`이거나 {leanRef}`Odd` 수보다 하나 더 크면 {leanRef}`Even`이고, {leanRef}`Even` 수보다 하나 더 크면 {leanRef}`Odd`다. 아래 연습문제에서 세부 사항을 직접 적어 보라.

:::leanFirst
상호 귀납적 정의로 마디에 {leanRef (in:="Tree (α")}`α`의 원소라는 라벨을 붙인 유한 트리도 정의할 수 있다.

```lean
mutual
    inductive Tree (α : Type u) where
      | node : α → TreeList α → Tree α

    inductive TreeList (α : Type u) where
      | nil  : TreeList α
      | cons : Tree α → TreeList α → TreeList α
end
```
:::

이 정의에서는 {leanRef}`α`의 원소와 서브트리 리스트를 주어 {leanRef}`Tree α`의 원소를 만든다. 이 리스트는 비어 있을 수도 있다. 서브트리 리스트는 타입 {leanRef}`TreeList α`로 표현한다. 이 타입은 빈 리스트 {leanRef}`nil`이거나 트리 하나와 {leanRef}`TreeList α`의 원소를 {leanRef}`cons`로 이은 것이다.

:::leanFirst
이 정의는 다루기 불편하다. Lean 라이브러리에 리스트를 다루는 함수와 정리가 여러 개 있으므로, 서브트리 리스트를 타입 {leanRef}`List (Tree α)`로 표현하면 더 편리하다. 타입 {leanRef}`TreeList α`가 {leanRef}`List (Tree α)`와 _동형_임을 보일 수 있지만, 이 동형을 따라 결과를 양쪽으로 옮기는 일은 번거롭다.

실제로 Lean은 우리가 원하는 귀납적 타입을 바로 정의할 수 있게 해 준다.

```lean
inductive Tree (α : Type u) where
  | mk : α → List (Tree α) → Tree α
```
:::

이를 *중첩 귀납적 타입*(nested inductive type)이라고 한다. {leanRef}`Tree`가 {leanRef}`mk`의 인수 중 엄격히 양인 위치에 나타나지 않고 타입 생성자 {leanRef}`List` 안에 중첩되므로, 앞 절에서 설명한 귀납적 타입의 엄격한 명세를 벗어난다. 이 경우 Lean은 커널에서 {leanRef}`TreeList α`와 {leanRef}`List (Tree α)` 사이의 동형을 자동으로 만들고 그 동형을 바탕으로 {leanRef}`Tree`의 생성자를 정의한다.

# 연습문제
%%%
tag := none
xrefTag := some (.provided "Lean-4___-_________-______-______--Inductive-Types--Exercises")
%%%

```setup
open Nat
variable {n m : Nat}
def length : List α → Nat
  | [] => 0
  | _ :: xs => length xs + 1
def reverse : List α → List α := go []
where
  go (acc : List α) : List α → List α
    | [] => acc
    | x :: xs => go (x :: acc) xs
variable {xs ys : List α}

inductive Term where
  | const (n : Nat)
  | var (n : Nat)
  | plus (s t : Term)
  | times (s t : Term)
open Term
variable {s t : Term}

```

1. 곱셈, 선행자 함수({lean}`pred 0 = 0`), 절단 뺄셈({lean}`m`이 {lean}`n` 이상이면 {lean}`n - m = 0`), 거듭제곱 등 자연수의 다른 연산을 정의하라. 이어서 이미 증명한 정리를 바탕으로 이러한 연산의 기본 성질을 몇 가지 증명하라.

   이 연산의 상당수는 이미 Lean의 핵심 라이브러리에 정의되어 있으므로, 이름이 충돌하지 않도록 {lit}`Hidden` 같은 이름 공간 안에서 작업하라.

2. {lean}`length`나 {lean}`reverse` 같은 리스트 연산을 정의하라. 다음과 같은 성질을 몇 가지 증명하라.

   a. {lean}`length (xs ++ ys) = length xs + length ys`

   b. {lean}`length (reverse xs) = length xs`

   c. {lean}`reverse (reverse xs) = xs`

3. 다음 생성자로 만든 항들로 이루어진 귀납적 데이터 타입을 정의하라.

   - {lean}`const n`은 자연수 {lean}`n`을 나타내는 상수
   - {lean}`var n`은 번호가 {lean}`n`인 변수
   - {lean}`plus s t`는 {leanRef}`s`와 {leanRef}`t`의 합
   - {lean}`times s t`는 {leanRef}`s`와 {leanRef}`t`의 곱

   변수에 값을 할당했을 때 이런 항을 평가하는 함수를 재귀적으로 정의하라.

4. 마찬가지로 명제 논리식의 타입을 정의하라. 이 타입에 대한 평가 함수, 식의 복잡도를 재는 함수, 주어진 변수 자리에 다른 식을 대입하는 함수도 정의하라.
