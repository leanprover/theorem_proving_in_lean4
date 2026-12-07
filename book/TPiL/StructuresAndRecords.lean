-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre Manual
open TPiL

#doc (Manual) "구조체와 레코드" =>
%%%
tag := "structures-and-records"
file := "Structures-and-Records"
%%%

Lean의 기초 체계에 귀납적 타입이 포함되어 있음을 보았다. 타입 유니버스와 의존 화살표 타입, 귀납적 타입만을 바탕으로 상당한 분량의 수학을 구축할 수 있다는 사실도 살펴보았다. 그 밖의 모든 구성은 이 셋에서 따라온다. Lean 표준 라이브러리에는 {lean}`Nat`, {lean}`Prod`, {lean}`List` 등 귀납적 타입의 예가 많다. 논리 연산자도 귀납적 타입으로 정의한다.

재귀적이지 않고 생성자가 하나뿐인 귀납적 타입을 구조체 또는 *레코드*(record)라고 한다. 곱 타입과 의존 곱 타입(시그마 타입)이 구조체의 예다. 일반적으로 구조체 {lit}`S`를 정의할 때는 각 {lit}`S` 값을 ‘분해’하여 필드에 들어 있는 값을 꺼내는 *사영*(projection) 함수를 정의한다. 쌍의 첫 번째와 두 번째 원소를 반환하는 함수 {lean}`Prod.fst`와 {lean}`Prod.snd`가 그 예다.

프로그램을 작성하거나 수학을 형식화할 때 필드가 많은 구조체를 정의할 일이 종종 있다. Lean은 이 작업을 돕는 {kw}`structure` 명령을 제공한다. 이 명령으로 구조체를 정의하면 Lean이 사영 함수를 모두 자동으로 생성한다. {kw}`structure` 명령으로 기존 구조체를 바탕으로 새 구조체를 정의할 수도 있다. Lean은 주어진 구조체의 값을 정의하는 편리한 표기도 제공한다.

# 구조체 선언하기
%%%
tag := "declaring-structures"
%%%

structure 명령은 본질적으로 귀납적 데이터 타입을 정의하는 ‘프런트엔드’다. 각 {kw}`structure` 선언은 같은 이름의 이름 공간을 도입한다. 일반적인 형태는 다음과 같다.

```
    structure <name> <parameters> <parent-structures> where
      <constructor> :: <fields>
```

대부분의 부분은 생략할 수 있다. 다음 예를 보자.

```lean
structure Point (α : Type u) where
  mk ::
  x : α
  y : α
```

:::setup
```
structure Point (α : Type u) where
  mk ::
  x : α
  y : α
variable (p : Point α) (a b : α)
```
타입 {leanRef}`Point`의 값은 {lean}`Point.mk a b`로 만들고, 점 {lean}`p`의 필드는 {lean}`Point.x p`와 {lean}`Point.y p`로 꺼낸다. (아래에서 보듯 {lean}`p.x`와 {lean}`p.y`도 쓸 수 있다.) structure 명령은 유용한 재귀자와 정리도 생성한다. 위 선언에서 생성되는 것 가운데 일부는 다음과 같다.
:::

```lean
structure Point (α : Type u) where
  mk ::
  x : α
  y : α
------
-- a Type
#check Point

-- the eliminator
#check @Point.rec

-- the constructor
#check @Point.mk -- message: @Point.mk : {α : Type u_1} → α → α → Point α

-- a projection
#check @Point.x -- message: @Point.x : {α : Type u_1} → Point α → α

-- a projection
#check @Point.y -- message: @Point.y : {α : Type u_1} → Point α → α
```

생성자 이름을 지정하지 않으면 기본적으로 {lit}`mk`라는 이름이 붙는다.

:::leanFirst
자동 생성된 요소를 사용하는 간단한 정리와 식의 예를 보자. 여느 때처럼 {leanRef}`open Point` 명령을 사용해 접두어 {leanRef}`Point`를 생략할 수 있다.

```lean
structure Point (α : Type u) where
  x : α
  y : α
------
#eval Point.x (Point.mk 10 20) -- message: 10

#eval Point.y (Point.mk 10 20) -- message: 20

open Point

example (a b : α) : x (mk a b) = a :=
  rfl

example (a b : α) : y (mk a b) = b :=
  rfl
```
:::


:::setup
```
structure Point (α : Type u) where
  x : α
  y : α
variable (p : Point Nat)
```


{lean}`p : Point Nat`이 주어졌을 때, *점 표기법*(dot notation) {lean}`p.x`는 {lean}`Point.x p`를 줄여 쓴 것이다. 이 표기를 사용하면 구조체의 필드에 편리하게 접근할 수 있다.
:::

```lean
structure Point (α : Type u) where
 x : α
 y : α
------
def p := Point.mk 10 20

#check p.x  -- message: p.x : Nat
#eval p.x   -- message: 10
#eval p.y   -- message: 20
```

:::leanFirst
점 표기법은 레코드의 사영을 쓸 때뿐 아니라 구조체와 이름이 같은 이름 공간에 정의된 함수를 적용할 때도 편리하다. {ref "conjunction"}[논리곱]에서 살펴보았듯이 {leanRef}`p`의 타입이 {leanRef}`Point`일 때, {lit}`foo`의 첫 명시적 인수 타입이 {leanRef}`Point`라고 가정하면 식 {lit}`p.foo`는 {lit}`Point.foo p`로 해석된다. 따라서 아래 예에서 식 {leanRef}`p.add q`는 {lit}`Point.add p q`를 줄여 쓴 것이다.

```lean
structure Point (α : Type u) where
  x : α
  y : α
deriving Repr

def Point.add (p q : Point Nat) :=
  mk (p.x + q.x) (p.y + q.y)

def p : Point Nat := Point.mk 1 2
def q : Point Nat := Point.mk 3 4

#eval p.add q  -- message: { x := 4, y := 6 }
```
:::

:::setup
```
structure Point (α : Type u) where
  x : α
  y : α
deriving Repr

variable {α : Type u}
```

다음 장에서는 {lean}`α`에 덧셈 연산이 있다고 가정해, {leanRef}`add`와 같은 함수가 {lean}`Point Nat`에만 적용되는 대신 일반적인 {lean}`Point α`의 원소에 대해 동작하도록 정의하는 방법을 배운다.
:::

:::leanFirst
더 일반적으로 {lit}`p : Point`일 때 식 {lit}`p.foo x y z`를 쓰면, Lean은 {lit}`Point.foo`의 인수 중 타입이 {lit}`Point`인 첫 자리에 {lit}`p`를 넣는다. 예를 들어 아래의 스칼라 곱 정의를 사용하면 {leanRef}`p.smul 3`은 {leanRef}`Point.smul 3 p`로 해석된다.

```lean
structure Point (α : Type u) where
 x : α
 y : α
 deriving Repr
------
def Point.smul (n : Nat) (p : Point Nat) :=
  Point.mk (n * p.x) (n * p.y)

def p : Point Nat := Point.mk 1 2

#eval p.smul 3  -- message: { x := 3, y := 6 }

example {p : Point Nat} : p.smul 3 = Point.smul 3 p := rfl
```
:::

리스트를 두 번째 명시적 인수로 받는 함수 {name}`List.map`에도 비슷한 방법을 자주 쓴다.

```lean
#check @List.map

def xs : List Nat := [1, 2, 3]
def f : Nat → Nat := fun x => x * x

#eval xs.map f  -- message: [1, 4, 9]

example {xs : List α} {f : α → β} :
    xs.map f = List.map f xs :=
  rfl
```

여기서 {leanRef}`xs.map f`는 {leanRef}`List.map f xs`로 해석된다.

# 객체
%%%
tag := "objects"
%%%

지금까지 생성자로 구조체 타입의 원소를 만들었다. 필드가 많은 구조체에서는 필드를 정의한 순서를 기억해야 해서 불편할 때가 많다. 따라서 Lean은 구조체 타입의 원소를 정의하는 다음과 같은 표기도 제공한다.

```
    { (<field-name> := <expr>)* : structure-type }
    or
    { (<field-name> := <expr>)* }
```

기대 타입에서 구조체 이름을 추론할 수 있다면 접미사 {lit}`: structure-type`을 생략해도 된다. 예를 들어 이 표기로 ‘점’을 정의할 수 있다. 필드를 적은 순서는 중요하지 않으므로 아래의 모든 식은 같은 점을 정의한다.

```lean
structure Point (α : Type u) where
  x : α
  y : α

#check { x := 10, y := 20 : Point Nat }  -- message: { x := 10, y := 20 } : Point Nat

#check { y := 20, x := 10 : Point _ } -- message: { x := 10, y := 20 } : Point Nat

#check ({ x := 10, y := 20 } : Point Nat) -- message: { x := 10, y := 20 } : Point Nat

example : Point Nat :=
  { y := 20, x := 10 }
```

필드를 중괄호로 묶어 암시적으로 표시할 수 있다. 암시적 필드는 생성자의 암시적 매개변수가 된다.

필드의 값을 지정하지 않으면 Lean이 추론하려고 시도한다. 값을 추론할 수 없으면 해당 자리표시자를 합성하지 못했다는 오류를 표시한다.

```lean
structure MyStruct where
    {α : Type u}
    {β : Type v}
    a : α
    b : β

#check { a := 10, b := true : MyStruct }
```

*레코드 갱신*(record update)도 자주 쓰는 연산이다. 기존 레코드의 한 필드 또는 여러 필드의 값을 바꿔 새 레코드 객체를 만드는 일이다. Lean에서는 필드에 값을 지정하는 부분 앞에 {lit}`s `{kw}`with`를 붙이면, 값을 지정하지 않은 필드를 앞서 정의한 구조체 객체 {lit}`s`에서 가져온다. 레코드 객체를 여러 개 주면 Lean이 값을 지정하지 않은 필드가 있는 객체를 찾을 때까지 순서대로 살펴본다. 모든 객체를 살펴본 뒤에도 지정되지 않은 필드가 있으면 오류를 낸다.

```lean
structure Point (α : Type u) where
  x : α
  y : α
deriving Repr

def p : Point Nat :=
  { x := 1, y := 2 }

#eval { p with y := 3 }  -- message: { x := 1, y := 3 }

#eval { p with x := 4 }  -- message: { x := 4, y := 2 }

structure Point3 (α : Type u) where
  x : α
  y : α
  z : α

def q : Point3 Nat :=
  { x := 5, y := 5, z := 5 }

def r : Point3 Nat :=
  { p, q with x := 6 }

example : r.x = 6 := rfl
example : r.y = 2 := rfl
example : r.z = 5 := rfl
```

# 상속
%%%
tag := "inheritance"
%%%

새 필드를 추가하여 기존 구조체를 _확장_할 수 있다. 이 기능을 사용하면 일종의 *상속*(inheritance)을 구현할 수 있다.

```lean
structure Point (α : Type u) where
  x : α
  y : α

inductive Color where
  | red | green | blue

structure ColorPoint (α : Type u) extends Point α where
  c : Color
```

다음 예에서는 *다중 상속*(multiple inheritance)으로 구조체를 정의한 뒤 부모 구조체들의 객체를 사용해 새 객체를 정의한다.

```lean
structure Point (α : Type u) where
  x : α
  y : α
  z : α

structure RGBValue where
  red : Nat
  green : Nat
  blue : Nat

structure RedGreenPoint (α : Type u) extends Point α, RGBValue where
  no_blue : blue = 0

def p : Point Nat :=
  { x := 10, y := 10, z := 20 }

def rgp : RedGreenPoint Nat :=
  { p with red := 200, green := 40, blue := 0, no_blue := rfl }

example : rgp.x   = 10 := rfl
example : rgp.red = 200 := rfl
```
