-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre
open Verso.Genre.Manual hiding tactic
open TPiL

#doc (Manual) "타입 클래스" =>
%%%
tag := "type-classes"
file := "Type-Classes"
%%%

타입 클래스는 함수형 프로그래밍 언어에서 *임시 다형성*(ad-hoc polymorphism)을 체계적으로 지원하기 위해 도입되었다. 먼저 덧셈 같은 임시 다형 함수는 쉽게 구현할 수 있다는 점에 주목하자. 함수가 타입별 덧셈 구현을 인수로 받아 나머지 인수에 그 구현을 적용하면 된다. 예를 들어 Lean에서 덧셈 구현을 담을 구조체를 선언한다고 하자.

```lean
namespace Ex
------
structure Add (α : Type) where
  add : α → α → α

#check @Add.add -- message: @Add.add : {α : Type} → Add α → α → α → α
------
end Ex
```


::::setup
```
namespace Ex
structure Add (α : Type) where
  add : α → α → α
def double (s : Add α) (x : α) : α :=
  s.add x x
variable {n : Nat}
```
:::leanFirst
위 Lean 코드에서 필드 {leanRef}`add`의 타입은 {lean}`Add.add : {α : Type} → Add α → α → α → α`이다. 타입 {leanRef}`α`를 감싼 중괄호는 이 인수가 암시적임을 나타낸다. {leanRef}`double`을 다음과 같이 구현할 수 있다.


```lean
namespace Ex
structure Add (α : Type) where
  add : α → α → α
------
def double (s : Add α) (x : α) : α :=
  s.add x x

#eval double { add := Nat.add } 10 -- message: 20

#eval double { add := Nat.mul } 10 -- message: 100

#eval double { add := Int.add } 10 -- message: 20
------
end Ex
```
:::

{lean}`double { add := Nat.add } n`으로 자연수 {lean}`n`을 두 배로 만들 수 있다. 하지만 사용자가 이처럼 매번 직접 구현을 넘기는 일은 매우 번거롭다. 그렇게 하면 임시 다형성의 이점 대부분을 잃는다.
::::

:::leanFirst
*타입 클래스*(type class)의 핵심은 {leanRef}`Add α` 같은 인수를 암시적으로 두고 사용자가 정의한 인스턴스 모음에서 필요한 인스턴스를 자동으로 합성하는 것이다. 이 과정을 *타입 클래스 해결*(type class resolution)이라고 한다. 위 예제에서 {kw}`structure`를 {kw}`class`로 바꾸면 {leanRef}`Add.add`의 타입은 다음과 같이 바뀐다.

```lean
namespace Ex
------
class Add (α : Type) where
  add : α → α → α

#check @Add.add -- message: @Add.add : {α : Type} → [self : Add α] → α → α → α
------
end Ex
```
:::

대괄호는 타입이 {leanRef}`Add α`인 인수가 *인스턴스 암시적 매개변수*(instance implicit)에 해당한다는 뜻이다. 즉, 타입 클래스 해결로 합성해야 한다. 이 버전의 {leanRef}`add`는 Haskell의 {lit}`add :: Add a => a -> a -> a`에 해당한다. 인스턴스도 비슷하게 다음과 같이 등록할 수 있다.

```lean
namespace Ex
class Add (α : Type) where
  add : α → α → α
------
instance : Add Nat where
  add := Nat.add

instance : Add Int where
  add := Int.add

instance : Add Float where
  add := Float.add
------
end Ex
```

::::leanFirst
:::setup
```
namespace Ex
class Add (α : Type) where
  add : α → α → α
------
instance : Add Nat where
  add := Nat.add

instance : Add Int where
  add := Int.add

instance : Add Float where
  add := Float.add

variable (n m : Nat)
```
이제 {lean}`n : Nat`과 {lean}`m : Nat`에 대해 항 {lean}`Add.add n m`을 쓰면 {lean}`Add Nat`을 목표로 타입 클래스 해결이 시작된다. 그러면 위에서 정의한 {lean}`Nat`의 인스턴스를 합성한다. 이제 인스턴스 암시적 매개변수로 {leanRef}`double`을 다시 구현할 수 있다.
:::

```lean
namespace Ex
class Add (α : Type) where
  add : α → α → α
instance : Add Nat where
 add := Nat.add
instance : Add Int where
 add := Int.add
instance : Add Float where
 add := Float.add
------
def double [Add α] (x : α) : α :=
  Add.add x x

#check @double -- message: @double : {α : Type} → [Add α] → α → α

#eval double 10 -- message: 20

#eval double (10 : Int) -- message: 20

#eval double (7 : Float) -- message: 14.000000

#eval double (239.0 + 2) -- message: 482.000000

------
end Ex
```
::::

:::leanFirst
일반적으로 인스턴스는 다른 인스턴스에 복잡한 방식으로 의존할 수 있다. 예를 들어 {leanRef}`α`에 덧셈이 있으면 {leanRef}`Array α`에도 덧셈이 있도록 인스턴스를 선언할 수 있다.

```lean
instance [Add α] : Add (Array α) where
  add x y := Array.zipWith (· + ·) x y

#eval Add.add #[1, 2] #[3, 4] -- message: #[4, 6]

#eval #[1, 2] + #[3, 4] -- message: #[4, 6]
```
:::

Lean에서 {leanRef}`(· + ·)`은 {lean}`fun x y => x + y`의 표기다.


:::setup
```
def head [Inhabited α] (xs : List α) : α := default
variable {α : Type u} {x : α} {xs : List α} [Inhabited α]
```

위 예제에서는 타입 클래스로 표기법을 오버로딩하는 방법을 보여 주었다. 이번에는 다른 활용을 살펴보자. 주어진 타입의 임의의 원소가 필요할 때가 많다. Lean에는 원소가 하나도 없는 타입이 있다는 점을 떠올려 보자. 예외적인 경우에 임의의 원소를 반환하도록 정의하고 싶을 때가 있다. 예를 들어 {lean}`xs`의 타입이 {lean}`List α`일 때 식 {lean}`head xs`의 타입을 {lean}`α`로 만들고 싶을 수 있다. 마찬가지로 타입이 비어 있지 않다는 가정을 추가하면 성립하는 정리가 많다. 예를 들어 {lean}`α`가 타입이면 {lean}`∃ x : α, x = x`는 {lean}`α`가 비어 있지 않을 때만 참이다. 표준 라이브러리는 타입 클래스 추론으로 원소가 있는 타입의 ‘기본’ 원소를 알아낼 수 있도록 타입 클래스 {lean}`Inhabited`를 정의한다. 먼저 위 절차의 첫 단계로 적절한 클래스를 선언하자.



```lean
namespace Ex
------
class Inhabited (α : Type u) where
  default : α

#check @Inhabited.default -- message: @Inhabited.default : {α : Type u_1} → [self : Inhabited α] → α
------
end Ex
```

{leanRef}`Inhabited.default`에는 명시적 인수가 없다.

클래스 {lean}`Inhabited α`의 원소는 어떤 원소 {lean}`x : α`에 대해 {lean}`Inhabited.mk x` 형태인 식이다. 사영 {lean}`Inhabited.default`를 쓰면 {lean}`Inhabited α`의 원소에서 이러한 {lean}`α`의 원소를 ‘꺼낼’ 수 있다. 이제 이 클래스에 인스턴스를 몇 가지 추가하자.
:::

```lean
namespace Ex
class Inhabited (a : Type _) where
 default : a
------
instance : Inhabited Bool where
  default := true

instance : Inhabited Nat where
  default := 0

instance : Inhabited Unit where
  default := ()

instance : Inhabited Prop where
  default := True

#eval (Inhabited.default : Nat) -- message: 0

#eval (Inhabited.default : Bool) -- message: true
--------
end Ex
```

{kw}`export` 명령을 써서 {lean}`Inhabited.default`의 별칭 {lean}`default`를 만들 수 있다.

```lean
namespace Ex
class Inhabited (a : Type _) where
 default : a
instance : Inhabited Bool where
 default := true
instance : Inhabited Nat where
 default := 0
instance : Inhabited Unit where
 default := ()
instance : Inhabited Prop where
 default := True
------
export Inhabited (default)

#eval (default : Nat) -- message: 0

#eval (default : Bool) -- message: true
------
end Ex
```

# 인스턴스 연결하기
%%%
tag := "chaining-instances"
%%%

타입 클래스 추론이 여기까지라면 특별히 강력하지 않을 것이다. 정교화기가 조회 테이블에서 찾을 인스턴스 목록을 저장하는 기능에 그치기 때문이다. 타입 클래스 추론이 강력한 이유는 인스턴스를 _연결_할 수 있다는 데 있다. 즉, 하나의 인스턴스 선언이 타입 클래스의 다른 암시적 인스턴스에 의존할 수 있다. 그러면 클래스 추론은 Prolog와 비슷한 방식으로 인스턴스를 재귀적으로 잇고, 필요하면 백트래킹하며 탐색한다.

:::leanFirst
예를 들어 다음 정의는 두 타입 {leanRef}`α`와 {leanRef}`β`에 원소가 있으면 그 곱에도 원소가 있음을 보인다.

```lean
instance [Inhabited α] [Inhabited β] : Inhabited (α × β) where
  default := (default, default)
```
:::

앞의 인스턴스 선언에 이 선언을 추가하면, 타입 클래스 추론으로 예를 들어 {lean}`Nat × Bool`의 기본 원소를 알아낼 수 있다.

```lean
namespace Ex
class Inhabited (α : Type u) where
 default : α
instance : Inhabited Bool where
 default := true
instance : Inhabited Nat where
 default := 0
opaque default [Inhabited α] : α :=
 Inhabited.default
------
instance [Inhabited α] [Inhabited β] : Inhabited (α × β) where
  default := (default, default)

#eval (default : Nat × Bool) -- message: (0, true)
------
end Ex
```

마찬가지로 적절한 상수 함수를 써서 함수 타입에 원소가 있게 할 수 있다.

```lean
instance [Inhabited β] : Inhabited (α → β) where
  default := fun _ => default
```

연습 삼아 {lean}`List`와 {lean}`Sum` 같은 다른 타입의 기본 인스턴스를 정의해 보라.

:::setup
```
universe u
set_option checkBinderAnnotations false
```
Lean 표준 라이브러리에는 정의 {name}`inferInstance`가 있다. 타입은 {lean}`{α : Sort u} → [i : α] → α`이며, 기대 타입이 인스턴스일 때 타입 클래스 해결을 시작하도록 하는 데 유용하다.
:::

```lean
#check (inferInstance : Inhabited Nat) -- message: inferInstance : Inhabited Nat

def foo : Inhabited (Nat × Nat) :=
  inferInstance

theorem ex : foo.default = (default, default) :=
  rfl
```

:::leanFirst
{leanRef}`#print` 명령으로 {leanRef}`inferInstance`의 정의가 얼마나 간단한지 확인할 수 있다.

```lean
#print inferInstance
```
:::

# ToString
%%%
tag := "ToString"
%%%
```setup
universe u
```

:::leanFirst
다형적 메서드 {leanRef}`toString`의 타입은 {lean}`{α : Type u} → [ToString α] → α → String`이다. 직접 정의한 타입에 대해 인스턴스를 구현하고 인스턴스를 연결해 복잡한 값을 문자열로 바꿀 수 있다. Lean은 기본 제공 타입 대부분에 대해 {lean}`ToString` 인스턴스를 제공한다.

```lean
structure Person where
  name : String
  age  : Nat

instance : ToString Person where
  toString p := p.name ++ "@" ++ toString p.age

#eval toString { name := "Leo", age := 542 : Person } -- message: "Leo@542"

#eval toString ({ name := "Daniel", age := 18 : Person }, "hello") -- message: "(Daniel@18, hello)"
```
:::

# 수 리터럴
%%%
tag := "numerals"
%%%

Lean에서 수 리터럴은 다형적이다. {name}`OfNat` 타입 클래스를 구현한 어떤 타입의 원소도 수 리터럴, 예를 들어 {lit}`2`로 나타낼 수 있다.

```lean
structure Rational where
  num : Int
  den : Nat
  inv : den ≠ 0

instance : OfNat Rational n where
  ofNat := { num := n, den := 1, inv := by decide }

instance : ToString Rational where
  toString r := s!"{r.num}/{r.den}"

#eval (2 : Rational) -- message: 2/1

#check (2 : Rational) -- message: 2 : Rational

#check (2 : Nat)      -- message: 2 : Nat
```

:::setup
```
structure Rational where
  num : Int
  den : Nat
  inv : den ≠ 0

instance : OfNat Rational n where
  ofNat := { num := n, den := 1, inv := by decide }

instance : ToString Rational where
  toString r := s!"{r.num}/{r.den}"
```
Lean은 항 {lean}`(2 : Nat)`과 {lean}`(2 : Rational)`을 각각 {lean (type := "Nat")}`@OfNat.ofNat Nat 2 (@instOfNatNat 2)`와 {lean}`@OfNat.ofNat Rational 2 (@instOfNatRational 2)`로 정교화한다. 정교화한 항에 나타나는 수 리터럴 {lit}`2`를 _원시_ 자연수라고 한다. 매크로 {lean}`nat_lit 2`를 써서 원시 자연수 {lit}`2`를 입력할 수 있다.
:::

```lean
#check nat_lit 2  -- message: 2 : Nat
```

원시 자연수에는 다형성이 _없다_.

{lean}`OfNat` 인스턴스는 수 리터럴을 매개변수로 삼으므로 특정 수 리터럴에 대해 인스턴스를 정의할 수 있다. 두 번째 인수는 위 예에서처럼 변수인 경우가 많으며, _원시_ 자연수일 수도 있다.

```lean
class Monoid (α : Type u) where
  unit : α
  op   : α → α → α

instance [s : Monoid α] : OfNat α (nat_lit 1) where
  ofNat := s.unit

def getUnit [Monoid α] : α :=
  1
```

# 출력 매개변수
%%%
tag := "output-parameters"
%%%

:::setup
```
universe u
variable (T : Type u)
```

기본적으로 Lean은 항 {lean}`T`가 알려져 있고 빠진 부분이 없을 때에만 인스턴스 {lean}`Inhabited T`를 합성하려 한다. 아래 명령에서는 타입 일부가 빠져 있으므로, 즉 {lit}`_`가 있으므로 {lit}`typeclass instance problem is stuck, it is often due to metavariables` 오류가 발생한다.
:::

```lean
/--
error: typeclass instance problem is stuck, it is often due to metavariables
  Inhabited (Nat × ?m.2)
-/
#guard_msgs (error) in
#eval (inferInstance : Inhabited (Nat × _))
```

타입 클래스 {lean}`Inhabited`의 매개변수는 타입 클래스 합성기의 _입력_ 값으로 볼 수 있다. 타입 클래스에 매개변수가 여러 개 있으면 그중 일부를 {deftech (key := "output parameters")}[*출력 매개변수*](output parameter)로 표시할 수 있다. Lean은 이 매개변수에 미정인 부분이 남아 있어도 타입 클래스 합성을 시작한다. 다음 예에서는 출력 매개변수로 _이종_ 다형적 곱셈을 정의한다.

```lean
namespace Ex
------
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

export HMul (hMul)

instance : HMul Nat Nat Nat where
  hMul := Nat.mul

instance : HMul Nat (Array Nat) (Array Nat) where
  hMul a bs := bs.map (fun b => hMul a b)

#eval hMul 4 3           -- message: 12

#eval hMul 4 #[2, 3, 4]  -- message: #[8, 12, 16]
------
end Ex
```

매개변수 {leanRef}`α`와 {leanRef}`β`는 입력 매개변수로, {leanRef}`γ`는 출력 매개변수로 취급한다. 적용 {leanRef}`hMul a b`에서 {leanRef}`a`와 {leanRef}`b`의 타입을 알면 타입 클래스 합성기를 실행하고, 결과 타입은 출력 매개변수 {leanRef}`γ`에서 얻는다. 위 예에서는 인스턴스를 두 개 정의했다. 첫 번째는 자연수끼리의 동종 곱셈이고, 두 번째는 배열에 대한 스칼라 곱이다. 인스턴스를 연결해 두 번째 인스턴스를 일반화할 수 있다는 점에 주목하자.

```lean
namespace Ex
------
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

export HMul (hMul)

instance : HMul Nat Nat Nat where
  hMul := Nat.mul

instance : HMul Int Int Int where
  hMul := Int.mul

instance [HMul α β γ] : HMul α (Array β) (Array γ) where
  hMul a bs := bs.map (fun b => hMul a b)

#eval hMul 4 3                    -- message: 12

#eval hMul 4 #[2, 3, 4]           -- message: #[8, 12, 16]

#eval hMul (-2) #[3, -1, 4]       -- message: #[-6, 2, -8]

#eval hMul 2 #[#[2, 3], #[0, 4]]  -- message: #[#[4, 6], #[0, 8]]
------
end Ex
```

인스턴스 {leanRef}`HMul α β γ`가 있으면 새로 만든 배열 스칼라 곱 인스턴스를 사용해 타입이 {leanRef}`Array β`인 배열에 타입이 {leanRef}`α`인 스칼라를 곱할 수 있다. 마지막 {kw}`#eval`에서는 배열을 원소로 하는 배열에 이 인스턴스를 두 번 사용했다.

인스턴스 합성에서 후보를 고를 때 출력 매개변수는 고려하지 않는다. 출력 매개변수의 값이 이미 정해진 문맥에서도 그 값은 사용하지 않는다. 입력 매개변수만으로 인스턴스를 찾은 뒤, Lean은 이미 알려진 출력 매개변수 값과 찾은 인스턴스에서 얻은 값이 일치하는지 검사한다.

Lean은 입력 매개변수와 출력 매개변수의 특징을 일부씩 갖는 {deftech (key := "semi-output parameters")}[*준출력 매개변수*](semi-output parameter)도 제공한다. 후보 인스턴스를 고를 때는 입력 매개변수처럼 고려한다. 값이 정해지지 않았을 때는 출력 매개변수처럼 그 값을 채울 수 있지만, 값을 하나로 결정하지는 않는다. 어떤 인스턴스를 먼저 고려하느냐에 따라 선택 결과가 달라질 수 있어 준출력 매개변수를 쓰는 인스턴스 합성은 예측하기 더 어렵지만 더 유연하다.

# 기본 인스턴스
%%%
tag := "default-instances"
%%%

클래스 {leanRef}`HMul`에서는 매개변수 {leanRef}`α`와 {leanRef}`β`를 입력 값으로 취급한다. 따라서 두 타입을 모두 알아야 타입 클래스 합성이 시작된다. 이 제약은 지나치게 엄격할 때가 있다.

```lean
namespace Ex
------
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

export HMul (hMul)

instance : HMul Int Int Int where
  hMul := Int.mul

def xs : List Int := [1, 2, 3]

/--
error: typeclass instance problem is stuck
  HMul Int ?m.2 (?m.11 y)

Note: Lean will not try to resolve this typeclass instance problem because the second type argument to `HMul` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
-/
#guard_msgs (error) in
#eval fun y => xs.map (fun x => hMul x y)
------
end Ex
```

{leanRef}`y`의 타입이 주어지지 않았으므로 Lean은 {leanRef}`HMul`의 인스턴스를 합성하지 않는다. 그러나 이런 상황에서는 {leanRef}`y`와 {leanRef}`x`의 타입이 같다고 가정하는 것이 자연스럽다. *기본 인스턴스*(default instance)를 써서 그렇게 할 수 있다.

```lean
namespace Ex
------
class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

export HMul (hMul)

@[default_instance]
instance : HMul Int Int Int where
  hMul := Int.mul

def xs : List Int := [1, 2, 3]

#check fun y => xs.map (fun x => hMul x y)  -- message: fun y => List.map (fun x => hMul x y) xs : Int → List Int
------
end Ex
```

:::setup
```
variable {α : Type u} {β : Type v} {γ : Type w} {a : α} {b : β} {n : Nat}
variable [HAdd α β γ] [HSub α β γ] [HMul α β γ] [HDiv α β γ] [HMod α β γ]
```
위의 인스턴스에 {attr}`[default_instance]` 속성을 표시하면 Lean에 아직 처리되지 않은 타입 클래스 합성 문제에 이 인스턴스를 사용하라고 지정한다. Lean의 실제 구현에는 산술 연산자에 대해 동종 클래스와 이종 클래스가 정의되어 있다. {lean}`a + b`, {lean}`a * b`, {lean}`a - b`, {lean}`a / b`, {lean}`a % b`는 이종 클래스 쪽의 표기다. 인스턴스 {lean}`OfNat Nat n`은 클래스 {lean}`OfNat`의 기본 인스턴스이며 우선순위는 100이다. 기대 타입을 알 수 없을 때 수 리터럴 {lean}`2`의 타입이 {lean}`Nat`인 이유다. 더 높은 우선순위의 기본 인스턴스를 정의하면 기본 제공 인스턴스보다 먼저 쓰이게 할 수 있다.
:::
```lean
structure Rational where
  num : Int
  den : Nat
  inv : den ≠ 0

@[default_instance 200]
instance : OfNat Rational n where
  ofNat := { num := n, den := 1, inv := by decide }

instance : ToString Rational where
  toString r := s!"{r.num}/{r.den}"

#check 2 -- message: 2 : Rational
```

:::setup
```
variable {α : Type u} {xs : List α} [Mul α] [OfNat α 2]
```

*우선순위*(priority)는 서로 다른 기본 인스턴스의 상호작용을 조절하는 데도 유용하다. 예를 들어 {lean}`xs`의 타입이 {lean}`List α`라고 하자. {lean}`xs.map (fun x => 2 * x)`를 정교화할 때 곱셈의 동종 인스턴스가 {lean}`OfNat α 2`의 기본 인스턴스보다 높은 우선순위를 갖기를 원한다. 이는 {lean}`HMul α α α`만 구현하고 {lean}`HMul Nat α α`는 구현하지 않았을 때 특히 중요하다. 이제 Lean에서 표기 {lit}`a * b`를 어떻게 정의하는지 살펴보자.
:::
```lean
namespace Ex
------
class OfNat (α : Type u) (n : Nat) where
  ofNat : α

@[default_instance]
instance (n : Nat) : OfNat Nat n where
  ofNat := n

class HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  hMul : α → β → γ

class Mul (α : Type u) where
  mul : α → α → α

@[default_instance 10]
instance [Mul α] : HMul α α α where
  hMul a b := Mul.mul a b

infixl:70 " * " => HMul.hMul
------
end Ex
```

{leanRef}`Mul` 클래스는 동종 곱셈만 구현하는 타입에 편리하다.

# 지역 인스턴스
%%%
tag := "local-instances"
%%%

Lean은 속성을 이용해 타입 클래스를 구현한다. 따라서 {kw}`local` 수식어를 써서 효력이 현재 {kw}`section`이나 {kw}`namespace`가 닫힐 때까지, 또는 현재 파일이 끝날 때까지만 유지되게 할 수 있다.

```lean
structure Point where
  x : Nat
  y : Nat

section

local instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end -- instance `Add Point` is not active anymore

/--
error: failed to synthesize instance of type class
  HAdd Point Point ?m.5

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def triple (p : Point) :=
  p + p + p
```

{kw}`attribute` 명령으로 현재의 {kw}`section`이나 {kw}`namespace`가 닫힐 때까지, 또는 현재 파일이 끝날 때까지 인스턴스를 일시적으로 비활성화할 수도 있다.

```lean
structure Point where
  x : Nat
  y : Nat

instance addPoint : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

attribute [-instance] addPoint

/--
error: failed to synthesize instance of type class
  HAdd Point Point ?m.5

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def triple (p : Point) :=
  p + p + p  -- Error: failed to synthesize instance
```

이 명령은 문제를 진단할 때만 쓰기를 권한다.

# 범위 지정 인스턴스
%%%
tag := "scoped-instances"
%%%

이름 공간에서 *범위 지정 인스턴스*(scoped instance)를 선언할 수도 있다. 해당 이름 공간 안에 있거나 그 이름 공간을 열었을 때만 이 인스턴스가 활성화된다.

```lean
structure Point where
  x : Nat
  y : Nat

namespace Point

scoped instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end Point
-- instance `Add Point` is not active anymore

/--
error: failed to synthesize instance of type class
  HAdd Point Point ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error) in
#check fun (p : Point) => p + p + p

namespace Point
-- instance `Add Point` is active again
#check fun (p : Point) => p + p + p

end Point

open Point -- activates instance `Add Point`
#check fun (p : Point) => p + p + p
```

{kw}`open scoped`{lit}` <namespace>` 명령으로 범위 지정 속성을 활성화할 수 있다. 이 명령은 이름 공간의 이름들을 ‘열지는’ 않는다.

```lean
structure Point where
  x : Nat
  y : Nat

namespace Point

scoped instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end Point

open scoped Point -- activates instance `Add Point`
#check fun (p : Point) => p + p + p

/--
error: Unknown identifier `double`
-/
#guard_msgs (error) in
#check fun (p : Point) => double p
```

# 결정가능한 명제
%%%
tag := "decidable-propositions"
%%%

표준 라이브러리에 정의된 타입 클래스의 다른 예인 결정가능한 명제를 살펴보자. 이 클래스는 {lean}`Decidable`이다. 대략 {lean}`Prop`의 원소가 참인지 거짓인지 판정할 수 있으면 *결정가능한 명제*(decidable proposition)라고 한다. 고전 수학에서는 모든 명제가 결정가능하므로 이 구별은 구성적 수학에서만 의미가 있다. 그러나 예를 들어 고전적 원리로 경우를 나누어 함수를 정의하면 그 함수는 계산할 수 없다. 알고리즘 관점에서 {lean}`Decidable` 타입 클래스를 사용하면 명제가 참인지 실제로 판정하는 절차를 추론할 수 있다. 따라서 계산 가능한 정의가 있을 때 이를 지원하면서, 고전적 정의와 고전적 추론으로 자연스럽게 넘어갈 수도 있다.

표준 라이브러리에서 {lean}`Decidable`은 형식적으로 다음과 같이 정의한다.

```lean
namespace Hidden
------
class inductive Decidable (p : Prop) where
  | isFalse (h : ¬p) : Decidable p
  | isTrue  (h : p)  : Decidable p
------
end Hidden
```

:::setup
```
variable {p : Prop} (t : Decidable p) (t' : p ∨ ¬p) (a b : α)
```

논리적으로 원소 {lean}`t : Decidable p`가 있다는 것은 원소 {lean}`t' : p ∨ ¬p`가 있다는 것보다 강하다. {lean}`p`의 진릿값에 따라 임의의 타입에 속한 값을 정의할 수 있기 때문이다. 예를 들어 식 {lean}`if p then a else b`가 의미 있으려면 {lean}`p`가 결정가능함을 알아야 한다. 이 식은 {lean}`ite p a b`의 구문 설탕이다. {lean}`ite`는 다음과 같이 정의한다.
:::
```lean
namespace Hidden
------
def ite {α : Sort u}
    (c : Prop) [h : Decidable c]
    (t e : α) : α :=
  h.casesOn (motive := fun _ => α) (fun _ => e) (fun _ => t)
------
end Hidden
```

:::leanFirst
표준 라이브러리에는 {leanRef}`ite`의 변형인 {leanRef}`dite`도 있다. 의존적 if-then-else 식이며, 정의는 다음과 같다.

```lean
namespace Hidden
------
def dite {α : Sort u}
    (c : Prop) [h : Decidable c]
    (t : c → α) (e : Not c → α) : α :=
  Decidable.casesOn (motive := fun _ => α) h e t
------
end Hidden
```
:::

:::setup
```
variable {c : Prop} [Decidable c] (t : c → α) (e : ¬c → α) (hc : c) (hnc : ¬c)
```
```lean (show := false)
example [Decidable c] (t e : α) : α := if h : c then t else e
```

즉, {lean}`dite c t e`의 ‘then’ 분기에서는 {lean}`hc : c`를, ‘else’ 분기에서는 {lean}`hnc : ¬c`를 가정할 수 있다. {lean}`dite`를 더 편하게 사용할 수 있도록 Lean은 {lean}`dite c (fun h : c => t h) (fun h : ¬c => e h)` 대신 {leanRef}`if h : c then t else e`로 적을 수 있게 한다.
:::

고전 논리 없이 모든 명제가 결정가능함을 증명할 수는 없다. 그러나 _일부_ 명제가 결정가능함은 증명할 수 있다. 예를 들어 자연수와 정수의 등식이나 비교 같은 기본 연산이 결정가능함을 보일 수 있다. 또한 명제 논리의 연산자는 결정가능성을 보존한다.

```lean
#check @instDecidableAnd -- message: @instDecidableAnd : {p q : Prop} → [dp : Decidable p] → [dq : Decidable q] → Decidable (p ∧ q)

#check @instDecidableOr
#check @instDecidableNot
```

따라서 자연수 위의 결정가능한 술어에 대해 경우를 나누어 정의할 수 있다.

```lean
def step (a b x : Nat) : Nat :=
  if x < a ∨ x > b then 0 else 1

set_option pp.explicit true
#print step
```

암시적 인수의 표시를 켜면 정교화기가 적절한 인스턴스를 적용하는 것만으로 명제 {leanRef}`x < a ∨ x > b`의 결정가능성을 추론했음을 확인할 수 있다.

고전 공리로 모든 명제가 결정가능함을 증명할 수 있다. 이름 공간 {lit}`Classical`을 열면 고전 공리를 불러오고 결정가능성의 일반 인스턴스를 사용할 수 있다.

```lean
open Classical
```

:::setup
```
open Classical
variable {p : Prop}
```
그러면 {lean}`Decidable p`는 모든 {leanRef}`p`에 대해 인스턴스를 갖는다. 따라서 고전적으로 추론할 때 결정가능성을 가정하는 라이브러리의 정리를 자유롭게 사용할 수 있다. {ref "axioms-and-computation"}[공리와 계산]에서 보겠지만, 배중률을 써서 정의한 함수는 계산에 사용할 수 없게 될 수도 있다. 그래서 표준 라이브러리는 {lean}`propDecidable` 인스턴스에 낮은 우선순위를 부여한다.
:::

```lean
namespace Hidden
------
open Classical
noncomputable scoped
instance (priority := low) propDecidable (a : Prop) : Decidable a :=
  choice <| match em a with
    | Or.inl h => ⟨isTrue h⟩
    | Or.inr h => ⟨isFalse h⟩
------
end Hidden
```

따라서 Lean은 다른 인스턴스를 우선하고, 결정가능성을 추론하려는 다른 시도가 모두 실패했을 때만 {leanRef}`propDecidable`을 사용한다.

{lean}`Decidable` 타입 클래스는 정리를 증명하는 간단한 자동화 기능도 제공한다. 표준 라이브러리는 {lean}`Decidable` 인스턴스를 사용해 단순한 목표를 해결하는 택틱 {tactic}`decide`, 그리고 {lean}`Decidable` 인스턴스를 사용해 대응하는 {lean}`Bool` 값을 계산하는 함수 {name}`decide`를 제공한다.

```lean
example : 10 < 5 ∨ 1 > 0 := by
  decide

example : ¬(True ∧ False) := by
  decide

example : 10 * 20 = 200 := by
  decide

theorem ex : True ∧ 2 = 1 + 1 := by
  decide

#print ex

#check @of_decide_eq_true -- message: @of_decide_eq_true : ∀ {p : Prop} [inst : Decidable p], decide p = true → p

#check @decide -- message: decide : (p : Prop) → [h : Decidable p] → Bool
```

:::setup
```
variable {p : Prop} [Decidable p]
```

동작 방식은 다음과 같다. 식 {lean}`decide p`는 {leanRef}`p`에 대한 결정 절차를 추론하려고 시도하며, 성공하면 {lean}`true`나 {lean}`false`로 평가된다. 특히 {leanRef}`p`가 참이고 자유 변수가 없는 식이면 {leanRef}`decide p`는 정의적으로 불리언 {lean}`true`로 축약된다. {lean}`decide p = true`가 성립한다는 가정에서 {lean}`of_decide_eq_true`는 {lean}`p`의 증명을 만든다. 택틱 {tactic}`decide`는 이를 결합해 목표 {lean}`p`를 증명한다. 앞의 설명에 따라, {lean}`p`에 대해 추론한 결정 절차에 {lean}`isTrue`의 경우로 정의적으로 평가되기에 충분한 정보가 있으면 {tactic}`decide`가 성공한다.
:::

# 타입 클래스 추론 관리하기
%%%
tag := "managing-type-class-inference"
%%%

타입 클래스 추론으로 Lean이 알아낼 수 있는 식을 적어야 할 때, {name}`inferInstance`를 써서 Lean에 추론을 요청할 수 있다.

```lean
def foo : Add Nat := inferInstance
def bar : Inhabited (Nat → Nat) := inferInstance

#check @inferInstance -- message: @inferInstance : {α : Sort u_1} → [i : α] → α
```

:::setup
```
variable (t : T)
```

Lean의 {lean}`(t : T)` 표기로 인스턴스를 찾으려는 클래스를 간결하게 지정할 수도 있다.
:::

```lean
#check (inferInstance : Add Nat)
```

:::leanFirst
클래스가 정의 안에 가려져 Lean이 인스턴스를 찾지 못할 때가 있다. 예를 들어 Lean은 {leanRef}`Inhabited (Set α)`의 인스턴스를 찾지 못한다. 다음과 같이 직접 선언할 수 있다.

```lean
def Set (α : Type u) := α → Prop

/--
error: failed to synthesize instance of type class
  Inhabited (Set α)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Inhabited (Set α) :=
  inferInstance

instance : Inhabited (Set α) :=
  inferInstanceAs (Inhabited (α → Prop))
```
:::

타입 클래스 추론이 예상한 인스턴스를 찾지 못하거나, 더 심하면 무한 반복에 빠져 시간 제한을 넘길 때도 있다. Lean은 이런 문제를 진단할 수 있도록 탐색의 추적 기록을 요청하는 기능을 제공한다.

```lean
set_option trace.Meta.synthInstance true
```

VS Code를 사용한다면 해당 정리나 정의에 마우스를 올리거나 {kbd}[`Ctrl` `Shift` `Enter`]로 메시지 창을 열어 결과를 읽을 수 있다.

다음 옵션으로 탐색 범위를 제한할 수도 있다.

```lean
set_option synthInstance.maxHeartbeats 10000
set_option synthInstance.maxSize 400
```

옵션 {option}`synthInstance.maxHeartbeats`는 타입 클래스 해결 문제 하나에 허용되는 최대 하트비트 수를 지정한다. 하트비트는 소규모 메모리 할당 횟수를 천 단위로 센 값이다. 0은 제한이 없다는 뜻이다. 옵션 {option}`synthInstance.maxSize`는 타입 클래스 인스턴스 합성 절차에서 해를 구성하는 데 사용할 수 있는 최대 인스턴스 수다.

VS Code와 Emacs의 Lean 편집기 모드에서는 {kw}`set_option`을 쓸 때 탭 자동 완성으로 알맞은 옵션을 찾을 수 있다.

앞에서 말했듯 주어진 문맥의 타입 클래스 인스턴스는 Prolog와 비슷한 프로그램을 이뤄 백트래킹 탐색이 일어난다. 프로그램의 효율과 찾게 되는 해는 시스템이 인스턴스를 시도하는 순서에 따라 달라질 수 있다. 나중에 선언한 인스턴스를 먼저 시도한다. 인스턴스가 다른 모듈에 선언되어 있으면 시도 순서는 이름 공간을 연 순서에 따라 정해진다. 나중에 연 이름 공간의 인스턴스를 더 먼저 시도한다.

인스턴스에 _우선순위_를 부여하면 시도 순서를 바꿀 수 있다. 인스턴스를 선언하면 기본 우선순위 값이 지정된다. 인스턴스를 정의할 때 다른 우선순위를 지정할 수도 있다. 다음 예를 보자.

```lean
class Foo where
  a : Nat
  b : Nat

instance (priority := default + 1) i1 : Foo where
  a := 1
  b := 1

instance i2 : Foo where
  a := 2
  b := 2

example : Foo.a = 1 :=
  rfl

instance (priority := default + 2) i3 : Foo where
  a := 3
  b := 3

example : Foo.a = 3 :=
  rfl
```

# 타입 클래스를 이용한 강제 변환
%%%
tag := "coercions-using-type-classes"
%%%

:::setup
```
variable {n : Nat} {α : Type u} {as : List α}
def Set (α : Type u) := α → Prop

```

가장 기본적인 강제 변환은 한 타입의 원소를 다른 타입의 원소로 보낸다. 예를 들어 {lean}`Nat`에서 {lean}`Int`로의 강제 변환을 쓰면 임의의 원소 {lean}`n : Nat`을 {lean}`Int`의 원소로 볼 수 있다. 어떤 강제 변환은 매개변수에 의존한다. 예를 들어 임의의 타입 {lean}`α`에 대해 {lean}`as : List α`를 {lean}`Set α`의 원소, 즉 리스트에 나타나는 원소들의 집합으로 볼 수 있다. 이에 해당하는 강제 변환은 {lean}`α`를 매개변수로 하는 타입족 {lean}`List α`에 대해 정의한다.
:::

Lean에서는 다음 세 종류의 강제 변환을 선언할 수 있다.

- 한 타입족에서 다른 타입족으로
- 타입족에서 소트의 모음으로
- 타입족에서 함수 타입의 모음으로

첫 번째 강제 변환을 사용하면 출발 타입족에 속하는 타입의 원소를 대상 타입족에 속하는 대응 타입의 원소로 볼 수 있다. 두 번째는 출발 타입족에 속하는 타입의 원소를 타입으로, 세 번째는 함수로 볼 수 있게 한다. 각각 차례대로 살펴보자.

:::setup
```
variable {α : Type u} {β : Type v} [Coe α β]
```

Lean은 타입 클래스 해결을 바탕으로 강제 변환을 구현한다. {lean}`α`에서 {lean}`β`로 변환하려면 {lean}`Coe α β`의 인스턴스를 선언한다. 예를 들어 {lean}`Bool`에서 {lean}`Prop`로의 강제 변환을 다음과 같이 정의할 수 있다.

```lean
instance : Coe Bool Prop where
  coe b := b = true
```
:::

그러면 {kw}`if`-{kw}`then`-{kw}`else` 식에 불리언 항을 쓸 수 있다.

```lean
#eval if true then 5 else 3

#eval if false then 5 else 3
```

:::leanFirst
다음과 같이 {leanRef}`List α`에서 {leanRef}`Set α`로의 강제 변환도 정의할 수 있다.

```lean
def Set (α : Type u) := α → Prop
def Set.empty {α : Type u} : Set α := fun _ => False
def Set.mem (a : α) (s : Set α) : Prop := s a
def Set.singleton (a : α) : Set α := fun x => x = a
def Set.union (a b : Set α) : Set α := fun x => a x ∨ b x
notation "{ " a " }" => Set.singleton a
infix:55 " ∪ " => Set.union
------
def List.toSet : List α → Set α
  | []    => Set.empty
  | a::as => {a} ∪ as.toSet

instance : Coe (List α) (Set α) where
  coe a := a.toSet

def s : Set Nat := {1}

#check s ∪ [2, 3] -- message: s ∪ [2, 3].toSet : Set Nat
```
:::

표기 {lit}`↑`로 특정 위치에 강제 변환이 삽입되게 할 수 있다. 의도를 명확히 밝히고 강제 변환 해결 체계의 한계를 우회하는 데도 좋다.

```lean
def Set (α : Type u) := α → Prop
def Set.empty {α : Type u} : Set α := fun _ => False
def Set.mem (a : α) (s : Set α) : Prop := s a
def Set.singleton (a : α) : Set α := fun x => x = a
def Set.union (a b : Set α) : Set α := fun x => a x ∨ b x
notation "{ " a " }" => Set.singleton a
infix:55 " ∪ " => Set.union
def List.toSet : List α → Set α
  | []    => Set.empty
  | a::as => {a} ∪ as.toSet
instance : Coe (List α) (Set α) where
  coe a := a.toSet
------
def s : Set Nat := {1}

#check let x := ↑[2, 3]; s ∪ x -- message: let x := [2, 3].toSet; s ∪ x : Set Nat

#check let x := [2, 3]; s ∪ x -- message: let x := [2, 3]; s ∪ x.toSet : Set Nat
```


Lean은 타입 클래스 {lean}`CoeDep`로 의존적 강제 변환도 지원한다. 예를 들어 임의의 명제를 {lean}`Bool`로 변환할 수는 없지만, {lean}`Decidable` 타입 클래스를 구현한 명제라면 변환할 수 있다.

```lean
instance (p : Prop) [Decidable p] : CoeDep Prop p Bool where
  coe := decide p
```

Lean은 필요에 따라 의존하지 않는 강제 변환을 이어서 적용한다. 실제로 타입 클래스 {lean}`CoeT`는 {lean}`Coe`의 추이적 폐포다.

이제 두 번째 강제 변환을 살펴보자. _소트의 모음_이란 유니버스 {lean}`Type u`의 모음을 뜻한다. 두 번째 종류의 강제 변환은 다음 형태다.

```
    c : (x1 : A1) → ... → (xn : An) → F x1 ... xn → Type u
```

여기서 {lit}`F`는 앞에서와 같은 타입족이다. {lit}`t`의 타입이 {lit}`F a₁ ... aₙ`이면 {lit}`s : t`라고 쓸 수 있다. 즉, 이 강제 변환을 사용하면 {lit}`F a₁ ... aₙ`의 원소를 타입으로 볼 수 있다. 이는 구조의 바탕 집합에 해당하는 성분이 {lean}`Type`인 대수 구조를 정의할 때 유용하다. 예를 들어 반군을 다음과 같이 정의할 수 있다.

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)

instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
```

:::setup

```
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)

instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b

variable {S : Semigroup} (a b : S.carrier)

instance : CoeSort Semigroup (Type u) where
  coe s := s.carrier
universe u
```
즉, 반군은 타입 {leanRef}`carrier`와 곱셈 {leanRef}`mul`로 이루어지며 그 곱셈은 결합법칙을 만족한다. {kw}`instance` 명령을 쓰면 {lean}`a b : S.carrier`일 때 {lean}`Semigroup.mul S a b` 대신 {lean}`a * b`라고 쓸 수 있다. Lean은 {leanRef}`a`와 {leanRef}`b`의 타입에서 인수 {leanRef}`S`를 추론할 수 있다. 함수 {lean}`Semigroup.carrier`는 클래스 {leanRef}`Semigroup`을 소트 {leanRef}`Type u`로 보낸다.

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)
instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
------
#check Semigroup.carrier -- message: Semigroup.carrier.{u} (self : Semigroup) : Type u
```

이 함수를 강제 변환으로 선언하면 반군 {lean}`S : Semigroup`이 있을 때 {lean}`a : S.carrier` 대신 {lean}`a : S`라고 쓸 수 있다.

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)
instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
------
instance : CoeSort Semigroup (Type u) where
  coe s := s.carrier

example (S : Semigroup) (a b c : S) : (a * b) * c = a * (b * c) :=
  Semigroup.mul_assoc _ a b c
```

{leanRef}`(a b c : S)`라고 쓸 수 있는 것은 이 강제 변환 덕분이다. {lean}`Coe Semigroup (Type u)` 대신 {leanRef}`CoeSort Semigroup (Type u)`의 인스턴스를 정의한다는 점에 주목하자.

:::

::::setup
```
variable (B : Type u) (C : Type v)

```

_함수 타입의 모음_이란 파이 타입 {lean}`(z : B) → C`의 모음을 뜻한다. 세 번째 강제 변환은 다음 형태다.

```
    c : (x₁ : A₁) → ... → (xₙ : Aₙ) → (y : F x₁ ... xₙ) → (z : B) → C
```

:::leanFirst
여기서도 {lit}`F`는 타입족이며, {lit}`B`와 {lit}`C`는 {lit}`x₁, ..., xₙ, y`에 의존할 수 있다. {lit}`t`가 {lit}`F a₁ ... aₙ`의 원소라면 {lit}`t s`라고 쓸 수 있다. 즉, 이 강제 변환으로 {lit}`F a₁ ... aₙ`의 원소를 함수로 볼 수 있다. 위의 예를 이어서 반군 {leanRef}`S1`과 {leanRef}`S2` 사이의 준동형을 정의할 수 있다. 이는 {leanRef}`S1`의 바탕 집합에 해당하는 타입에서 {leanRef}`S2`의 바탕 집합에 해당하는 타입으로 가면서 곱셈을 보존하는 함수다. 여기서 암시적 강제 변환이 쓰인다. 사영 {leanRef}`Morphism.mor`는 준동형에 들어 있는 함수를 꺼낸다.


```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)
instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
instance : CoeSort Semigroup (Type u) where
  coe s := s.carrier
------
structure Morphism (S1 S2 : Semigroup) where
  mor : S1 → S2
  resp_mul : ∀ a b : S1, mor (a * b) = (mor a) * (mor b)

#check @Morphism.mor
```
:::

그러므로 이 사영은 세 번째 강제 변환을 적용하기 좋은 예다.
::::

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)
instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
instance : CoeSort Semigroup (Type u) where
  coe s := s.carrier
structure Morphism (S1 S2 : Semigroup) where
  mor : S1 → S2
  resp_mul : ∀ a b : S1, mor (a * b) = (mor a) * (mor b)
------
instance (S1 S2 : Semigroup) :
    CoeFun (Morphism S1 S2) (fun _ => S1 → S2) where
  coe m := m.mor

theorem resp_mul {S1 S2 : Semigroup} (f : Morphism S1 S2) (a b : S1)
        : f (a * b) = f a * f b :=
  f.resp_mul a b

example (S1 S2 : Semigroup) (f : Morphism S1 S2) (a : S1) :
      f (a * a * a) = f a * f a * f a :=
  calc f (a * a * a)
    _ = f (a * a) * f a := by rw [resp_mul f]
    _ = f a * f a * f a := by rw [resp_mul f]
```

강제 변환을 정의하면 {leanRef}`f.mor (a * a * a)` 대신 {leanRef}`f (a * a * a)`라고 쓸 수 있다. 함수가 필요한 곳에 {leanRef}`Morphism`인 {leanRef}`f`를 사용하면 Lean이 강제 변환을 삽입한다. {lean}`CoeSort`와 비슷하게 이 강제 변환에는 또 다른 클래스 {lean}`CoeFun`이 있다. 매개변수 {lit}`γ`는 변환 결과인 함수의 타입을 지정한다. 이 타입은 변환하기 전의 타입에 의존할 수 있다.
