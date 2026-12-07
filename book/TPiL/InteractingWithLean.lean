-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre Manual
open TPiL

#doc (Manual) "Lean과 상호작용하기" =>
%%%
tag := "Lean-4___-_________-______-______--Interacting-with-Lean"
file := "Interacting-with-Lean"
%%%

이제 수학적 대상을 정의하고 증명을 구성하는 언어로서 의존 타입 이론의 기초를 익혔다. 아직 배울 것은 새로운 데이터 타입을 정의하는 방법이다. 다음 장에서 *귀납적 데이터 타입*(inductive data type)을 소개하며 이를 다룬다. 이번 장에서는 타입 이론의 세부를 잠시 접어 두고, Lean과 상호작용하는 실용적인 방법을 살펴본다.

이 장의 내용이 모두 당장 필요한 것은 아니다. 먼저 훑어보며 Lean의 기능을 파악하고, 필요할 때 다시 찾아보기를 권한다.

# 메시지
%%%
tag := "messages"
%%%

Lean이 출력하는 메시지는 세 종류다.

: 오류

  코드에 모순이나 잘못이 있어 처리할 수 없으면 오류가 발생한다. 예를 들어 {lit}`)`가 빠진 구문 오류나, 함수에 자연수를 더하려고 할 때 생기는 타입 오류가 있다.

: 경고

  경고는 {lean}`sorry`가 남아 있는 것처럼 코드에 문제가 있을 가능성을 알려 준다. 오류가 있을 때와 달리 코드 자체는 의미가 있지만, 경고는 주의 깊게 살펴야 한다.

: 정보

  정보는 코드에 문제가 있다는 뜻이 아니다. {kw}`#check`와 {kw}`#eval` 같은 명령의 출력이 이에 해당한다.

Lean은 실행한 명령에서 예상한 메시지가 출력되는지 검사할 수 있다. 메시지가 일치하면 발생한 오류라도 무시하므로, 의도한 오류가 실제로 발생하는지 확인하는 데 쓸 수 있다. 메시지가 다르면 오류를 낸다. {kw}`#guard_msgs` 명령으로 예상 메시지를 지정한다.

다음 예를 보자.
```lean
/--
error: Type mismatch
  "Not a number"
has type
  String
but is expected to have type
  Nat
-/
#guard_msgs in
def x : Nat := "Not a number"
```

:::leanFirst
{leanRef}`#guard_msgs` 뒤에 소괄호로 메시지 종류를 지정하면 그 종류만 검사하고 나머지는 그대로 통과시킨다. 이 예에서 {leanRef}`#eval`은 {lean}`sorry` 때문에 오류를 내지만, {lean}`sorry`에 대해 항상 발생하는 경고는 평소처럼 표시한다.
```lean
/--
error: Aborting evaluation since the expression depends on the
'sorry' axiom, which can lead to runtime instability and crashes.

To attempt to evaluate anyway despite the risks, use the '#eval!'
command.
-/
#guard_msgs(error) in
#eval (sorry : Nat)
```
:::

이 설정이 없으면 두 메시지를 모두 검사한다.
```lean
/--
error: Aborting evaluation since the expression depends on the 'sorry'
axiom, which can lead to runtime instability and crashes.

To attempt to evaluate anyway despite the risks, use the '#eval!'
command.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
#eval (sorry : Nat)
```

이 책의 일부 예제에서는 {leanRef}`#guard_msgs`로 예상하는 오류를 표시한다.

# 파일 불러오기
%%%
tag := "importing-files"
%%%

Lean의 프런트엔드는 사용자 입력을 해석해 형식적인 식을 만들고, 그 식의 구문과 타입이 올바른지 검사한다. Lean은 여러 편집기를 지원하며, 편집기를 사용하면 입력하는 동안 계속 검사 결과와 피드백을 받을 수 있다. 자세한 내용은 Lean [문서](https://lean-lang.org/documentation/)에서 확인할 수 있다.

Lean 표준 라이브러리의 정의와 정리는 여러 파일에 나뉘어 있다. 사용자가 라이브러리를 추가로 불러오거나 프로젝트를 여러 파일로 나누어 개발할 수도 있다. Lean은 시작할 때 기본적인 정의와 구성이 들어 있는 라이브러리의 {lit}`Init` 폴더 내용을 자동으로 불러온다. 따라서 이 책의 예제 대부분은 별도 설정 없이 실행할 수 있다.

다른 파일을 쓰려면 파일 맨 앞에 {kw}`import` 문을 적어 직접 불러와야 한다. 다음 명령을 살펴보자.

> {kw}`import`{lit}` Bar.Baz.Blah`


이 명령은 {lit}`Bar/Baz/Blah.olean` 파일을 불러온다. 파일 경로는 Lean의 *검색 경로*(search path)를 기준으로 해석된다. 검색 경로를 정하는 방식은 [문서](https://lean-lang.org/documentation/)에서 확인할 수 있다. 기본적으로 표준 라이브러리 디렉터리가 포함되며, 상황에 따라 사용자의 로컬 프로젝트 루트도 포함된다.

파일을 불러오는 데에는 추이성이 있다. {lit}`Foo`를 불러왔는데 {lit}`Foo`가 {lit}`Bar`를 불러온다면, {lit}`Bar`의 내용에도 접근할 수 있으므로 해당 파일을 따로 불러올 필요가 없다.

# 섹션 더 살펴보기
%%%
tag := "more-on-sections"
%%%

Lean은 이론을 구조화하도록 여러 구획 기능을 제공한다. {ref "variables-and-sections"}[변수와 섹션]에서 본 것처럼, {kw}`section`은 이론에서 관련된 요소를 한데 묶는 데 쓰인다. 섹션에서 변수를 선언하면 Lean이 필요에 따라 정리와 정의의 인수로 넣어 준다. 다음 예처럼 {kw}`variable` 명령의 목적은 정리에서 사용할 변수를 선언하는 것이다.

```lean
section
variable (x y : Nat)

def double := x + x

#check double y

#check double (2 * x)

attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm

theorem t1 : double (x + y) = double x + double y := by
  simp [double]

#check t1 y

#check t1 (2 * x)

theorem t2 : double (x * y) = double x * y := by
  simp [double, Nat.add_mul]

end
```

{leanRef}`double`의 정의에서 {leanRef}`x`를 인수로 선언할 필요는 없다. Lean이 이 의존 관계를 알아내 자동으로 넣는다. Lean은 {leanRef}`t1`과 {leanRef}`t2`에 {leanRef}`x`가 나타나는 것도 알아내 그곳에도 자동으로 넣는다. {leanRef}`double`에는 {leanRef}`y`가 인수로 들어가지 _않는다_. 변수는 실제로 사용하는 선언에만 포함된다.

# 이름 공간 더 살펴보기
%%%
tag := "more-on-namespaces"
%%%

Lean에서 식별자는 {lit}`Foo.Bar.baz`처럼 계층적인 _이름_으로 나타낸다. {ref "namespaces"}[이름 공간]에서 Lean이 계층적 이름을 다루는 방법을 살펴보았다. {kw}`namespace`{lit}` Foo` 명령을 쓰면 {kw}`end`{lit}` Foo`가 나타날 때까지 정의와 정리 이름 앞에 {lit}`Foo`가 붙는다. 나중에 {kw}`open`{lit}` Foo` 명령을 쓰면 접두어 {lit}`Foo`로 시작하는 정의와 정리에 임시 *별칭*(alias)이 생긴다.

```lean
namespace Foo
def bar : Nat := 1
end Foo

open Foo

#check bar

#check Foo.bar
```

다음 정의는

```lean
def Foo.bar : Nat := 1
```

매크로로 처리되며 다음과 같이 전개된다.

```lean
namespace Foo
def bar : Nat := 1
end Foo
```

정리와 정의의 이름은 고유해야 하지만 별칭까지 고유할 필요는 없다. 이름 공간을 열면 하나의 식별자가 여러 이름을 가리킬 수 있다. Lean은 타입 정보를 이용해 문맥에서 어느 뜻인지 판단하려 한다. 전체 이름을 주면 언제든 뜻을 명확히 정할 수 있다. 이때 문자열 {lit}`_root_`로 빈 접두어를 명시할 수 있다.

```lean
def String.add (a b : String) : String :=
  a ++ b

def Bool.add (a b : Bool) : Bool :=
  a != b

def add (α β : Type) : Type := Sum α β

open Bool
open String

-- This reference is ambiguous:
-- #check add

#check String.add           -- message: String.add (a b : String) : String

#check Bool.add             -- message: Bool.add (a b : Bool) : Bool

#check _root_.add           -- message: _root_.add (α β : Type) : Type

#check add "hello" "world"  -- message: "hello".add "world" : String

#check add true false       -- message: true.add false : Bool

#check add Nat Nat          -- message: _root_.add Nat Nat : Type
```

{kw}`protected` 키워드를 쓰면 짧은 별칭을 만들지 않는다.

```lean
protected def Foo.bar : Nat := 1

open Foo

/-- error: Unknown identifier `bar` -/
#guard_msgs in
#check bar -- message: error

#check Foo.bar
```

흔한 이름이 오버로딩되는 일을 피하려고 {name}`Nat.rec`나 {name}`Nat.recOn` 같은 이름에 자주 쓴다.

{leanRef}`open` 명령에는 여러 형태가 있다. 다음 명령은

```lean
open Nat (succ zero gcd)

#check zero     -- message: Nat.zero : Nat

#eval gcd 15 6  -- message: 3
```

열거한 식별자에만 별칭을 만든다. 다음 명령은

```lean
open Nat hiding succ gcd

#check zero     -- message: Nat.zero : Nat

/-- error: Unknown identifier `gcd` -/
#guard_msgs in
#eval gcd 15 6  -- message: error

#eval Nat.gcd 15 6  -- message: 3
```

열거한 식별자를 _제외한_ 이름 공간 {lit}`Nat`의 모든 식별자에 별칭을 만든다.

```lean
open Nat renaming mul → times, add → plus

#eval plus (times 2 2) 3  -- message: 7
```

이 명령은 {lean}`Nat.mul`을 {leanRef}`times`로, {lean}`Nat.add`를 {leanRef}`plus`로 참조할 수 있도록 별칭을 만든다.

{kw}`export`로 별칭을 한 이름 공간에서 다른 이름 공간이나 최상위로 내보내면 편리할 때가 있다. 아래 명령은

```lean
export Nat (succ add sub)
```

현재 이름 공간에 {leanRef}`succ`, {leanRef}`add`, {leanRef}`sub`의 별칭을 만든다. 따라서 이 이름 공간을 열 때마다 그 별칭을 사용할 수 있다. 이름 공간 밖에서 이 명령을 사용하면 별칭은 최상위로 내보내진다.

# 속성
%%%
tag := "attributes"
%%%

Lean의 기본 기능은 사용자 입력을 형식적인 식으로 바꾸는 것이다. 커널이 식의 올바름을 확인하고, 이후에 다시 사용할 수 있도록 식을 환경에 저장한다. 일부 명령은 환경에 다른 효과를 주기도 한다. 환경의 대상에 속성을 부여하거나 표기법을 정의하거나, {ref "type-classes"}[타입 클래스] 장에서 설명하듯 타입 클래스의 인스턴스를 선언한다. 이러한 명령 대부분은 현재 파일과 이 파일을 불러오는 모든 파일에서 효과를 유지한다. 그러나 이런 명령은 흔히 {kw}`local` 수식어를 지원한다. 이 수식어를 쓰면 현재 {kw}`section`이나 {leanRef}`namespace`가 닫힐 때까지만, 또는 현재 파일의 끝까지만 효과가 유지된다.

{ref "using-the-simplifier"}[단순화기 사용하기]에서는 정리에 {attr}`[simp]` 속성을 붙이면 단순화기가 해당 정리를 쓸 수 있음을 살펴보았다. 아래 예에서는 리스트의 접두 관계를 정의하고, 이 관계가 반사적임을 증명한 뒤, 해당 정리에 {attr}`[simp]` 속성을 부여한다.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
  ∃ t, l₁ ++ t = l₂

@[simp] theorem List.isPrefix_self (as : List α) : isPrefix as as :=
  ⟨[], by simp⟩

example : isPrefix [1, 2, 3] [1, 2, 3] := by
  simp
```

그러면 단순화기는 {leanRef}`isPrefix [1, 2, 3] [1, 2, 3]`을 {lean}`True`로 재작성하여 증명한다.

정의를 마친 뒤 어느 때든 속성을 부여할 수도 있다.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
 ∃ t, l₁ ++ t = l₂
------
theorem List.isPrefix_self (as : List α) : isPrefix as as :=
  ⟨[], by simp⟩

attribute [simp] List.isPrefix_self
```

지금까지의 경우에는 선언이 있는 파일을 불러오는 모든 파일에서 그 속성이 유지된다. {kw}`local` 수식어를 붙여 그 범위를 제한할 수 있다.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
 ∃ t, l₁ ++ t = l₂
------
section

theorem List.isPrefix_self (as : List α) : isPrefix as as :=
  ⟨[], by simp⟩

attribute [local simp] List.isPrefix_self

example : isPrefix [1, 2, 3] [1, 2, 3] := by
  simp

end

/-- error: `simp` made no progress -/
#guard_msgs in
example : isPrefix [1, 2, 3] [1, 2, 3] := by
  simp
```

:::leanFirst
다른 예로 {kw}`instance` 명령을 써서 {leanRef}`isPrefix` 관계에 표기 {lit}`≤`를 부여할 수 있다. 이 명령은 {ref "type-classes"}[타입 클래스] 장에서 설명하며, 관련 정의에 {attr}`[instance]` 속성을 부여하는 방식으로 동작한다.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
  ∃ t, l₁ ++ t = l₂

instance : LE (List α) where
  le := isPrefix

theorem List.isPrefix_self (as : List α) : as ≤ as :=
  ⟨[], by simp⟩
```

:::

이 부여의 범위도 제한할 수 있다.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
  ∃ t, l₁ ++ t = l₂
------
abbrev instLe : LE (List α) :=
  { le := isPrefix }

section
attribute [local instance] instLe

example (as : List α) : as ≤ as :=
  ⟨[], by simp⟩

end

/--
error: failed to synthesize instance of type class
  LE (List α)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (as : List α) : as ≤ as :=
  ⟨[], by simp⟩
```

아래 {ref "notation"}[표기법]에서 Lean의 표기법 정의 기능도 {kw}`local` 수식어를 지원함을 살펴본다. 그러나 {ref "setting-options"}[옵션 설정하기]에서 살펴볼 옵션 설정은 다르게 동작한다. 옵션은 지역적으로만 설정할 수 있으므로 범위가 언제나 현재 섹션이나 현재 파일로 제한된다.

# 암시적 인수 더 살펴보기
%%%
tag := "more-on-implicit-arguments"
%%%

:::setup

```
variable (α : Type u) (β : α → Type v) (t : {x : α} → β x)
```


{ref "implicit-arguments"}[암시적 인수]에서 보았듯이 Lean이 항 {lean}`t`의 타입을 {lean}`{x : α} → β x`로 표시하면, 중괄호는 {leanRef}`x`가 {lean}`t`의 암시적 인수로 지정되었음을 뜻한다. {lean}`t`를 쓸 때마다 자리표시자, 즉 빈칸을 넣으므로 {lean}`t`는 {lean}`@t _`로 바뀐다. 빈칸이 삽입되지 않게 하려면 {lean}`@t`로 써야 한다.
:::


:::setup
```
def f (x : Nat) {y : Nat} (z : Nat) : Nat := x + y + z
-- Equivalent:
example := f 7
example := @f 7 _
```

암시적 인수는 입력이 끝나기를 기다리지 않고 곧바로 삽입된다. 함수 {lean}`f : (x : Nat) → {y : Nat} → (z : Nat) → Nat`을 정의했다고 하자. 이때 뒤에 다른 인수를 쓰지 않고 {lean}`f 7`이라고 적으면 {lean}`@f 7 _`로 해석한다.
:::

:::setup
```
def f (x : Nat) {{y : Nat}} (z : Nat) : Nat := x + y + z
-- Just f 7
example := f 7
-- These are equivalent:
example := @f 7 _ 3
example := f 7 3
-- Alternative syntax:
def f' (x : Nat) ⦃y : Nat⦄ (z : Nat) : Nat := x + y + z
```

Lean은 뒤이어 명시적 인수가 올 때에만 그 _앞에_ 자리표시자를 넣도록 하는 더 약한 표기도 제공한다. 이중 중괄호로 쓸 수 있으므로 {lean}`f`의 타입을 {lean}`f : (x : Nat) → {{y : Nat}} → (z : Nat) → Nat`로 적는다. 이 표기를 쓰면 {lean}`f 7`은 그대로 해석한다. 반면 {lean}`f 7 3`은 강한 표기를 썼을 때와 마찬가지로 {lean}`@f 7 _ 3`으로 해석한다. 이 표기를 {lit}`⦃y : Nat⦄`로 적을 수도 있다. 여기에 쓰인 유니코드 괄호는 각각 {kbd}`\{{`와 {kbd}`\}}`로 입력한다.
:::


차이를 알아보려면 반사적인 유클리드 관계가 대칭성과 추이성을 모두 갖는다는 다음 예를 살펴보자.

```lean
def reflexive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (a : α), r a a

def symmetric {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b : α}, r a b → r b a

def transitive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b c : α}, r a b → r b c → r a c

def Euclidean {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b c : α}, r a b → r a c → r b c

theorem th1 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : symmetric r :=
  fun {a b : α} =>
  fun (h : r a b) =>
  show r b a from euclr h (reflr _)

theorem th2 {α : Type u} {r : α → α → Prop}
            (symmr : symmetric r) (euclr : Euclidean r)
            : transitive r :=
  fun {a b c : α} =>
  fun (rab : r a b) (rbc : r b c) =>
  euclr (symmr rab) rbc

theorem th3 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : transitive r :=
 th2 (th1 reflr @euclr) @euclr

variable (r : α → α → Prop)
variable (euclr : Euclidean r)

#check euclr
```

결과를 작은 단계로 나눈다. {leanRef}`th1`은 반사적인 유클리드 관계가 대칭적임을 보이고, {leanRef}`th2`는 대칭적인 유클리드 관계가 추이적임을 보인다. 이어서 {leanRef}`th3`이 두 결과를 결합한다. 여기서는 {leanRef}`euclr`의 암시적 인수를 직접 해제해야 한다. 그렇지 않으면 암시적 인수가 너무 많이 삽입되기 때문이다. 약한 암시적 인수를 쓰면 이 문제가 사라진다.

```lean
def reflexive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (a : α), r a a

def symmetric {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {{a b : α}}, r a b → r b a

def transitive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {{a b c : α}}, r a b → r b c → r a c

def Euclidean {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {{a b c : α}}, r a b → r a c → r b c

theorem th1 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : symmetric r :=
  fun {a b : α} =>
  fun (h : r a b) =>
  show r b a from euclr h (reflr _)

theorem th2 {α : Type u} {r : α → α → Prop}
            (symmr : symmetric r) (euclr : Euclidean r)
            : transitive r :=
  fun {a b c : α} =>
  fun (rab : r a b) (rbc : r b c) =>
  euclr (symmr rab) rbc

theorem th3 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : transitive r :=
  th2 (th1 reflr euclr) euclr

variable (r : α → α → Prop)
variable (euclr : Euclidean r)

#check euclr  -- message: euclr : Euclidean r
```

대괄호 {lit}`[`와 {lit}`]`로 나타내는 세 번째 암시적 인수도 있다. {ref "type-classes"}[타입 클래스] 장에서 설명하듯, 이 인수는 타입 클래스에 쓰인다.

# 표기법
%%%
tag := "notation"
%%%

Lean의 식별자에는 문자와 숫자를 쓸 수 있다. 그리스 문자도 쓸 수 있지만, 앞서 본 것처럼 의존 타입 이론에서 특별한 뜻이 있는 ∀, Σ, λ는 제외한다. 아래 첨자도 쓸 수 있다. {kbd}`\_`를 입력한 뒤 원하는 아래 첨자 문자를 입력하면 된다.

Lean의 *파서*(parser)는 확장할 수 있다. 즉, 새 표기법을 정의할 수 있다.

사용자는 기본적인 혼합 위치 표기부터 사용자 정의 정교화기까지 Lean 구문의 모든 단계에 손을 대고 확장할 수 있다. 실제로 기본 제공 구문도 모두 사용자가 이용할 수 있는 것과 같은 기능과 API로 분석하고 처리한다. 이 절에서는 확장할 수 있는 여러 부분을 살펴본다.

프로그래밍 언어에서 새 표기법을 도입할 수 있는 경우는 비교적 드물다. 코드를 이해하기 어렵게 만들 수 있어 나쁘게 보기도 한다. 그러나 형식화에서는 각 분야의 관례와 표기법을 코드에 간결하게 표현하는 데 매우 유용하다. Lean은 기본 표기법을 넘어, 반복되는 코드를 잘 동작하는 매크로로 추려 내고 사용자 정의 도메인 특화 언어(DSL) 전체를 끼워 넣을 수도 있다. 이를 통해 하위 문제를 효율적이고 읽기 쉬운 텍스트로 표현할 수 있으므로 프로그래머와 증명 엔지니어 모두에게 도움이 된다.

## 표기법과 우선순위
%%%
tag := "notations-and-precedence"
%%%

가장 기본적인 구문 확장 명령으로 전위·중위·후위 연산자를 새로 도입하거나 기존 연산자를 오버로딩할 수 있다.

```lean
infixl:65   " + " => HAdd.hAdd  -- left-associative
infix:50    " = " => Eq         -- non-associative
infixr:80   " ^ " => HPow.hPow  -- right-associative
prefix:100  "-"   => Neg.neg
postfix:max "⁻¹"  => Inv.inv
```

먼저 연산자의 종류, 즉 ‘{deftech (key := "fixity")}[*연산자 위치*](fixity)’를 나타내는 명령 이름을 쓴다. 그 뒤 콜론 {lit}`:`과 *구문 분석 우선순위*(parsing precedence)를 적고, 새 토큰이나 기존 토큰을 큰따옴표로 감싸 적는다. 토큰의 공백은 보기 좋게 출력할 때 사용한다. 마지막으로 화살표 {lit}`=>` 뒤에 이 연산자가 변환될 함수를 적는다.

우선순위는 연산자가 인수와 얼마나 강하게 결합하는지를 나타내는 자연수이며, 연산 순서를 정한다. 위 명령을 전개하면 무엇이 되는지 살펴보면 이 뜻이 더 명확해진다.

```lean
notation:65 lhs:65 " + " rhs:66 => HAdd.hAdd lhs rhs
notation:50 lhs:51 " = " rhs:51 => Eq lhs rhs
notation:80 lhs:81 " ^ " rhs:80 => HPow.hPow lhs rhs
notation:100 "-" arg:100 => Neg.neg arg
 -- `max` is a shorthand for precedence 1024:
notation:1024 arg:1024 "⁻¹" => Inv.inv arg
```

:::setup
```
variable {p : Nat} {a b c : α} [Add α] [Pow α α]
```
첫 코드 블록의 명령들은 사실 모두 더 일반적인 {leanRef}`notation` 명령으로 변환하는 명령 _매크로_다. 이런 매크로를 작성하는 방법은 뒤에서 살펴본다. {leanRef}`notation` 명령은 단일 토큰 대신 여러 토큰과, 이름과 우선순위가 있는 항의 자리표시자를 뒤섞어 받는다. {lit}`=>` 오른쪽에서 각 자리표시자를 참조할 수 있으며, 그 자리는 해당 위치에서 구문 분석한 항으로 바뀐다. 우선순위가 {lean}`p`인 자리표시자는 그 위치에서 우선순위가 {lean}`p` 이상인 표기만 받아들인다. {leanRef}`infixl` 표기의 오른쪽 피연산자 우선순위는 그 표기 자체보다 1 크므로, 문자열 {lean}`a + b + c`를 {lean}`a + (b + c)`와 같은 식으로 분석할 수 없다. 한편 {leanRef}`infixr`는 오른쪽 피연산자에 표기 자체의 우선순위를 다시 쓰므로 {lean}`a ^ b ^ c`를 {lean}`a ^ (b ^ c)`로 분석할 수 _있다_. 다음처럼 {leanRef}`notation`으로 중위 표기를 직접 도입했다고 하자.
:::

```lean
def wobble : α → β → γ := sorry
------
notation:65 lhs:65 " ~ " rhs:65 => wobble lhs rhs
```

:::setup
```
variable (a : α) (b : β) (c : γ)
def wobble : α → β → γ := sorry
notation:65 lhs:65 " ~ " rhs:65 => wobble lhs rhs

```

이처럼 우선순위만으로 결합 방향을 정할 수 없으면 Lean의 파서는 기본적으로 오른쪽부터 묶는다. 더 정확히는 문법이 모호할 때 Lean의 파서는 해당 위치에서 _가장 길게 분석하는 규칙_(longest parse)을 따른다. {lean}`a ~ b ~ c`에서 {lit}`a ~`의 오른쪽을 분석할 때 현재 우선순위가 허용하는 한 최대한 길게 분석한다. 따라서 {leanRef}`b` 뒤에서 멈추지 않고 {leanRef}`~ c`까지 분석한다. 그 결과 이 항은 {lean}`a ~ (b ~ c)`와 같다.
:::

앞에서 말했듯이 {leanRef}`notation` 명령으로 토큰과 자리표시자를 자유롭게 섞는 임의의 *혼합 위치 표기*(mixfix)를 정의할 수 있다.

```lean
set_option quotPrecheck false
------
notation:max "(" e ")" => e
notation:10 Γ " ⊢ " e " : " τ => Typing Γ e τ
```

우선순위가 없는 자리표시자의 기본값은 {lit}`0`이다. 즉, 그 자리에는 우선순위와 관계없이 어떤 표기도 올 수 있다. 두 표기법이 겹치면 여기서도 가장 길게 분석하는 규칙을 적용한다.

```lean
notation:65 a " + " b:66 " + " c:66 => a + b - c
#eval 1 + 2 + 3  -- message: 0
```

이항 표기는 연달아 결합하기 전 {leanRef}`1 + 2` 뒤에서 구문 분석이 끝나므로 새 표기법이 우선한다. 가장 길게 분석한 결과를 허용하는 표기가 여럿이면 정교화 단계까지 선택을 미룬다. 이때 타입이 올바른 후보가 정확히 하나가 아니면 정교화에 실패한다.

# 강제 변환
%%%
tag := "coercions"
%%%

Lean에서 자연수의 타입 {lean}`Nat`과 정수의 타입 {lean}`Int`는 서로 다르다. 하지만 자연수를 정수에 매장하는 함수 {lean}`Int.ofNat`가 있으므로, 필요할 때 모든 자연수를 정수로 볼 수 있다. Lean은 이런 종류의 *강제 변환*(coercion)을 감지해 삽입한다. 오버로딩된 연산자 {lit}`↑`를 사용해 강제 변환을 명시적으로 요청할 수도 있다.

```lean
variable (m n : Nat)
variable (i j : Int)

#check i + m      -- message: i + ↑m : Int

#check i + m + j  -- message: i + ↑m + j : Int

#check i + m + n  -- message: i + ↑m + ↑n : Int
```

# 정보 표시하기
%%%
tag := "displaying-information"
%%%

Lean의 현재 상태와 현재 문맥에서 사용할 수 있는 대상이나 정리에 관해 정보를 얻는 방법은 여러 가지다. 가장 일반적인 두 명령 {kw}`#check`와 {kw}`#eval`은 이미 사용해 보았다. {kw}`#check`는 정리나 정의의 모든 인수를 명시적으로 만드는 연산자 {lit}`@`와 함께 쓰는 경우가 많다. 또 {kw}`#print` 명령으로 임의의 식별자에 관한 정보를 얻을 수 있다. 식별자가 정의나 정리를 가리키면 Lean은 기호의 타입과 정의를 출력한다. 상수나 공리라면 그 사실을 표시하고 타입을 보여 준다.

```lean
-- examples with equality
#check Eq

#check @Eq

#check Eq.symm

#check @Eq.symm

#print Eq.symm

-- examples with And
#check And

#check And.intro

#check @And.intro

-- a user-defined function
def foo {α : Type u} (x : α) : α := x

#check foo

#check @foo

#print foo
```

# 옵션 설정하기
%%%
tag := "setting-options"
%%%

Lean에는 사용자가 동작을 제어하도록 설정할 수 있는 내부 변수가 여러 개 있다. 구문은 다음과 같다.


{kw}`set_option`{lit}` <name> <value>`


유용한 옵션의 한 부류는 Lean의 *보기 좋게 출력하는 기능*(pretty printer)이 항을 표시하는 방식을 제어한다. 다음 옵션에는 참이나 거짓을 입력할 수 있다.

```
pp.explicit  : display implicit arguments
pp.universes : display hidden universe parameters
pp.notation  : display output using defined notations
```

예를 들어 다음처럼 설정하면 출력이 훨씬 길어진다.

```lean
set_option pp.explicit true
set_option pp.universes true
set_option pp.notation false

#check 2 + 2 = 4

#reduce (fun x => x + 2) = (fun x => x + 3)

#check (fun x => x + 1) 1
```

{leanCommand}`set_option pp.all true` 명령은 이런 설정을 한꺼번에 적용하고, {leanCommand}`set_option pp.all false`는 이전 값으로 돌린다. 증명의 오류를 찾거나 이해하기 어려운 오류 메시지를 살펴볼 때 상세한 출력을 보면 유용하다. 다만 정보가 너무 많으면 읽기 어려울 수 있으며, 일반적인 작업에는 대개 Lean의 기본 설정으로 충분하다.

:::comment
```
<!--
# Elaboration Hints

When you ask Lean to process an expression like `λ x y z, f (x + y) z`, you are leaving information implicit. For example, the types of `x`, `y`, and `z` have to be inferred from the context, the notation `+` may be overloaded, and there may be implicit arguments to `f` that need to be filled in as well. Moreover, we will see in :numref:`Chapter %s <type_classes>` that some implicit arguments are synthesized by a process known as _type class resolution_. And we have also already seen in the last chapter that some parts of an expression can be constructed by the tactic framework.

Inferring some implicit arguments is straightforward. For example, suppose a function `f` has type `Π {α : Type*}, α → α → α` and Lean is trying to parse the expression `f n`, where `n` can be inferred to have type `nat`. Then it is clear that the implicit argument `α` has to be `nat`. However, some inference problems are _higher order_. For example, the substitution operation for equality, `eq.subst`, has the following type:

.. code-block:: text

    eq.subst : ∀ {α : Sort u} {p : α → Prop} {a b : α},
                 a = b → p a → p b

Now suppose we are given `a b : ℕ` and `h₁ : a = b` and `h₂ : a * b > a`. Then, in the expression `eq.subst h₁ h₂`, `P` could be any of the following:

-  `λ x, x * b > x`
-  `λ x, x * b > a`
-  `λ x, a * b > x`
-  `λ x, a * b > a`

In other words, our intent may be to replace either the first or second `a` in `h₂`, or both, or neither. Similar ambiguities arise in inferring induction predicates, or inferring function arguments. Even second-order unification is known to be undecidable. Lean therefore relies on heuristics to fill in such arguments, and when it fails to guess the right ones, they need to be provided explicitly.

To make matters worse, sometimes definitions need to be unfolded, and sometimes expressions need to be reduced according to the computational rules of the underlying logical framework. Once again, Lean has to rely on heuristics to determine what to unfold or reduce, and when.

There are attributes, however, that can be used to provide hints to the elaborator. One class of attributes determines how eagerly definitions are unfolded: constants can be marked with the attribute `[reducible]`, `[semireducible]`, or `[irreducible]`. Definitions are marked `[semireducible]` by default. A definition with the `[reducible]` attribute is unfolded eagerly; if you think of a definition as serving as an abbreviation, this attribute would be appropriate. The elaborator avoids unfolding definitions with the `[irreducible]` attribute. Theorems are marked `[irreducible]` by default, because typically proofs are not relevant to the elaboration process.

It is worth emphasizing that these attributes are only hints to the elaborator. When checking an elaborated term for correctness, Lean's kernel will unfold whatever definitions it needs to unfold. As with other attributes, the ones above can be assigned with the `local` modifier, so that they are in effect only in the current section or file.

Lean also has a family of attributes that control the elaboration strategy. A definition or theorem can be marked `[elab_with_expected_type]`, `[elab_simple]`. or `[elab_as_eliminator]`. When applied to a definition `f`, these bear on elaboration of an expression `f a b c ...` in which `f` is applied to arguments. With the default attribute, `[elab_with_expected_type]`, the arguments `a`, `b`, `c`, ... are elaborating using information about their expected type, inferred from `f` and the previous arguments. In contrast, with `[elab_simple]`, the arguments are elaborated from left to right without propagating information about their types. The last attribute, `[elab_as_eliminator]`, is commonly used for eliminators like recursors, induction principles, and `eq.subst`. It uses a separate heuristic to infer higher-order parameters. We will consider such operations in more detail in the next chapter.

Once again, these attributes can be assigned and reassigned after an object is defined, and you can use the `local` modifier to limit their scope. Moreover, using the `@` symbol in front of an identifier in an expression instructs the elaborator to use the `[elab_simple]` strategy; the idea is that, when you provide the tricky parameters explicitly, you want the elaborator to weigh that information heavily. In fact, Lean offers an alternative annotation, `@@`, which leaves parameters before the first higher-order parameter implicit. For example, `@@eq.subst` leaves the type of the equation implicit, but makes the context of the substitution explicit.

-->
```
:::

# 라이브러리 사용하기
%%%
tag := "using-the-library"
%%%

Lean을 효과적으로 쓰려면 라이브러리의 정의와 정리를 활용해야 한다. 파일 맨 앞의 {kw}`import` 명령은 다른 파일에서 이미 컴파일한 결과를 불러온다. 불러오기는 추이적이므로 {lit}`Foo`를 불러올 때 {lit}`Foo`가 {lit}`Bar`를 불러온다면 {lit}`Bar`의 정의와 정리도 쓸 수 있다. 그러나 짧은 이름을 쓸 수 있게 해 주는 이름 공간 열기는 전파되지 않는다. 사용할 이름 공간은 파일마다 열어야 한다.

라이브러리에 익숙해져 어떤 정리, 정의, 표기법과 자료를 사용할 수 있는지 알아 두는 것이 중요하다. 아래에서 살펴보겠지만 Lean을 지원하는 편집기 기능도 필요한 것을 찾는 데 도움이 된다. 그래도 라이브러리 내용을 직접 읽어야 할 때가 많다. Lean 표준 라이브러리는 GitHub에서 볼 수 있다.

- [https://github.com/leanprover/lean4/tree/master/src/Init](https://github.com/leanprover/lean4/tree/master/src/Init)

- [https://github.com/leanprover/lean4/tree/master/src/Std](https://github.com/leanprover/lean4/tree/master/src/Std)


GitHub의 브라우저 인터페이스로 이 디렉터리와 파일의 내용을 볼 수 있다. 자기 컴퓨터에 Lean을 설치했다면 {lit}`lean` 폴더에서 라이브러리를 찾아 파일 관리자로 살펴볼 수도 있다. 각 파일 맨 위의 주석에 추가 정보가 있다.

Lean 라이브러리 개발자는 필요한 정리의 이름을 짐작하거나 탭 자동 완성으로 쉽게 찾을 수 있도록 일반적인 명명 지침을 따른다. 자동 완성은 이를 지원하는 Lean 편집기 모드에서 쓸 수 있으며 다음 절에서 다룬다. 식별자는 보통 {lit}`camelCase`, 타입은 {lit}`CamelCase`로 쓴다. 정리는 설명적인 이름을 사용하며 각 구성 요소를 {lit}`_`로 구분한다. 정리 이름은 그 결론을 그대로 설명하는 경우가 많다.

```lean
#check Nat.succ_ne_zero

#check Nat.zero_add

#check Nat.mul_one

#check Nat.le_of_succ_le_succ
```

:::setup
```
open Nat
```

Lean에서는 식별자를 계층적인 이름 공간으로 정리할 수 있다. 예를 들어 이름 공간 {lit}`Nat`에 있는 정리 {lean}`le_of_succ_le_succ`의 전체 이름은 {lean}`Nat.le_of_succ_le_succ`다. {kw}`protected`로 표시되지 않은 이름이라면 명령 {kw}`open`{lit}` Nat`으로 짧은 이름을 쓸 수 있다. {ref "inductive-types"}[귀납적 타입] 장과 {ref "structures-and-records"}[구조체와 레코드] 장에서 살펴보겠지만, Lean에서 구조체와 귀납적 데이터 타입을 정의하면 관련 연산이 만들어진다. 이 연산들은 정의하는 타입과 이름이 같은 이름 공간에 저장된다. 예를 들어 곱 타입에는 다음 연산이 있다.
:::

```lean
#check @Prod.mk

#check @Prod.fst

#check @Prod.snd

#check @Prod.rec
```

첫 번째는 쌍을 구성한다. 다음의 {leanRef}`Prod.fst`와 {leanRef}`Prod.snd`는 두 성분을 각각 사영한다. 마지막 {leanRef}`Prod.rec`는 두 성분에 대한 함수로부터 곱 타입 위의 함수를 정의하는 또 다른 방법을 제공한다. {leanRef}`Prod.rec` 같은 이름은 _보호된_ 이름이다. 따라서 이름 공간 {lit}`Prod`가 열려 있어도 전체 이름을 써야 한다.

명제와 타입의 대응에 따르면 논리 연산자도 귀납적 타입의 사례이므로, 이들에도 점 표기법을 쓰는 경우가 많다.

```lean
#check @And.intro

#check @And.casesOn

#check @And.left

#check @And.right

#check @Or.inl

#check @Or.inr

#check @Or.elim

#check @Exists.intro

#check @Exists.elim

#check @Eq.refl

#check @Eq.subst
```

# 자동 바인딩 암시적 인수
%%%
tag := "auto-bound-implicit-arguments"
%%%

:::leanFirst
앞 절에서는 암시적 인수로 함수를 더 편하게 사용할 수 있음을 보았다. 하지만 {leanRef}`compose` 같은 함수는 여전히 정의가 길다. 유니버스 다형적인 {leanRef}`compose`는 앞서 정의한 것보다 더 길다.

```lean
universe u v w

def compose {α : Type u} {β : Type v} {γ : Type w}
    (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
```
:::

:::leanFirst
{leanRef}`compose`를 정의할 때 유니버스 매개변수를 명시하면 {kw}`universe` 명령을 생략할 수 있다.

```lean
def compose.{u, v, w}
    {α : Type u} {β : Type v} {γ : Type w}
    (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
```
:::

::::leanFirst
Lean 4는 *자동 바인딩 암시적 인수*(auto bound implicit arguments)라는 새 기능을 지원한다. 이 기능을 사용하면 {leanRef}`compose` 같은 함수를 더 편하게 작성할 수 있다. Lean이 선언의 머리부를 처리할 때 바인딩되지 않은 식별자를 암시적 인수로 자동으로 추가한다. 이를 사용하면 {leanRef}`compose`를 다음과 같이 적을 수 있다.

:::TODO

Update and check details

:::

```lean
def compose (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)

#check @compose -- message: @compose : {β : Sort u_1} → {γ : Sort u_2} → {α : Sort u_3} → (β → γ) → (α → β) → α → γ
```

Lean은 {leanRef}`Type` 대신 {lean}`Sort`를 사용한 더 일반적인 타입을 추론했다.
::::

우리는 Lean을 구현할 때 이 기능을 즐겨 쓰지만, 불편하게 느끼는 사용자도 있을 수 있다. {leanCommand}`set_option autoImplicit false` 명령으로 해제할 수 있다.

```lean
set_option autoImplicit false

/--
error: Unknown identifier `β`

Note: It is not possible to treat `β` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `γ`

Note: It is not possible to treat `γ` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `β`

Note: It is not possible to treat `β` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `α`

Note: It is not possible to treat `α` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
---
error: Unknown identifier `γ`

Note: It is not possible to treat `γ` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
-/
#guard_msgs in
def compose (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
```

# 암시적 람다
%%%
tag := "implicit-lambdas"
%%%

:::TODO
Update this text after archaeology
:::

:::leanFirst
식의 기대 타입이 암시적 인수를 기다리는 함수라면 정교화기가 그에 해당하는 *암시적 람다*(implicit lambda)를 자동으로 도입한다. 예를 들어 {leanRef}`pure`의 타입에서는 첫 인수가 암시적 타입 {leanRef}`α`다. 반면 {leanRef}`ReaderT.pure`의 첫 인수는 *리더 모나드*(Reader monad)의 문맥 타입 {leanRef}`ρ`다. 식을 자동으로 {kw}`fun`{lit}` {α} => ...`로 감싸면 정교화기가 본문에서 암시적 인수를 올바르게 채울 수 있다.

```lean
variable (ρ : Type) (m : Type → Type) [Monad m]
------
instance : Monad (ReaderT ρ m) where
  pure := ReaderT.pure
  bind := ReaderT.bind
```
:::

암시적 람다 기능을 끄려면 {lit}`@`를 사용하거나 바인더를 {lit}`{}` 또는 {lit}`[]`로 표시한 람다 식을 쓰면 된다. 다음 예를 살펴보자.

```lean
set_option linter.unusedVariables false
namespace Ex2
------
def id1 : {α : Type} → α → α :=
  fun x => x

def listId : List ({α : Type} → α → α) :=
  (fun x => x) :: []

-- In this example, implicit lambda introduction has been disabled because
-- we use `@` before {kw}`fun`
def id2 : {α : Type} → α → α :=
  @fun α (x : α) => id1 x

def id3 : {α : Type} → α → α :=
  @fun α x => id1 x

def id4 : {α : Type} → α → α :=
  fun x => id1 x

-- In this example, implicit lambda introduction has been disabled
-- because we used the binder annotation `{...}`
def id5 : {α : Type} → α → α :=
  fun {α} x => id1 x
------
end Ex2
```

# 간단한 함수를 위한 편의 표기
%%%
tag := "sugar-for-simple-functions"
%%%

Lean에서는 {kw}`fun` 대신 이름 없는 자리표시자로 간단한 함수를 적을 수 있다. 항의 일부로 {lit}`·`가 나오면, 그 위치를 감싼 가장 가까운 소괄호 부분이 {lit}`·`를 인수로 받는 함수가 된다. 소괄호 안에 자리표시자가 여러 개 있고 그 사이에 추가 소괄호가 없다면 왼쪽부터 차례로 인수가 된다. 다음 예를 보자.

```lean
namespace Ex3
------
#check (· + 1) -- message: fun x => x + 1 : Nat → Nat

#check (2 - ·) -- message: fun x => 2 - x : Nat → Nat

#eval [1, 2, 3, 4, 5].foldl (· * ·) 1 -- message: 120

def f (x y z : Nat) :=
  x + y + z

#check (f · 1 ·) -- message: fun x1 x2 => f x1 1 x2 : Nat → Nat → Nat

#eval [(1, 2), (3, 4), (5, 6)].map (·.1) -- message: [1, 3, 5]
------
end Ex3
```

소괄호가 중첩되면 새 함수가 도입된다. 다음 예제에서는 서로 다른 람다 식이 두 개 생긴다.

```lean
#check (Prod.mk · (· + 1)) -- message: fun x => (x, fun x => x + 1) : ?m.2 → ?m.2 × (Nat → Nat)
```

# 이름 있는 인수
%%%
tag := "named-arguments"
%%%

*이름 있는 인수*(named argument)를 사용하면 매개변수 목록의 위치 대신 매개변수 이름으로 인수를 지정할 수 있다. 매개변수의 순서는 기억나지 않아도 이름을 알면 어느 순서로든 인수를 줄 수 있다. Lean이 암시적 매개변수를 추론하지 못할 때 그 값을 제공할 수도 있다. 인수가 각각 무엇을 나타내는지 명확히 해 코드를 더 읽기 쉽게 만들 수도 있다.

```lean
def sum (xs : List Nat) :=
  xs.foldl (init := 0) (·+·)

#eval sum [1, 2, 3, 4]
-- 10

example {a b : Nat} {p : Nat → Nat → Nat → Prop}
    (h₁ : p a b b) (h₂ : b = a) :
    p a a b :=
  Eq.subst (motive := fun x => p a x b) h₂ h₁
```

다음 예제에서는 이름 있는 인수와 기본 인수가 함께 동작하는 방식을 살펴본다.

```lean
def f (x : Nat) (y : Nat := 1) (w : Nat := 2) (z : Nat) :=
  x + y + w - z

example (x z : Nat) : f (z := z) x = x + 1 + 2 - z := rfl

example (x z : Nat) : f x (z := z) = x + 1 + 2 - z := rfl

example (x y : Nat) : f x y = fun z => x + y + 2 - z := rfl

example : f = (fun x z => x + 1 + 2 - z) := rfl

example (x : Nat) : f x = fun z => x + 1 + 2 - z := rfl

example (y : Nat) : f (y := 5) = fun x z => x + 5 + 2 - z := rfl

def g {α} [Add α] (a : α) (b? : Option α := none) (c : α) : α :=
  match b? with
  | none   => a + c
  | some b => a + b + c

variable {α} [Add α]

example : g = fun (a c : α) => a + c := rfl

example (x : α) : g (c := x) = fun (a : α) => a + x := rfl

example (x : α) : g (b? := some x) = fun (a c : α) => a + x + c := rfl

example (x : α) : g x = fun (c : α) => x + c := rfl

example (x y : α) : g x y = fun (c : α) => x + y + c := rfl
```

{lit}`..`는 빠진 명시적 인수 자리를 {lit}`_`로 채운다. 이름 있는 인수와 함께 사용하면 패턴을 작성할 때 유용하다. 다음 예를 보자.

```lean
inductive Term where
  | var    (name : String)
  | num    (val : Nat)
  | app    (fn : Term) (arg : Term)
  | lambda (name : String) (type : Term) (body : Term)

def getBinderName : Term → Option String
  | Term.lambda (name := n) .. => some n
  | _ => none

def getBinderType : Term → Option Term
  | Term.lambda (type := t) .. => some t
  | _ => none
```

Lean이 명시적 인수를 자동으로 추론할 수 있어 연속해서 {lit}`_`를 적지 않아도 될 때도 이 생략 표기가 유용하다.

```lean
example (f : Nat → Nat) (a b c : Nat) : f (a + b + c) = f (a + (b + c)) :=
  congrArg f (Nat.add_assoc ..)
```
