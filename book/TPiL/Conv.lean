-- 이 장의 제목과 본문을 한국어로 번역했다.
import VersoManual
import TPiL.Examples

open Verso.Genre
open Verso.Genre.Manual hiding tactic
open TPiL

#doc (Manual) "변환 택틱 모드" =>
%%%
tag := "conv"
file := "The-Conversion-Tactic-Mode"
%%%

택틱 블록에서 키워드 {tactic}`conv`를 사용해 *변환 모드*(conversion mode)로 들어갈 수 있다. 이 모드에서는 가정과 목표 안의 원하는 위치로 이동해 재작성이나 단순화를 적용할 수 있다. 함수 추상화와 의존 화살표의 내부로도 들어갈 수 있다.

# 기본 탐색과 재작성
%%%
tag := "basic-navigation-and-rewriting"
%%%

:::leanFirst
먼저 {leanRef}`(a b c : Nat) : a * (b * c) = a * (c * b)`를 증명해 보자. (이 장의 예들은 다른 택틱으로도 곧바로 해결할 수 있으므로 설명을 위해 단순하게 만든 것이다.) 우선 택틱 모드에서 {leanRef}`rw [Nat.mul_comm]`을 바로 시도할 수 있다. 그러나 이 택틱은 항에 나타나는 맨 첫 곱셈에 교환법칙을 적용해 목표를 {leanRef}`b * c * a = a * (c * b)`로 바꾼다. 이를 해결하는 방법은 여러 가지다. 그중 한 가지는 변환 모드로 들어가 바꿀 부분을 더 정확하게 지정하는 것이다. 다음 코드 블록은 각 줄을 실행한 뒤의 목표를 보여 준다.

```lean (showProofStates := "oops conv1 conv2 conv3 conv4")
#guard_msgs (drop all) in
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  rw [Nat.mul_comm]
  -- ^ PROOF_STATE: oops

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
--  ^ PROOF_STATE: conv1
    lhs
--  ^ PROOF_STATE: conv2
    congr
--  ^ PROOF_STATE: conv3
    rfl
--  ^ PROOF_STATE: conv4
    rw [Nat.mul_comm]
```

:::

위 코드에는 다음 세 탐색 명령이 나온다.

- {leanRef}`lhs`는 관계식의 왼쪽으로 이동한다. 여기서 관계식은 등식이다. 오른쪽으로 이동하는 {tactic}`rhs`도 있다.
- {leanRef}`congr`는 현재 식에서 적용되는 함수의 인수 중 의존적이지 않고 명시적인 인수마다 목표를 하나씩 만든다. 이 예에서 적용되는 함수는 곱셈이다.
- {leanRef}`rfl`은 반사성을 이용해 목표를 닫는다.

원하는 목표에 도달하면 일반 택틱 모드에서처럼 {leanRef}`rw`를 사용할 수 있다.

:::leanFirst
변환 모드를 쓰는 또 다른 주요 이유는 바인더 안쪽에서 재작성하기 위해서다. {leanRef}`(fun x : Nat => 0 + x) = (fun x => x)`를 증명한다고 하자. 우선 택틱 모드에서 {leanRef}`rw [Nat.zero_add]`를 바로 시도할 수 있다. 하지만 다음과 같은 오류가 발생한다.

```
error: tactic 'rewrite' failed, did not find instance of the pattern
       in the target expression
  0 + ?n
⊢ (fun x => 0 + x) = fun x => x
```

다음과 같이 해결할 수 있다.

```lean
example : (fun x : Nat => 0 + x) = (fun x => x) :=  by
  conv =>
    lhs
    intro x
    rw [Nat.zero_add]
```
:::

여기서 {leanRef}`intro x`는 {kw}`fun` 바인더 안으로 들어가는 탐색 명령이다. 이 예는 설명을 위해 단순하게 만든 것이므로, 다음처럼 증명할 수도 있다.

```lean
example : (fun x : Nat => 0 + x) = (fun x => x) := by
  funext x; rw [Nat.zero_add]
```

더 짧게는 다음과 같다.

```lean
example : (fun x : Nat => 0 + x) = (fun x => x) := by
  simp
```

{leanRef}`conv`에서 {kw}`conv at`{lit}` h`를 쓰면 지역 문맥의 가정 {lit}`h`를 재작성할 수도 있다.

# 패턴 매칭
%%%
tag := "pattern-matching-conv"
%%%

위 명령으로 원하는 위치까지 이동하는 일이 번거로울 수 있다. 다음처럼 패턴 매칭으로 지름길을 쓸 수 있다.

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in b * c =>
    rw [Nat.mul_comm]
```

이는 다음 구문의 구문 설탕이다.

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    pattern b * c
    rw [Nat.mul_comm]
```

와일드카드도 사용할 수 있다.

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in _ * c => rw [Nat.mul_comm]
```

# 변환 택틱의 구조
%%%
tag := "structuring-conversion-tactics"
%%%

{leanRef}`conv` 모드에서도 중괄호와 {lit}`.`으로 택틱을 구조화할 수 있다.

```lean
example (a b c : Nat) : (0 + a) * (b * c) = a * (c * b) := by
  conv =>
    lhs
    congr
    . rw [Nat.zero_add]
    . rw [Nat.mul_comm]
```

# 변환 모드의 다른 택틱
%%%
tag := "other-tactics-inside-conversion-mode"
%%%

- :::leanFirst
  {leanRef}`arg`{lit}` i`는 함수 적용에서 의존적이지 않은 명시적 인수 가운데 {lit}`i`번째 인수로 들어간다.

  ```lean (showProofStates := "arg2 arg3")
  example (a b c : Nat) : a * (b * c) = a * (c * b) := by
    conv =>
    -- ^ PROOF_STATE: arg1
      lhs
    -- ^ PROOF_STATE: arg2
      arg 2
    -- ^ PROOF_STATE: arg3
      rw [Nat.mul_comm]
  ```
  :::

- {tactic}`args`는 {leanRef}`congr`의 다른 이름이다.

-   {leanRef}`simp`는 단순화기를 현재 목표에 적용한다. 일반 택틱 모드와 같은 옵션을 지원한다.

    ```lean
    def f (x : Nat) :=
      if x > 0 then x + 1 else x + 2

    example (g : Nat → Nat)
        (h₁ : g x = x + 1) (h₂ : x > 0) :
        g x = f x := by
      conv =>
        rhs
        simp [f, h₂]
      exact h₁
    ```

- {kw}`enter`{lit}` [1, x, 2, y]`는 주어진 인수에 따라 {leanRef}`arg`와 {leanRef}`intro`를 차례로 실행한다.

- {tactic}`done`은 해결하지 않은 목표가 있으면 실패한다.

- {tactic}`trace_state`는 현재 택틱 상태를 표시한다.

- {tactic}`whnf`는 항을 *약한 머리 정규형*(weak head normal form)으로 바꾼다.

- {kw}`tactic`{lit}` => <tactic sequence>`는 일반 택틱 모드로 돌아간다. {leanRef}`conv` 모드에서 지원하지 않는 목표를 해결하거나, 직접 정의한 합동성 및 외연성 보조정리를 적용할 때 유용하다.

  ```lean (showProofStates := "convTac1 convTac2 convTac4")
  example (g : Nat → Nat → Nat)
          (h₁ : ∀ x, x ≠ 0 → g x x = 1)
          (h₂ : x ≠ 0)
          : g x x + x = 1 + x := by
    conv =>
      lhs
  --  ^    PROOF_STATE: convTac1
      arg 1
  --  ^    PROOF_STATE: convTac2
      rw [h₁]
      . skip
      . tactic =>
    --  ^    PROOF_STATE: convTac4
         exact h₂
  ```

- {kw}`apply`{lit}` <term>`은 {kw}`tactic`{lit}` => apply <term>`의 구문 설탕이다.

  ```lean
  example (g : Nat → Nat → Nat)
          (h₁ : ∀ x, x ≠ 0 → g x x = 1)
          (h₂ : x ≠ 0)
          : g x x + x = 1 + x := by
    conv =>
      lhs
      arg 1
      rw [h₁]
      . skip
      . apply h₂
  ```
