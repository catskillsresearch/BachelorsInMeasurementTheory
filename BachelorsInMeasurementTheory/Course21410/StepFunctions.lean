module

public import Mathlib.Basic.Real.Basic
public import BachelorsInMeasurementTheory.Course21410.StoneSpace
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Course21410

variable {B : Type*} [BooleanAlgebra B]

open scoped Classical

/-- Indicator of a basic clopen, as a function on the Stone space. -/
noncomputable def stoneIndicator (a : B) : Stone B → ℝ :=
  fun U => if a ∈ U.1 then (1 : ℝ) else 0

#check stoneIndicator

/-- Pointwise nonnegative cone on functions on the Stone space. -/
def NonnegCone : Set (Stone B → ℝ) :=
  {f | ∀ U, 0 ≤ f U}

#check NonnegCone

/-- Preference difference \(\mathbf{1}_{\widehat{b}} - \mathbf{1}_{\widehat{a}}\). -/
noncomputable def preferenceDiff (a b : B) : Stone B → ℝ :=
  stoneIndicator b - stoneIndicator a

#check preferenceDiff

theorem stoneIndicator_nonneg (a : B) : stoneIndicator a ∈ NonnegCone := by
  intro U
  dsimp [stoneIndicator]
  split_ifs <;> norm_num

#check stoneIndicator_nonneg

theorem preferenceDiff_apply (a b : B) (U : Stone B) :
    preferenceDiff a b U = stoneIndicator b U - stoneIndicator a U :=
  rfl

#check preferenceDiff_apply

end Course21410
