module

public import BachelorsInMeasurementTheory.Course21241.Space
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace Course21241

def v : V := fun i => if i = 0 then -1 else 1

#check v

lemma v_zero : v 0 = -1 := rfl

#check v_zero
lemma v_one  : v 1 = 1  := rfl

#check v_one
lemma v_two  : v 2 = 1  := rfl

#check v_two

theorem v_coords : v 0 = -1 ∧ v 1 = 1 ∧ v 2 = 1 :=
  ⟨v_zero, v_one, v_two⟩

#check v_coords

theorem v_zero_neg : v 0 < 0 := by
  rw [v_zero]
  norm_num

#check v_zero_neg

theorem v_not_mem_C : v ∉ C := by
  intro hc
  have h0 : 0 ≤ v 0 := hc 0
  rw [v_zero] at h0
  norm_num at h0

#check v_not_mem_C

end Course21241
