module

public import BachelorsInMeasurementTheory.Course21122.TaylorExpansion
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace Course21122Taylor

/-! ### Estimation at $x = 1/2$

Start from `T9_simplified`, evaluate each summand, then combine. -/

/-- Specialize the integrated expansion at $x = 1/2$. -/
theorem T9_at_half :
    T9 (1 / 2) =
      (1 / 2 ) ^ 3 / 3 - (1 / 2) ^ 5 / 5 + 5 * (1 / 2) ^ 7 / 42 -
        5 * (1 / 2) ^ 9 / 54 :=
  T9_simplified (1 / 2)

#check T9_at_half

/-- First summand of `T9_simplified` at $1/2$: $(1/2)^3/3 = 1/24$. -/

theorem term1_eq : (1 / 2 : ℝ) ^ 3 / 3 = 1 / 24 := by norm_num

#check term1_eq

/-- Second summand: $(1/2)^5/5 = 1/160$. -/
theorem term2_eq : (1 / 2 : ℝ) ^ 5 / 5 = 1 / 160 := by norm_num

#check term2_eq

/-- Third summand: $5(1/2)^7/42 = 5/5376$. -/
theorem term3_eq : 5 * (1 / 2 : ℝ) ^ 7 / 42 = 5 / 5376 := by norm_num

#check term3_eq

/-- Fourth summand: $5(1/2)^9/54 = 5/27648$. -/
theorem term4_eq : 5 * (1 / 2 : ℝ) ^ 9 / 54 = 5 / 27648 := by norm_num

#check term4_eq

/-- $T_9(1/2)$ as the sum of the four evaluated summands from `T9_simplified`. -/
theorem T9_half_eq :
    T9 (1 / 2) = (1) / 24 - 1 / 160 + 5 / 5376 - 5 / 27648 := by
  rw [T9_at_half, term1_eq, term2_eq, term3_eq, term4_eq]

#check T9_half_eq

/-- Combining those four fractions over a common denominator. -/
theorem T9_half_combined :
    (1 : ℝ) / 24 - 1 / 160 + 5 / 5376 - 5 / 27648 = 34997 / 967680 := by
  norm_num

#check T9_half_combined

/-- Exact single-fraction value of $T_9(1/2)$. -/
theorem T9_half_exact : T9 (1 / 2) = 34997 / 967680 := by
  rw [T9_half_eq, T9_half_combined]

#check T9_half_exact

/-- $T_9(1/2)$ lies strictly between $0.03615$ and $0.03625$. -/
theorem T9_half_rounds_to_0_0362 :
    (3615) / 100000 < T9 (1 / 2) ∧ T9 (1 / 2) < 3625 / 100000 := by
  rw [T9_half_eq]
  norm_num

#check T9_half_rounds_to_0_0362

/-- Explicit distance to $0.0362$ is less than $0.00005$. -/
theorem T9_half_close_to_0_0362 :
    T9 (1 / 2) - 362 / 10000 < 5 / 100000 ∧
    362 / 10000 - T9 (1 / 2) < 5 / 100000 := by
  rw [T9_half_eq]
  norm_num

#check T9_half_close_to_0_0362

#eval ((1 / 24 : Float))
#eval -((1 / 160 : Float))
#eval ((5 / 5376 : Float))
#eval -((5 / 27648 : Float))
#eval (((1 : Float) / 24 - 1 / 160 + 5 / 5376 - 5 / 27648))

end Course21122Taylor
