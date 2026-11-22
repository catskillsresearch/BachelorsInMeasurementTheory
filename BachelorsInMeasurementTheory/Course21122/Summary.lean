module

public import Mathlib.Data.Rat.Defs
public import BachelorsInMeasurementTheory.Course21122.TaylorError
import BachelorsInMeasurementTheory.Course21122.TaylorEstimate

@[expose] public section

namespace Course21122Taylor

/-- Term-by-term values used in the degree-9 estimate at \(1/2\). -/
theorem summary_terms :
    (1 / 2 : ℝ) ^ 3 / 3 = 1 / 24 ∧
    (1 / 2 : ℝ) ^ 5 / 5 = 1 / 160 ∧
    5 * (1 / 2 : ℝ) ^ 7 / 42 = 5 / 5376 ∧
    5 * (1 / 2 : ℝ) ^ 9 / 54 = 5 / 27648 :=
  ⟨term1_eq, term2_eq, term3_eq, term4_eq⟩

#check summary_terms

/-- Exact rational value of the degree-9 truncation. -/
theorem summary_exact : T9 (1 / 2) = 34997 / 967680 :=
  T9_half_exact

#check summary_exact

/-- The truncation rounds to four decimals as \(0.0362\). -/
theorem summary_rounding :
    (3615 : ℝ) / 100000 < T9 (1 / 2) ∧ T9 (1 / 2) < 3625 / 100000 :=
  T9_half_rounds_to_0_0362

#check summary_rounding

/-- Remainder bound used for the four-decimal claim. -/
theorem summary_error : truncation_error = 101 / 2703360 ∧ truncation_error < 1 / 10000 :=
  ⟨truncation_error_eq, truncation_error_lt⟩

#check summary_error

end Course21122Taylor
