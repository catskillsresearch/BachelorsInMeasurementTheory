module

public import BachelorsInMeasurementTheory.Course21292.ScottInstance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open scoped BigOperators

namespace Course21292

namespace LPDuality

/-- Dual objective \(3y_1 + 3y_2 + y_3\). -/
def dualObjective (y : Fin 3 → ℚ) : ℚ :=
  dot b_inst y

#check dualObjective

/-- Dual constraints \(A^\top y \le c\), \(y \ge 0\). -/
def DualFeasible (y : Fin 3 → ℚ) : Prop :=
  NonNeg y ∧ ∀ j, matTransposeMulVec A_inst y j ≤ c_inst j

#check DualFeasible

theorem dual_constraint_0 (y : Fin 3 → ℚ) :
    matTransposeMulVec A_inst y 0 = 2 * y 0 + y 1 := by
  dsimp [matTransposeMulVec, A_inst]
  rw [Fin.sum_univ_three]
  ring

#check dual_constraint_0

theorem dual_constraint_1 (y : Fin 3 → ℚ) :
    matTransposeMulVec A_inst y 1 = y 0 + 2 * y 1 := by
  dsimp [matTransposeMulVec, A_inst]
  rw [Fin.sum_univ_three]
  ring

#check dual_constraint_1

theorem dual_constraint_2 (y : Fin 3 → ℚ) :
    matTransposeMulVec A_inst y 2 = y 2 := by
  dsimp [matTransposeMulVec, A_inst]
  rw [Fin.sum_univ_three]
  ring

#check dual_constraint_2

end LPDuality

end Course21292
