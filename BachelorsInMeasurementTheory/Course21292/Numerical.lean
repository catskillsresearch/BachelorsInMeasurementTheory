module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

open scoped BigOperators

namespace Course21292Numerical

namespace LPDualityCalculations

-- 1. Definitions of Vector/Matrix Operations
def dot {n : ℕ} (u v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, u i * v i

#check dot

def matMulVec {m n : ℕ} (A : Fin m → Fin n → ℚ) (x : Fin n → ℚ) : Fin m → ℚ :=
  fun i => dot (A i) x

#check matMulVec

def matTransposeMulVec {m n : ℕ} (A : Fin m → Fin n → ℚ) (y : Fin m → ℚ) : Fin n → ℚ :=
  fun j => ∑ i : Fin m, y i * A i j

#check matTransposeMulVec

-- Definition of the Slack Vectors
def primalSlack (A : Fin 3 → Fin 3 → ℚ) (b : Fin 3 → ℚ) (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => matMulVec A x i - b i

#check primalSlack

def dualSlack (A : Fin 3 → Fin 3 → ℚ) (c : Fin 3 → ℚ) (y : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun j => c j - matTransposeMulVec A y j

#check dualSlack

-- 2. Instance Data
def A_inst : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

#check A_inst

def b_inst : Fin 3 → ℚ
  | 0 => 3 | 1 => 3 | 2 => 1

#check b_inst

def c_inst : Fin 3 → ℚ
  | 0 => 1 | 1 => 1 | 2 => 2

#check c_inst

def x_star : Fin 3 → ℚ
  | 0 => 1 | 1 => 1 | 2 => 1

#check x_star

def y_star : Fin 3 → ℚ
  | 0 => 1/3 | 1 => 1/3 | 2 => 2

#check y_star

/-!
### 3. Formal Proofs of the Four Numerical Calculations
-/

-- (1) Primal Cost = 4
theorem primal_cost_eq_four : dot c_inst x_star = 4 := by
  dsimp [dot, c_inst, x_star]
  rw [Fin.sum_univ_three]
  norm_num

#check primal_cost_eq_four

-- (2) Dual Cost = 4
theorem dual_cost_eq_four : dot b_inst y_star = 4 := by
  dsimp [dot, b_inst, y_star]
  rw [Fin.sum_univ_three]
  norm_num

#check dual_cost_eq_four

-- (3) Primal Slack Vector = 0
theorem primal_slack_is_zero : primalSlack A_inst b_inst x_star = 0 := by
  ext i
  fin_cases i <;> {
    dsimp [primalSlack, matMulVec, dot, A_inst, b_inst, x_star]
    rw [Fin.sum_univ_three]
    norm_num
  }

#check primal_slack_is_zero

-- (4) Dual Slack Vector = 0
theorem dual_slack_is_zero : dualSlack A_inst c_inst y_star = 0 := by
  ext j
  fin_cases j <;> {
    dsimp [dualSlack, matTransposeMulVec, A_inst, c_inst, y_star]
    rw [Fin.sum_univ_three]
    norm_num
  }

#check dual_slack_is_zero

-- Summary: Exact Complementary Slackness & Zero Duality Gap
theorem complementary_slackness_and_optimality :
    dot c_inst x_star = dot b_inst y_star ∧
    primalSlack A_inst b_inst x_star = 0 ∧
    dualSlack A_inst c_inst y_star = 0 := by
  refine ⟨by rw [primal_cost_eq_four, dual_cost_eq_four],
          primal_slack_is_zero,
          dual_slack_is_zero⟩

#check complementary_slackness_and_optimality

end LPDualityCalculations

end Course21292Numerical
