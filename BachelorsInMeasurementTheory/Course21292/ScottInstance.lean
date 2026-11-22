module

public import BachelorsInMeasurementTheory.Course21292.LinearProgram
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open scoped BigOperators

namespace Course21292

namespace LPDuality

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

/-- Concrete Scott-type \(3\times 3\) program. -/
def scottInstance : LinearProgram 3 3 where
  A := A_inst
  b := b_inst
  c := c_inst

#check scottInstance

end LPDuality

end Course21292
