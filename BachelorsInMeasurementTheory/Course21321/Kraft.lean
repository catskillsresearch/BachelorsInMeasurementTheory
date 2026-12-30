module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import BachelorsInMeasurementTheory.Course21321.ScottPair
import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Basic
import BachelorsInMeasurementTheory.Course21321.Theorem11
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Course21321

noncomputable section

/-- Four vectors in `ℝ⁵` with unit-weight sum zero, used as a cancellation
witness. They are not the difference vectors of the Kraft–Pratt–Seidenberg
(1959) example: `y4` has a coordinate `-2`, and the four published vectors
`(1,-1,1,-1,-1)`, `(-1,1,0,1,-1)`, `(0,1,-1,-1,1)`, `(0,-1,0,1,1)` are
different. -/
def y1 : Fin 5 → ℝ := ![-1, -1, 1, 1, 0]

#check y1
def y2 : Fin 5 → ℝ := ![-1, 1, -1, 0, 1]

#check y2
def y3 : Fin 5 → ℝ := ![1, -1, -1, 1, 0]

#check y3
def y4 : Fin 5 → ℝ := ![1, 1, 1, -2, -1]

#check y4

theorem kraft_sum_zero : y1 + y2 + y3 + y4 = 0 := by
  ext i
  fin_cases i <;> norm_num [y1, y2, y3, y4]

#check kraft_sum_zero

/-- A concrete Scott pair — an inhabitant, like a particular monoid, not a
new typeclass. -/
def KraftPair : ScottPair ℝ (Fin 5 → ℝ) where
  X := ∅
  Y := {y1, y2, y3, y4}

#check KraftPair

lemma kraftY_sum : ∑ y ∈ KraftPair.Y, y = y1 + y2 + y3 + y4 := by
  ext i
  rw [Finset.sum_apply]
  simp [KraftPair]
  fin_cases i <;> norm_num [y1, y2, y3, y4]

#check kraftY_sum

/-- Unit weights on the four Kraft vectors are a `CancellationWitness`. -/
instance : CancellationWitness KraftPair where
  c := fun _ => 0
  d := fun _ => 1
  c_nonneg := fun _ _ => le_rfl
  d_nonneg := fun _ _ => zero_le_one
  d_mass := by
    change (0 : ℝ) < ∑ y ∈ ({y1, y2, y3, y4} : Finset (Fin 5 → ℝ)), (1 : ℝ)
    simp
  sum_zero := by
    simp [one_smul, KraftPair]
    exact kraftY_sum.trans kraft_sum_zero

/-- A cancellation witness rules out a separating functional. -/
theorem not_separable_of_cancellationWitness
    {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (P : ScottPair ℝ V) [w : CancellationWitness P] : ¬ Separable P := by
  intro h
  have inst : NoCancellation P := NoCancellation.of_separable (P := P)
  exact inst.no_cancel w.c w.d w.c_nonneg w.d_nonneg w.d_mass w.sum_zero

#check not_separable_of_cancellationWitness

theorem KraftPair.not_separable : ¬ Separable KraftPair :=
  not_separable_of_cancellationWitness KraftPair

#check KraftPair.not_separable

end

end Course21321
