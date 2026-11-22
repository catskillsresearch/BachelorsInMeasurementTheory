module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import BachelorsInMeasurementTheory.Course21241.PrimalBasis
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

open BigOperators Matrix

namespace Course21241

/-- Standard Euclidean inner product on V. -/
def dot (u v : V) : ℝ := u ⬝ᵥ v

#check dot

lemma dot_comm (u v : V) : dot u v = dot v u :=
  dotProduct_comm u v

#check dot_comm

lemma dot_e (u : V) (i : Fin 3) : dot u (e i) = u i := by
  simp [dot, e, dotProduct_single]

#check dot_e

/-- Riesz map from V to V*. -/
def toDual (u : V) : V →ₗ[ℝ] ℝ :=
  (dotProductEquiv ℝ (Fin 3)) u

#check toDual

/-- Inverse Riesz map from V* to V. -/
def toVec (φ : V →ₗ[ℝ] ℝ) : V :=
  (dotProductEquiv ℝ (Fin 3)).symm φ

#check toVec

theorem toDual_toVec (φ : V →ₗ[ℝ] ℝ) : toDual (toVec φ) = φ :=
  (dotProductEquiv ℝ (Fin 3)).apply_symm_apply φ

#check toDual_toVec

theorem toVec_toDual (u : V) : toVec (toDual u) = u :=
  (dotProductEquiv ℝ (Fin 3)).symm_apply_apply u

#check toVec_toDual

/-- Characterization of functionals nonnegative on C. -/
theorem nonneg_on_C_iff (u : V) :
    (∀ c ∈ C, 0 ≤ dot u c) ↔ ∀ i : Fin 3, 0 ≤ u i := by
  constructor
  · intro h i
    have hei : e i ∈ C := by
      intro j
      simp [e, Pi.single_apply]
      split_ifs <;> linarith
    simpa [dot_e] using h (e i) hei
  · intro hu c hc
    dsimp [dot]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hc i)

#check nonneg_on_C_iff

/-- Existence of a separating vector under the inner product for any v ∉ C. -/
theorem exists_separating_vector (v : V) (hv : v ∉ C) :
    ∃ u : V, (∀ c ∈ C, 0 ≤ dot u c) ∧ dot u v < 0 := by
  change ¬ (∀ i : Fin 3, 0 ≤ v i) at hv
  push Not at hv
  rcases hv with ⟨i, hi⟩
  use e i
  constructor
  · rw [nonneg_on_C_iff]
    intro j
    simp [e, Pi.single_apply]
    split_ifs <;> linarith
  · rw [dot_comm, dot_e]
    exact hi

#check exists_separating_vector

end Course21241
