module

public import BachelorsInMeasurementTheory.Course21410.LexCounterexample
public import BachelorsInMeasurementTheory.Course21321.Theorem11
public import BachelorsInMeasurementTheory.Course21321.Theorem12
public import BachelorsInMeasurementTheory.Course21321.Theorem13
public import BachelorsInMeasurementTheory.Course21321.Kraft

@[expose] public section

open scoped BigOperators Classical

namespace BachelorsInMeasurementTheoryComparator

theorem scott11_necessity {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (X Y : Finset V)
    (hsep : ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ X, 0 ≤ f x) ∧ (∀ y ∈ Y, 0 < f y)) :
    ∀ (c d : V → ℝ),
      (∀ x ∈ X, 0 ≤ c x) → (∀ y ∈ Y, 0 ≤ d y) → (0 < ∑ y ∈ Y, d y) →
      (∑ x ∈ X, c x • x) + (∑ y ∈ Y, d y • y) ≠ 0 := by
  let P : Course21321.ScottPair ℝ V := ⟨X, Y⟩
  have : Course21321.Separable P := ⟨hsep⟩
  exact (Course21321.NoCancellation.of_separable (P := P)).no_cancel

theorem scott12_necessity {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    (X Y : Finset V)
    (hsep : ∃ f : V →ₗ[ℚ] ℚ, (∀ x ∈ X, 0 ≤ f x) ∧ (∀ y ∈ Y, 0 < f y)) :
    ∀ (n m : V → ℕ), (0 < ∑ y ∈ Y, m y) →
      (∑ x ∈ X, (n x : ℚ) • x) + (∑ y ∈ Y, (m y : ℚ) • y) ≠ 0 := by
  let P : Course21321.ScottPair ℚ V := ⟨X, Y⟩
  have : Course21321.Separable P := ⟨hsep⟩
  exact (Course21321.CombinatorialNoCancellation.of_separable (P := P)).no_cancel

theorem scott13_equiv {V : Type*} [AddCommGroup V] [Module ℚ V] (X Y : Finset V) :
    (∀ (c d : V → ℚ),
      (∀ x ∈ X, 0 ≤ c x) → (∀ y ∈ Y, 0 ≤ d y) → (0 < ∑ y ∈ Y, d y) →
      (∑ x ∈ X, c x • x) + (∑ y ∈ Y, d y • y) ≠ 0) ↔
    (∀ (n m : V → ℕ), (0 < ∑ y ∈ Y, m y) →
      (∑ x ∈ X, (n x : ℚ) • x) + (∑ y ∈ Y, (m y : ℚ) • y) ≠ 0) := by
  let P : Course21321.ScottPair ℚ V := ⟨X, Y⟩
  have h := Course21321.noCancellation_iff_combinatorial P
  constructor
  · intro hrat
    exact (h.mp ⟨hrat⟩).no_cancel
  · intro hcomb
    exact (h.mpr ⟨hcomb⟩).no_cancel

theorem kraft_pratt_seidenberg_not_separable :
    ¬ ∃ f : (Fin 5 → ℝ) →ₗ[ℝ] ℝ,
      0 < f ![-1, -1, 1, 1, 0] ∧
      0 < f ![-1, 1, -1, 0, 1] ∧
      0 < f ![1, -1, -1, 1, 0] ∧
      0 < f ![1, 1, 1, -2, -1] := by
  rintro ⟨f, h1, h2, h3, h4⟩
  apply Course21321.KraftPair.not_separable
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro x hx
    simp [Course21321.KraftPair] at hx
  · intro y hy
    simp only [Course21321.KraftPair, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

end BachelorsInMeasurementTheoryComparator
