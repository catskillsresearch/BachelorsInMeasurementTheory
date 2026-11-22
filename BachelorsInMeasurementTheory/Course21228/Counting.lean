module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import BachelorsInMeasurementTheory.Course21228.ValidPair
public import BachelorsInMeasurementTheory.Course21228.Genericity
import Mathlib.Tactic.TypeStar

@[expose] public section

open Equiv

namespace Course21228

variable {n : ℕ} {α : Type*}

/-- Bijection between `Perm (Fin n)` and the valid pairs \((\pi, \sigma)\). -/
def validPairsEquiv (x y : Fin n → α) (hinj : PairwiseDistinct x)
    (τ : Perm (Fin n)) (hy : y = x ∘ τ) :
    Perm (Fin n) ≃ { p : Perm (Fin n) × Perm (Fin n) // ValidPair x y p } where
  toFun π := ⟨(π, π.trans τ.symm), by
    intro i
    dsimp [ValidPair]
    rw [hy]
    change x (π i) = x (τ (τ.symm (π i)))
    rw [apply_symm_apply]⟩
  invFun p := p.1.1
  left_inv π := rfl
  right_inv := by
    rintro ⟨⟨π, σ⟩, h_valid⟩
    apply Subtype.ext
    dsimp only
    refine Prod.ext rfl ?_
    apply Equiv.ext
    intro i
    have h : x (π i) = y (σ i) := h_valid i
    rw [hy] at h
    have h_eq : π i = τ (σ i) := hinj h
    exact (symm_apply_eq τ).mpr h_eq

#check validPairsEquiv

/-- The exact number of valid pairs is \(n!\). -/
theorem validPairs_card [DecidableEq α] (x y : Fin n → α)
    (hinj : PairwiseDistinct x) (τ : Perm (Fin n)) (hy : y = x ∘ τ) :
    Fintype.card { p : Perm (Fin n) × Perm (Fin n) // ValidPair x y p } = Nat.factorial n := by
  rw [← Fintype.card_congr (validPairsEquiv x y hinj τ hy)]
  rw [Fintype.card_perm]
  rw [Fintype.card_fin]

#check validPairs_card

theorem validPairs_card_of_perm [DecidableEq α] (x y : Fin n → α)
    (hinj : Function.Injective x) (τ : Perm (Fin n)) (hy : y = x ∘ τ) :
    Fintype.card { p : Perm (Fin n) × Perm (Fin n) // ValidPair x y p } = Nat.factorial n :=
  validPairs_card x y hinj τ hy

#check validPairs_card_of_perm

theorem validPairs_card_of_compat [DecidableEq α] (x y : Fin n → α)
    (hinj : PairwiseDistinct x) (hcompat : MultisetCompatible x y) :
    Fintype.card { p : Perm (Fin n) × Perm (Fin n) // ValidPair x y p } = Nat.factorial n := by
  rcases hcompat with ⟨τ, hy⟩
  exact validPairs_card x y hinj τ hy

#check validPairs_card_of_compat

end Course21228
