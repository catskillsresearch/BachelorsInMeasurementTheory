module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import BachelorsInMeasurementTheory.Course21228.ValidPair
import BachelorsInMeasurementTheory.Course21228.Counting
import Mathlib.Tactic.TypeStar

@[expose] public section

open Equiv

namespace Course21228

variable {α : Type*}

/-- Exact reduction to $n = 2$: $2! = 2$ pairs. -/
theorem validPairs_card_two [DecidableEq α] (x y : Fin 2 → α)
    (hinj : Function.Injective x) (τ : Perm (Fin 2)) (hy : y = x ∘ τ) :
    Fintype.card { p : Perm (Fin 2) × Perm (Fin 2) // ValidPair x y p } = 2 := by
  rw [validPairs_card_of_perm x y hinj τ hy]
  rfl

#check validPairs_card_two

theorem perm_fin_two_card : Fintype.card (Perm (Fin 2)) = 2 := by decide

#check perm_fin_two_card

end Course21228
