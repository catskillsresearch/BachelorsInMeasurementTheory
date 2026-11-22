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

/-- Exact reduction to $n = 3$: $3! = 6$ pairs. -/
theorem validPairs_card_three [DecidableEq α] (x y : Fin 3 → α)
    (hinj : Function.Injective x) (τ : Perm (Fin 3)) (hy : y = x ∘ τ) :
    Fintype.card { p : Perm (Fin 3) × Perm (Fin 3) // ValidPair x y p } = 6 := by
  rw [validPairs_card_of_perm x y hinj τ hy]
  rfl

#check validPairs_card_three

theorem perm_fin_three_card : Fintype.card (Perm (Fin 3)) = 6 := by decide

#check perm_fin_three_card

end Course21228
