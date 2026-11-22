module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic -- shake: keep
public import Mathlib.Data.Fintype.Basic -- shake: keep
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped BigOperators Classical

namespace Course21322

namespace FiniteStoneCollapse

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Predicate characterizing Boolean algebra homomorphisms from `Set α` to `Bool`. -/
class IsHom {α : Type*} [Fintype α] [DecidableEq α] (f : Set α → Bool) : Prop where
  map_univ : f Set.univ = true
  map_empty : f ∅ = false
  map_inter : ∀ x y, f (x ∩ y) = (f x && f y)
  map_union : ∀ x y, f (x ∪ y) = (f x || f y)
  map_compl : ∀ x, f (xᶜ) = (!f x)

#check IsHom

/-- The Stone space $X = \mathrm{Stone}(\mathcal{P}(\alpha))$. -/
def StoneSpace (α : Type*) [Fintype α] [DecidableEq α] : Type _ :=
  { f : Set α → Bool // IsHom f }

#check StoneSpace

/-- The principal evaluation homomorphism associated with an atom `a : α`. -/
noncomputable def principalHom (a : α) : Set α → Bool :=
  fun s => decide (a ∈ s)

#check principalHom

/-- Verification that `principalHom a` is a genuine Boolean homomorphism. -/
theorem principalHom_isHom (a : α) : IsHom (principalHom a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [principalHom]; simp
  · dsimp [principalHom]; simp
  · intro x y; dsimp [principalHom]
    by_cases hx : a ∈ x <;> by_cases hy : a ∈ y <;> simp [hx, hy]
  · intro x y; dsimp [principalHom]
    by_cases hx : a ∈ x <;> by_cases hy : a ∈ y <;> simp [hx, hy]
  · intro x; dsimp [principalHom]
    by_cases hx : a ∈ x <;> simp [hx]

#check principalHom_isHom

/-- Embedding of atoms into the Stone space. -/
noncomputable def atomToStone (a : α) : StoneSpace α :=
  ⟨principalHom a, principalHom_isHom a⟩

#check atomToStone

end FiniteStoneCollapse

end Course21322
