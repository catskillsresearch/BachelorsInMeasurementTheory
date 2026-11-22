module

public import BachelorsInMeasurementTheory.Course21322.Hom
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped BigOperators Classical

namespace Course21322

namespace FiniteStoneCollapse

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Stone mapping $\widehat{s} = \{u \in X \mid u(s) = \mathrm{true}\}$. -/
def stoneMap (s : Set α) : Set (StoneSpace α) :=
  { u | u.1 s = true }

#check stoneMap

/-- Preservation of representation: an atom `a` belongs to `s` iff its ultrafilter
    `atomToStone a` belongs to the Stone clopen `stoneMap s`. -/
theorem atom_mem_iff_stone_mem (s : Set α) (a : α) :
    a ∈ s ↔ atomToStone a ∈ stoneMap s := by
  dsimp [atomToStone, principalHom, stoneMap]
  exact decide_eq_true_iff.symm

#check atom_mem_iff_stone_mem

/-- The preimage of the Stone clopen `stoneMap s` under the atomic isomorphism
    is exactly the original subset `s`. -/
theorem stoneMap_preimage_eq (s : Set α) :
    atomToStone ⁻¹' (stoneMap s) = s := by
  ext a
  rw [Set.mem_preimage]
  exact (atom_mem_iff_stone_mem s a).symm

#check stoneMap_preimage_eq

end FiniteStoneCollapse

end Course21322
