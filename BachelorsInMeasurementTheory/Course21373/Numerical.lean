module

public meta import Mathlib.Data.Finset.Insert -- shake: keep
public meta import Mathlib.Data.Finset.Lattice.Basic -- shake: keep
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic

@[expose] public section

namespace Course21373Numerical

/-! ### Numerical / Computational Example -/

def orbit1 : Finset (Fin 3) := {0, 1}

#check orbit1
def orbit2 : Finset (Fin 3) := {2}

#check orbit2

-- Both orbit joins are disjoint and partition the full set of atoms
#eval (orbit1 ∩ orbit2 == (∅ : Finset (Fin 3)))  -- true
#eval (orbit1 ∪ orbit2 == {0, 1, 2})             -- true

-- The 4 fixed points of the action in P({0,1,2})
def fixed_elements : List (Finset (Fin 3)) :=
  [∅, orbit1, orbit2, orbit1 ∪ orbit2]

#check fixed_elements

#eval fixed_elements.length                      -- 4

end Course21373Numerical
