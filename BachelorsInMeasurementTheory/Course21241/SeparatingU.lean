module

public import BachelorsInMeasurementTheory.Course21241.PrimalBasis
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace Course21241

def u : V := e 0

#check u

lemma u_zero : u 0 = 1 := rfl

#check u_zero
lemma u_one  : u 1 = 0 := rfl

#check u_one
lemma u_two  : u 2 = 0 := rfl

#check u_two

theorem u_eq_e_zero : u = e 0 := rfl

#check u_eq_e_zero

theorem u_coords : u 0 = 1 ∧ u 1 = 0 ∧ u 2 = 0 :=
  ⟨u_zero, u_one, u_two⟩

#check u_coords

end Course21241
