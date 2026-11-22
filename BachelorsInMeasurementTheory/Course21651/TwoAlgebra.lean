module

public import BachelorsInMeasurementTheory.Course21651.StoneMap

@[expose] public section

set_option linter.unusedSectionVars false

open Topology Set

namespace Course21651

namespace StoneRepresentation

abbrev TwoAlgebra := Fin 2 → Bool

#check TwoAlgebra

def u0_fun : TwoAlgebra → Bool := fun s => s 0

#check u0_fun
def u1_fun : TwoAlgebra → Bool := fun s => s 1

#check u1_fun

theorem u0_isHom : IsBooleanHom u0_fun :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

#check u0_isHom

theorem u1_isHom : IsBooleanHom u1_fun :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

#check u1_isHom

def u0 : StoneSpace TwoAlgebra := ⟨u0_fun, u0_isHom⟩

#check u0
def u1 : StoneSpace TwoAlgebra := ⟨u1_fun, u1_isHom⟩

#check u1

def elem_bot  : TwoAlgebra := fun _ => false

#check elem_bot
def elem_zero : TwoAlgebra := fun i => (i == 0)

#check elem_zero
def elem_one  : TwoAlgebra := fun i => (i == 1)

#check elem_one
def elem_top  : TwoAlgebra := fun _ => true

#check elem_top

theorem example_bot : stoneMap TwoAlgebra elem_bot = ∅ :=
  stoneMap_bot TwoAlgebra

#check example_bot

theorem example_top : stoneMap TwoAlgebra elem_top = univ :=
  stoneMap_top TwoAlgebra

#check example_top

theorem example_u0_in_zero : u0 ∈ stoneMap TwoAlgebra elem_zero := rfl

#check example_u0_in_zero

theorem example_u1_not_in_zero : u1 ∉ stoneMap TwoAlgebra elem_zero := by
  intro h; cases h

#check example_u1_not_in_zero

theorem example_u1_in_one : u1 ∈ stoneMap TwoAlgebra elem_one := rfl

#check example_u1_in_one

theorem example_u0_not_in_one : u0 ∉ stoneMap TwoAlgebra elem_one := by
  intro h; cases h

#check example_u0_not_in_one

end StoneRepresentation

end Course21651
