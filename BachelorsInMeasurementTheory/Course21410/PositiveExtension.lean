module

public import BachelorsInMeasurementTheory.Course21410.StepFunctions
public import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Course21410

variable {B : Type*} [BooleanAlgebra B]

/-- A linear functional on functions on the Stone space. -/
abbrev StoneFunctional (B : Type*) [BooleanAlgebra B] :=
  (Stone B → ℝ) →ₗ[ℝ] ℝ

#check StoneFunctional

/-- Positivity of a functional. -/
def IsPositive (Λ : StoneFunctional B) : Prop :=
  ∀ f : Stone B → ℝ, (∀ U, 0 ≤ f U) → 0 ≤ Λ f

#check IsPositive

/-- Preference agreement: \(a \precsim b\) implies \(\Lambda(\mathbf{1}_{\widehat{b}} - \mathbf{1}_{\widehat{a}}) \ge 0\). -/
def AgreesWith (Λ : StoneFunctional B) (R : B → B → Prop) : Prop :=
  ∀ a b, R a b → 0 ≤ Λ (preferenceDiff a b)

#check AgreesWith

theorem positive_on_indicators (Λ : StoneFunctional B) (hpos : IsPositive Λ) (a : B) :
    0 ≤ Λ (stoneIndicator a) :=
  hpos _ (stoneIndicator_nonneg a)

#check positive_on_indicators

end Course21410
