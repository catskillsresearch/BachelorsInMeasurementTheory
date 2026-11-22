module

public import BachelorsInMeasurementTheory.Course21640.Sublinear
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace Course21640

/-- Data of a dominated extension of \(\varphi_0\) from a subspace \(M\). -/
structure DominatedExtension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : SublinearFunctional V) (M : Submodule ℝ V) (φ0 : M →ₗ[ℝ] ℝ) where
  φ : V →ₗ[ℝ] ℝ
  extends_φ0 : ∀ x : M, φ x = φ0 x
  dominated : ∀ x : V, φ x ≤ p x

#check DominatedExtension

/-- Precise statement of Hahn–Banach (dominated extension form). -/
def HahnBanachStatement (V : Type*) [AddCommGroup V] [Module ℝ V] : Prop :=
  ∀ (p : SublinearFunctional V) (M : Submodule ℝ V) (φ0 : M →ₗ[ℝ] ℝ),
    (∀ x : M, φ0 x ≤ p x) → Nonempty (DominatedExtension p M φ0)

#check HahnBanachStatement

end Course21640
