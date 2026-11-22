module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Course21321

variable {K V : Type*}

/-- Finite pair of vectors in a `K`-module: the data of Scott's homogeneous
linear-inequality problem. -/
structure ScottPair (K : Type*) (V : Type*)
    [Semiring K] [AddCommGroup V] [Module K V] where
  X : Finset V
  Y : Finset V

#check ScottPair

/-- A linear functional that is nonnegative on `X` and strictly positive on `Y`.
This is the witness-carrying enrichment of a `ScottPair`. -/
structure SeparatingFunctional (K : Type*) (V : Type*)
    [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V]
    extends ScottPair K V where
  f : V →ₗ[K] K
  nonneg_X : ∀ x ∈ X, 0 ≤ f x
  pos_Y : ∀ y ∈ Y, 0 < f y

#check SeparatingFunctional

/-- Existence of a separator: a property of an existing `ScottPair`. -/
class Separable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] (P : ScottPair K V) : Prop where
  exists_sep : ∃ f : V →ₗ[K] K, (∀ x ∈ P.X, 0 ≤ f x) ∧ (∀ y ∈ P.Y, 0 < f y)

#check Separable

instance [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V]
    (P : SeparatingFunctional K V) : Separable P.toScottPair where
  exists_sep := ⟨P.f, P.nonneg_X, P.pos_Y⟩

/-- Real (or ordered-scalar) non-cancellation: no nontrivial nonnegative
combination of the pair sums to zero. -/
class NoCancellation [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] (P : ScottPair K V) : Prop where
  no_cancel : ∀ (c d : V → K),
    (∀ x ∈ P.X, 0 ≤ c x) →
    (∀ y ∈ P.Y, 0 ≤ d y) →
    (0 < ∑ y ∈ P.Y, d y) →
    (∑ x ∈ P.X, c x • x) + (∑ y ∈ P.Y, d y • y) ≠ 0

#check NoCancellation

/-- An explicit nonnegative combination that sums to zero with positive mass
on `Y`. This is a property of a `ScottPair`, dual to `NoCancellation`. -/
class CancellationWitness [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] (P : ScottPair K V) where
  c : V → K
  d : V → K
  c_nonneg : ∀ x ∈ P.X, 0 ≤ c x
  d_nonneg : ∀ y ∈ P.Y, 0 ≤ d y
  d_mass : 0 < ∑ y ∈ P.Y, d y
  sum_zero : (∑ x ∈ P.X, c x • x) + (∑ y ∈ P.Y, d y • y) = 0

#check CancellationWitness

end Course21321
