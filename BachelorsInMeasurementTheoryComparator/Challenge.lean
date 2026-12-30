module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open scoped BigOperators Classical

namespace Course21410

/-- A subset of `ℕ` belongs to the finite-cofinite algebra if either it or its
    complement is finite. -/
def IsFinCofin (A : Set ℕ) : Prop :=
  A.Finite ∨ Aᶜ.Finite

/-- The finite-cofinite Boolean algebra of subsets of `ℕ = {0, 1, 2, ...}`. -/
abbrev FinCofinNat := { A : Set ℕ // IsFinCofin A }

namespace FinCofinNat

lemma isFinCofin_empty : IsFinCofin (∅ : Set ℕ) :=
  Or.inl Set.finite_empty

lemma isFinCofin_univ : IsFinCofin (Set.univ : Set ℕ) :=
  Or.inr (by simp)

lemma isFinCofin_compl {A : Set ℕ} (hA : IsFinCofin A) : IsFinCofin Aᶜ := by
  rcases hA with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

lemma isFinCofin_union {A B : Set ℕ} (hA : IsFinCofin A) (hB : IsFinCofin B) :
    IsFinCofin (A ∪ B) := by
  rcases hA with hA | hA
  · rcases hB with hB | hB
    · exact Or.inl (hA.union hB)
    · exact Or.inr (hB.subset fun _ hx hBmem => hx (Or.inr hBmem))
  · exact Or.inr (hA.subset fun _ hx hAmem => hx (Or.inl hAmem))

lemma isFinCofin_inter {A B : Set ℕ} (hA : IsFinCofin A) (hB : IsFinCofin B) :
    IsFinCofin (A ∩ B) := by
  rcases hA with hA | hA
  · exact Or.inl (hA.subset Set.inter_subset_left)
  · rcases hB with hB | hB
    · exact Or.inl (hB.subset Set.inter_subset_right)
    · exact Or.inr (by rw [Set.compl_inter]; exact hA.union hB)

lemma isFinCofin_sdiff {A B : Set ℕ} (hA : IsFinCofin A) (hB : IsFinCofin B) :
    IsFinCofin (A \ B) :=
  isFinCofin_inter hA (isFinCofin_compl hB)

instance : BooleanAlgebra FinCofinNat where
  le A B := A.1 ⊆ B.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := Subtype.ext (Set.Subset.antisymm h1 h2)
  sup A B := ⟨A.1 ∪ B.1, isFinCofin_union A.2 B.2⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2
  inf A B := ⟨A.1 ∩ B.1, isFinCofin_inter A.2 B.2⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  le_sup_inf A B C := by
    change (A.1 ∪ B.1) ∩ (A.1 ∪ C.1) ⊆ A.1 ∪ (B.1 ∩ C.1)
    rw [← Set.union_inter_distrib_left]
  top := ⟨Set.univ, isFinCofin_univ⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, isFinCofin_empty⟩
  bot_le _ := Set.empty_subset _
  compl A := ⟨A.1ᶜ, isFinCofin_compl A.2⟩
  sdiff A B := ⟨A.1 \ B.1, isFinCofin_sdiff A.2 B.2⟩
  himp A B := ⟨A.1ᶜ ∪ B.1, isFinCofin_union (isFinCofin_compl A.2) B.2⟩
  inf_compl_le_bot A := by
    change A.1 ∩ A.1ᶜ ⊆ ∅
    simp
  top_le_sup_compl A := by
    change Set.univ ⊆ A.1 ∪ A.1ᶜ
    simp
  sdiff_eq _ _ := Subtype.ext rfl
  himp_eq A B := Subtype.ext (Set.union_comm A.1ᶜ B.1)

end FinCofinNat

/-- Geometric weights `2⁻ⁿ` for `n ≥ 1` and `0` for `n = 0`. -/
noncomputable def lexWeight (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / 2 : ℝ) ^ n

/-- First coordinate: `p(A) = ∑_{n ≥ 1, n ∈ A} 2⁻ⁿ`. -/
noncomputable def lexP (A : FinCofinNat) : ℝ :=
  ∑' n : ℕ, if n ∈ A.1 then lexWeight n else 0

/-- Second coordinate: `q(A) = 1` if `0 ∈ A`, else `0`. -/
noncomputable def lexQ (A : FinCofinNat) : ℝ :=
  if (0 : ℕ) ∈ A.1 then 1 else 0

/-- Lexicographic comparative probability order on `FinCofinNat`. -/
def lexLe (A B : FinCofinNat) : Prop :=
  lexP A < lexP B ∨ (lexP A = lexP B ∧ lexQ A ≤ lexQ B)

/-- Strict lexicographic comparative probability order on `FinCofinNat`. -/
def lexLt (A B : FinCofinNat) : Prop :=
  lexLe A B ∧ ¬ lexLe B A

/-- An exact (agreeing) finitely additive probability representation of `R` on
    a Boolean algebra `B`. -/
structure IsExactFinitelyAdditiveProb {B : Type*} [BooleanAlgebra B]
    (μ : B → ℝ) (R : B → B → Prop) : Prop where
  prob_bot : μ ⊥ = 0
  prob_top : μ ⊤ = 1
  prob_nonneg : ∀ a, 0 ≤ μ a
  prob_disjoint : ∀ a b, Disjoint a b → μ (a ⊔ b) = μ a + μ b
  agrees_iff : ∀ a b, R a b ↔ μ a ≤ μ b

/-- An almost-agreeing finitely additive probability representation of `R` on
    `B` (Wakker 1981): `R a b → μ a ≤ μ b`. -/
structure IsAlmostAgreeingFinitelyAdditiveProb {B : Type*} [BooleanAlgebra B]
    (μ : B → ℝ) (R : B → B → Prop) : Prop where
  prob_bot : μ ⊥ = 0
  prob_top : μ ⊤ = 1
  prob_nonneg : ∀ a, 0 ≤ μ a
  prob_disjoint : ∀ a b, Disjoint a b → μ (a ⊔ b) = μ a + μ b
  almost_agrees : ∀ a b, R a b → μ a ≤ μ b

/-- Nonnegativity of `lexLe`: `∅ ≼ A` for every event `A`. -/
theorem lexLe_bot (A : FinCofinNat) : lexLe ⊥ A := by
  sorry

/-- Nontriviality of `lexLe`: `∅ ≺ ℕ`. -/
theorem lexLt_bot_top : lexLt ⊥ ⊤ := by
  sorry

/-- Scott's finite cancellation axiom holds for `lexLe` on `FinCofinNat`. -/
theorem lex_finite_cancellation {m : ℕ} (a b : Fin m → FinCofinNat) (k : Fin m)
    (hind : ∀ x : ℕ,
      (∑ i : Fin m, if x ∈ (a i).1 then (1 : ℝ) else 0) =
      (∑ i : Fin m, if x ∈ (b i).1 then (1 : ℝ) else 0))
    (hpre : ∀ i : Fin m, i ≠ k → lexLe (a i) (b i)) :
    lexLe (b k) (a k) := by
  sorry

/-- The first coordinate `lexP` is an almost-agreeing finitely additive
    probability measure for `lexLe` (illustrating Wakker 1981, Theorem 4 and
    Corollary). -/
theorem lexP_almost_agreeing :
    IsAlmostAgreeingFinitelyAdditiveProb lexP lexLe := by
  sorry

/-- Counterexample to exact finitely additive probability representation on an
    infinite Boolean algebra: `lexLe` on `FinCofinNat` satisfies
    nontriviality, nonnegativity, and finite cancellation, yet admits no exact
    finitely additive probability measure. -/
theorem no_exact_prob_of_lex :
    ¬ ∃ μ : FinCofinNat → ℝ, IsExactFinitelyAdditiveProb μ lexLe := by
  sorry

end Course21410

namespace BachelorsInMeasurementTheoryComparator

/-- Scott's Theorem 1.1 (necessity): a linearly separable finite pair `(X, Y)`
    in a real vector space satisfies real non-cancellation. -/
theorem scott11_necessity {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (X Y : Finset V)
    (hsep : ∃ f : V →ₗ[ℝ] ℝ, (∀ x ∈ X, 0 ≤ f x) ∧ (∀ y ∈ Y, 0 < f y)) :
    ∀ (c d : V → ℝ),
      (∀ x ∈ X, 0 ≤ c x) → (∀ y ∈ Y, 0 ≤ d y) → (0 < ∑ y ∈ Y, d y) →
      (∑ x ∈ X, c x • x) + (∑ y ∈ Y, d y • y) ≠ 0 := by
  sorry

/-- Scott's Theorem 1.2 (necessity): a rationally separable finite pair
    `(X, Y)` in a `ℚ`-vector space satisfies combinatorial finite
    cancellation. -/
theorem scott12_necessity {V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    (X Y : Finset V)
    (hsep : ∃ f : V →ₗ[ℚ] ℚ, (∀ x ∈ X, 0 ≤ f x) ∧ (∀ y ∈ Y, 0 < f y)) :
    ∀ (n m : V → ℕ), (0 < ∑ y ∈ Y, m y) →
      (∑ x ∈ X, (n x : ℚ) • x) + (∑ y ∈ Y, (m y : ℚ) • y) ≠ 0 := by
  sorry

/-- Scott's Theorem 1.3 (full equivalence over `ℚ`): rational
    non-cancellation holds if and only if combinatorial finite cancellation
    holds. -/
theorem scott13_equiv {V : Type*} [AddCommGroup V] [Module ℚ V] (X Y : Finset V) :
    (∀ (c d : V → ℚ),
      (∀ x ∈ X, 0 ≤ c x) → (∀ y ∈ Y, 0 ≤ d y) → (0 < ∑ y ∈ Y, d y) →
      (∑ x ∈ X, c x • x) + (∑ y ∈ Y, d y • y) ≠ 0) ↔
    (∀ (n m : V → ℕ), (0 < ∑ y ∈ Y, m y) →
      (∑ x ∈ X, (n x : ℚ) • x) + (∑ y ∈ Y, (m y : ℚ) • y) ≠ 0) := by
  sorry

/-- Kraft–Pratt–Seidenberg 5-atom non-separability counterexample: no linear
    functional on `ℝ⁵` is strictly positive on all four Kraft–Pratt–Seidenberg
    difference vectors. -/
theorem kraft_pratt_seidenberg_not_separable :
    ¬ ∃ f : (Fin 5 → ℝ) →ₗ[ℝ] ℝ,
      0 < f ![-1, -1, 1, 1, 0] ∧
      0 < f ![-1, 1, -1, 0, 1] ∧
      0 < f ![1, -1, -1, 1, 0] ∧
      0 < f ![1, 1, 1, -2, -1] := by
  sorry

end BachelorsInMeasurementTheoryComparator
