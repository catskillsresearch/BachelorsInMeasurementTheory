module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.TypeStar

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

@[simp] lemma bot_val : (⊥ : FinCofinNat).1 = ∅ := rfl
@[simp] lemma top_val : (⊤ : FinCofinNat).1 = Set.univ := rfl
@[simp] lemma sup_val (A B : FinCofinNat) : (A ⊔ B).1 = A.1 ∪ B.1 := rfl
@[simp] lemma inf_val (A B : FinCofinNat) : (A ⊓ B).1 = A.1 ∩ B.1 := rfl
@[simp] lemma compl_val (A : FinCofinNat) : Aᶜ.1 = A.1ᶜ := rfl

/-- Singleton element `{n}` in the finite-cofinite algebra on `ℕ`. -/
def singleton (n : ℕ) : FinCofinNat :=
  ⟨{n}, Or.inl (Set.finite_singleton n)⟩

@[simp] lemma singleton_val (n : ℕ) : (singleton n).1 = {n} := rfl

/-- Finite block `{1, ..., N}` in the finite-cofinite algebra on `ℕ`. -/
def initBlock (N : ℕ) : FinCofinNat :=
  ⟨(Finset.Icc 1 N : Set ℕ), Or.inl (Finset.finite_toSet _)⟩

@[simp] lemma initBlock_val (N : ℕ) : (initBlock N).1 = (Finset.Icc 1 N : Set ℕ) := rfl

lemma disjoint_iff_set {A B : FinCofinNat} : Disjoint A B ↔ Disjoint A.1 B.1 := by
  rw [disjoint_iff, Set.disjoint_iff_inter_eq_empty]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

lemma initBlock_zero : initBlock 0 = ⊥ := by
  apply Subtype.ext
  ext x
  simp

lemma initBlock_succ (N : ℕ) : initBlock (N + 1) = initBlock N ⊔ singleton (N + 1) := by
  apply Subtype.ext
  ext x
  simp only [initBlock_val, sup_val, singleton_val, Finset.coe_Icc, Set.mem_Icc,
    Set.mem_union, Set.mem_singleton_iff]
  omega

lemma disjoint_initBlock_singleton (N : ℕ) : Disjoint (initBlock N) (singleton (N + 1)) := by
  rw [disjoint_iff_set, Set.disjoint_left]
  intro x hx1 hx2
  simp only [initBlock_val, Finset.coe_Icc, Set.mem_Icc] at hx1
  simp only [singleton_val, Set.mem_singleton_iff] at hx2
  omega

end FinCofinNat

/-- Geometric weights `2⁻ⁿ` for `n ≥ 1` and `0` for `n = 0`. -/
noncomputable def lexWeight (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / 2 : ℝ) ^ n

lemma lexWeight_nonneg (n : ℕ) : 0 ≤ lexWeight n := by
  dsimp [lexWeight]
  split_ifs <;> positivity

lemma lexWeight_le_geom (n : ℕ) : lexWeight n ≤ (1 / 2 : ℝ) ^ n := by
  dsimp [lexWeight]
  split_ifs
  · positivity
  · exact le_rfl

lemma summable_lexWeight : Summable lexWeight :=
  Summable.of_nonneg_of_le lexWeight_nonneg lexWeight_le_geom summable_geometric_two

lemma summable_lexTerm (A : Set ℕ) :
    Summable (fun n : ℕ => if n ∈ A then lexWeight n else 0) :=
  Summable.of_nonneg_of_le
    (fun n => by by_cases h : n ∈ A <;> simp [h, lexWeight_nonneg])
    (fun n => by by_cases h : n ∈ A <;> simp [h, lexWeight_nonneg])
    summable_lexWeight

/-- First coordinate: `p(A) = ∑_{n ≥ 1, n ∈ A} 2⁻ⁿ`. -/
noncomputable def lexP (A : FinCofinNat) : ℝ :=
  ∑' n : ℕ, if n ∈ A.1 then lexWeight n else 0

/-- Second coordinate: `q(A) = 1` if `0 ∈ A`, else `0`. -/
noncomputable def lexQ (A : FinCofinNat) : ℝ :=
  if (0 : ℕ) ∈ A.1 then 1 else 0

lemma lexP_nonneg (A : FinCofinNat) : 0 ≤ lexP A :=
  tsum_nonneg fun n => by by_cases h : n ∈ A.1 <;> simp [h, lexWeight_nonneg]

lemma lexP_bot : lexP ⊥ = 0 := by
  simp [lexP]

lemma lexP_top : lexP ⊤ = 1 := by
  have htop : lexP ⊤ = ∑' n : ℕ, lexWeight n := by
    simp [lexP]
  rw [htop]
  have hsplit : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ 0 + ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
    summable_geometric_two.tsum_eq_zero_add
  have hshift : (∑' n : ℕ, lexWeight n) = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
    rw [summable_lexWeight.tsum_eq_zero_add]
    have h0 : lexWeight 0 = 0 := by simp [lexWeight]
    rw [h0, zero_add]
    exact tsum_congr fun n => by simp [lexWeight]
  rw [hshift]
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := tsum_geometric_two
  have hpow0 : (1 / 2 : ℝ) ^ 0 = 1 := by norm_num
  linarith

lemma lexP_disjoint_sup {A B : FinCofinNat} (h : Disjoint A B) :
    lexP (A ⊔ B) = lexP A + lexP B := by
  rw [FinCofinNat.disjoint_iff_set] at h
  dsimp [lexP]
  rw [← (summable_lexTerm A.1).tsum_add (summable_lexTerm B.1)]
  refine tsum_congr fun n => ?_
  simp only [Set.mem_union]
  by_cases hA : n ∈ A.1
  · have hB : n ∉ B.1 := Set.disjoint_left.mp h hA
    simp [hA, hB]
  · by_cases hB : n ∈ B.1
    · simp [hA, hB]
    · simp [hA, hB]

lemma lexP_singleton_zero : lexP (FinCofinNat.singleton 0) = 0 := by
  dsimp [lexP]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  simp only [Set.mem_singleton_iff]
  by_cases hn : n = 0
  · subst hn; simp [lexWeight]
  · simp [hn]

lemma lexP_singleton_pos {n : ℕ} (hn : 1 ≤ n) :
    lexP (FinCofinNat.singleton n) = (1 / 2 : ℝ) ^ n := by
  dsimp [lexP]
  rw [tsum_eq_single n]
  · have hne : n ≠ 0 := by omega
    simp [lexWeight, hne]
  · intro k hk
    simp [hk]

lemma lexQ_bot : lexQ ⊥ = 0 := by
  simp [lexQ]

lemma lexQ_singleton_zero : lexQ (FinCofinNat.singleton 0) = 1 := by
  simp [lexQ]

/-- Lexicographic comparative probability order on `FinCofinNat`:
    `A ≼ B` iff `(p(A), q(A)) ≤_lex (p(B), q(B))`. -/
def lexLe (A B : FinCofinNat) : Prop :=
  lexP A < lexP B ∨ (lexP A = lexP B ∧ lexQ A ≤ lexQ B)

/-- Strict lexicographic order `A ≺ B`. -/
def lexLt (A B : FinCofinNat) : Prop :=
  lexLe A B ∧ ¬ lexLe B A

lemma lexLe_refl (A : FinCofinNat) : lexLe A A :=
  Or.inr ⟨rfl, le_rfl⟩

lemma lexLe_trans {A B C : FinCofinNat} (h1 : lexLe A B) (h2 : lexLe B C) : lexLe A C := by
  rcases h1 with h1 | ⟨hp1, hq1⟩
  · rcases h2 with h2 | ⟨hp2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (hp2 ▸ h1)
  · rcases h2 with h2 | ⟨hp2, hq2⟩
    · exact Or.inl (hp1.symm ▸ h2)
    · exact Or.inr ⟨hp1.trans hp2, le_trans hq1 hq2⟩

lemma lexLe_total (A B : FinCofinNat) : lexLe A B ∨ lexLe B A := by
  rcases lt_trichotomy (lexP A) (lexP B) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (lexQ A) (lexQ B) with hq | hq
    · exact Or.inl (Or.inr ⟨heq, hq⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hq⟩)
  · exact Or.inr (Or.inl hgt)

lemma lexLe_p_le {A B : FinCofinNat} (h : lexLe A B) : lexP A ≤ lexP B := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Nonnegativity: `∅ ≼ A` for every event `A`. -/
theorem lexLe_bot (A : FinCofinNat) : lexLe ⊥ A := by
  rw [lexLe, lexP_bot, lexQ_bot]
  rcases lt_or_eq_of_le (lexP_nonneg A) with hpos | hzero
  · exact Or.inl hpos
  · right
    refine ⟨hzero, ?_⟩
    dsimp [lexQ]
    split_ifs <;> norm_num

/-- Nontriviality: `∅ ≺ ℕ`. -/
theorem lexLt_bot_top : lexLt ⊥ ⊤ := by
  refine ⟨lexLe_bot ⊤, ?_⟩
  intro h
  have hp := lexLe_p_le h
  rw [lexP_bot, lexP_top] at hp
  linarith

/-- Strict step `∅ ≺ {0}`. -/
theorem lexLt_bot_zero : lexLt ⊥ (FinCofinNat.singleton 0) := by
  constructor
  · exact lexLe_bot _
  · intro h
    rcases h with hlt | ⟨_, hq⟩
    · rw [lexP_singleton_zero, lexP_bot] at hlt
      linarith
    · rw [lexQ_singleton_zero, lexQ_bot] at hq
      linarith

/-- Strict step `{0} ≺ {n}` for every `n ≥ 1`. -/
theorem lexLt_zero_singleton {n : ℕ} (hn : 1 ≤ n) :
    lexLt (FinCofinNat.singleton 0) (FinCofinNat.singleton n) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  constructor
  · left
    rw [lexP_singleton_zero, lexP_singleton_pos hn]
    exact hpos
  · intro h
    have hp := lexLe_p_le h
    rw [lexP_singleton_zero, lexP_singleton_pos hn] at hp
    linarith

private lemma finset_sum_tsum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' x : ℕ, f i x) = ∑' x : ℕ, ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Summable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_s : Summable (fun x : ℕ => ∑ i ∈ s, f i x) :=
      summable_sum hfs
    rw [Finset.sum_insert ha, ih hfs, ← hfa.tsum_add hsum_s]
    refine tsum_congr fun x => ?_
    rw [Finset.sum_insert ha]

/-- Additivity of `lexP` under pointwise equality of indicator sums. -/
lemma sum_lexP_eq_of_indicator_eq {m : ℕ} (a b : Fin m → FinCofinNat)
    (hind : ∀ x : ℕ,
      (∑ i : Fin m, if x ∈ (a i).1 then (1 : ℝ) else 0) =
      (∑ i : Fin m, if x ∈ (b i).1 then (1 : ℝ) else 0)) :
    (∑ i : Fin m, lexP (a i)) = ∑ i : Fin m, lexP (b i) := by
  dsimp [lexP]
  rw [finset_sum_tsum Finset.univ _ (fun i _ => summable_lexTerm (a i).1),
      finset_sum_tsum Finset.univ _ (fun i _ => summable_lexTerm (b i).1)]
  refine tsum_congr fun x => ?_
  have hfactor : ∀ c : Fin m → FinCofinNat,
      (∑ i : Fin m, if x ∈ (c i).1 then lexWeight x else 0) =
      (∑ i : Fin m, if x ∈ (c i).1 then (1 : ℝ) else 0) * lexWeight x := by
    intro c
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hfactor a, hfactor b, hind x]

/-- Additivity of `lexQ` under pointwise equality of indicator sums. -/
lemma sum_lexQ_eq_of_indicator_eq {m : ℕ} (a b : Fin m → FinCofinNat)
    (hind : ∀ x : ℕ,
      (∑ i : Fin m, if x ∈ (a i).1 then (1 : ℝ) else 0) =
      (∑ i : Fin m, if x ∈ (b i).1 then (1 : ℝ) else 0)) :
    (∑ i : Fin m, lexQ (a i)) = ∑ i : Fin m, lexQ (b i) :=
  hind 0

/-- Scott's finite cancellation axiom holds for the lexicographic order on
    `FinCofinNat`: if `∑ 1_{a_i} = ∑ 1_{b_i}` pointwise and `a_i ≼ b_i`
    for all `i ≠ k`, then `b_k ≼ a_k`. -/
theorem lex_finite_cancellation {m : ℕ} (a b : Fin m → FinCofinNat) (k : Fin m)
    (hind : ∀ x : ℕ,
      (∑ i : Fin m, if x ∈ (a i).1 then (1 : ℝ) else 0) =
      (∑ i : Fin m, if x ∈ (b i).1 then (1 : ℝ) else 0))
    (hpre : ∀ i : Fin m, i ≠ k → lexLe (a i) (b i)) :
    lexLe (b k) (a k) := by
  have hsumP := sum_lexP_eq_of_indicator_eq a b hind
  have hsumQ := sum_lexQ_eq_of_indicator_eq a b hind
  have hkP : lexP (a k) + ∑ i ∈ Finset.univ.erase k, lexP (a i) =
      lexP (b k) + ∑ i ∈ Finset.univ.erase k, lexP (b i) := by
    rw [Finset.add_sum_erase Finset.univ (fun i => lexP (a i)) (Finset.mem_univ k),
        Finset.add_sum_erase Finset.univ (fun i => lexP (b i)) (Finset.mem_univ k)]
    exact hsumP
  have hleP : ∀ i ∈ Finset.univ.erase k, lexP (a i) ≤ lexP (b i) := by
    intro i hi
    exact lexLe_p_le (hpre i (Finset.ne_of_mem_erase hi))
  by_cases hstrict : ∃ i ∈ Finset.univ.erase k, lexP (a i) < lexP (b i)
  · rcases hstrict with ⟨j, hj, hjlt⟩
    have hsumlt : ∑ i ∈ Finset.univ.erase k, lexP (a i) <
        ∑ i ∈ Finset.univ.erase k, lexP (b i) :=
      Finset.sum_lt_sum hleP ⟨j, hj, hjlt⟩
    exact Or.inl (by linarith)
  · push Not at hstrict
    have heqP : ∀ i ∈ Finset.univ.erase k, lexP (a i) = lexP (b i) := by
      intro i hi
      exact le_antisymm (hleP i hi) (hstrict i hi)
    have hsumP_eq : ∑ i ∈ Finset.univ.erase k, lexP (a i) =
        ∑ i ∈ Finset.univ.erase k, lexP (b i) :=
      Finset.sum_congr rfl heqP
    have hpk : lexP (b k) = lexP (a k) := by linarith
    have hkQ : lexQ (a k) + ∑ i ∈ Finset.univ.erase k, lexQ (a i) =
        lexQ (b k) + ∑ i ∈ Finset.univ.erase k, lexQ (b i) := by
      rw [Finset.add_sum_erase Finset.univ (fun i => lexQ (a i)) (Finset.mem_univ k),
          Finset.add_sum_erase Finset.univ (fun i => lexQ (b i)) (Finset.mem_univ k)]
      exact hsumQ
    have hleQ : ∀ i ∈ Finset.univ.erase k, lexQ (a i) ≤ lexQ (b i) := by
      intro i hi
      rcases hpre i (Finset.ne_of_mem_erase hi) with hlt | ⟨_, hq⟩
      · exfalso
        have := heqP i hi
        linarith
      · exact hq
    have hsumQ_le : ∑ i ∈ Finset.univ.erase k, lexQ (a i) ≤
        ∑ i ∈ Finset.univ.erase k, lexQ (b i) :=
      Finset.sum_le_sum hleQ
    exact Or.inr ⟨hpk, by linarith⟩

/-- An exact (agreeing) finitely additive probability representation of a
    comparative probability relation `R` on a Boolean algebra `B`. -/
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

/-- Wakker (1981) illustration: the first coordinate `lexP` is an
    almost-agreeing finitely additive probability measure for `lexLe`. -/
theorem lexP_almost_agreeing :
    IsAlmostAgreeingFinitelyAdditiveProb lexP lexLe where
  prob_bot := lexP_bot
  prob_top := lexP_top
  prob_nonneg := lexP_nonneg
  prob_disjoint := fun _ _ h => lexP_disjoint_sup h
  almost_agrees := fun _ _ h => lexLe_p_le h

/-- Counterexample to exact representation on infinite Boolean algebras:
    `lexLe` on the finite-cofinite algebra `FinCofinNat` satisfies
    nontriviality, nonnegativity, and Scott's finite cancellation axiom, yet
    admits no exact (agreeing) finitely additive probability measure. -/
theorem no_exact_prob_of_lex :
    ¬ ∃ μ : FinCofinNat → ℝ, IsExactFinitelyAdditiveProb μ lexLe := by
  rintro ⟨μ, hμ⟩
  have hlt_of_lexLt : ∀ {A B}, lexLt A B → μ A < μ B := by
    intro A B hAB
    have hle : μ A ≤ μ B := (hμ.agrees_iff A B).mp hAB.1
    have hnot : ¬ μ B ≤ μ A := fun h => hAB.2 ((hμ.agrees_iff B A).mpr h)
    linarith
  have h0_pos : 0 < μ (FinCofinNat.singleton 0) := by
    have h := hlt_of_lexLt lexLt_bot_zero
    rw [hμ.prob_bot] at h
    exact h
  have h_gt_zero : ∀ n : ℕ, 1 ≤ n → μ (FinCofinNat.singleton 0) < μ (FinCofinNat.singleton n) :=
    fun n hn => hlt_of_lexLt (lexLt_zero_singleton hn)
  have hblock_ge : ∀ N : ℕ,
      (N : ℝ) * μ (FinCofinNat.singleton 0) ≤ μ (FinCofinNat.initBlock N) := by
    intro N
    induction N with
    | zero =>
      rw [Nat.cast_zero, zero_mul, FinCofinNat.initBlock_zero, hμ.prob_bot]
    | succ N ih =>
      rw [FinCofinNat.initBlock_succ,
          hμ.prob_disjoint _ _ (FinCofinNat.disjoint_initBlock_singleton N)]
      have hstep : μ (FinCofinNat.singleton 0) < μ (FinCofinNat.singleton (N + 1)) :=
        h_gt_zero (N + 1) (Nat.succ_pos N)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / μ (FinCofinNat.singleton 0))
  have hN_gt : 1 < (N : ℝ) * μ (FinCofinNat.singleton 0) := by
    have := (div_lt_iff₀ h0_pos).mp hN
    linarith
  have hblock_le_one : μ (FinCofinNat.initBlock N) ≤ 1 := by
    have hdisj : Disjoint (FinCofinNat.initBlock N) (FinCofinNat.initBlock N)ᶜ :=
      disjoint_compl_right
    have hsup : FinCofinNat.initBlock N ⊔ (FinCofinNat.initBlock N)ᶜ = ⊤ :=
      sup_compl_eq_top
    have hsum := hμ.prob_disjoint _ _ hdisj
    rw [hsup, hμ.prob_top] at hsum
    have hcomp := hμ.prob_nonneg (FinCofinNat.initBlock N)ᶜ
    linarith
  have hge := hblock_ge N
  linarith


/-- The finite-cofinite Boolean algebra `FinCofinNat` is infinite (the
    singletons `{n}` are pairwise distinct). -/
theorem infinite_finCofinNat : Infinite FinCofinNat :=
  Infinite.of_injective FinCofinNat.singleton fun _ _ h =>
    Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)

/-- Bundled counterexample theorem: `FinCofinNat` is an infinite Boolean
    algebra equipped with a total preorder `lexLe` satisfying nonnegativity,
    nontriviality, and Scott's finite cancellation axiom, which admits an
    almost-agreeing finitely additive probability measure (`lexP`) yet admits
    no exact finitely additive probability representation. -/
theorem lex_counterexample_main :
    Infinite FinCofinNat ∧
    (∀ A : FinCofinNat, lexLe A A) ∧
    (∀ A B C : FinCofinNat, lexLe A B → lexLe B C → lexLe A C) ∧
    (∀ A B : FinCofinNat, lexLe A B ∨ lexLe B A) ∧
    (∀ A : FinCofinNat, lexLe ⊥ A) ∧
    lexLt ⊥ ⊤ ∧
    (∀ {m : ℕ} (a b : Fin m → FinCofinNat) (k : Fin m),
      (∀ x : ℕ,
        (∑ i : Fin m, if x ∈ (a i).1 then (1 : ℝ) else 0) =
        (∑ i : Fin m, if x ∈ (b i).1 then (1 : ℝ) else 0)) →
      (∀ i : Fin m, i ≠ k → lexLe (a i) (b i)) →
      lexLe (b k) (a k)) ∧
    (∃ μ : FinCofinNat → ℝ, IsAlmostAgreeingFinitelyAdditiveProb μ lexLe) ∧
    (¬ ∃ μ : FinCofinNat → ℝ, IsExactFinitelyAdditiveProb μ lexLe) :=
  ⟨infinite_finCofinNat,
   lexLe_refl,
   fun _ _ _ h1 h2 => lexLe_trans h1 h2,
   lexLe_total,
   lexLe_bot,
   lexLt_bot_top,
   fun a b k hind hpre => lex_finite_cancellation a b k hind hpre,
   ⟨lexP, lexP_almost_agreeing⟩,
   no_exact_prob_of_lex⟩

end Course21410
