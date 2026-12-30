module

public import BachelorsInMeasurementTheory.Course21321.Theorem12
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped BigOperators Classical

namespace Course21321

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Clearing-fractions step used in the proof of Scott's Theorem 1.2, forward
direction: rational non-cancellation implies the combinatorial
finite-cancellation axiom. This is not Scott's Theorem 1.3, which characterizes
realizability of a binary relation on a finite rational set by conditions (5)
and (6) and is not formalized here. -/
theorem CombinatorialNoCancellation.of_noCancellation {P : ScottPair ℚ V}
    [hrat : NoCancellation P] : CombinatorialNoCancellation P where
  no_cancel n m hm_pos hsum := by
    have hc : ∀ x ∈ P.X, 0 ≤ (n x : ℚ) := fun x _ => Nat.cast_nonneg (n x)
    have hd : ∀ y ∈ P.Y, 0 ≤ (m y : ℚ) := fun y _ => Nat.cast_nonneg (m y)
    have hd_sum : (0 : ℚ) < ∑ y ∈ P.Y, (m y : ℚ) := by
      have hpos : (0 : ℚ) < ((∑ y ∈ P.Y, m y : ℕ) : ℚ) := Nat.cast_pos.mpr hm_pos
      rwa [Nat.cast_sum] at hpos
    exact hrat.no_cancel (fun x => (n x : ℚ)) (fun y => (m y : ℚ)) hc hd hd_sum hsum

#check CombinatorialNoCancellation.of_noCancellation

private lemma rat_mul_nat_of_dvd {q : ℚ} (hq : 0 ≤ q) {D : ℕ} (hdvd : q.den ∣ D) :
    (((D / q.den) * q.num.toNat : ℕ) : ℚ) = (D : ℚ) * q := by
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hD_eq : (D / q.den) * q.den = D := Nat.div_mul_cancel hdvd
  have hnum_int : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg hnum_nonneg]
  have hnum_cast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    simpa only [Int.cast_natCast] using hnum_int
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hcast : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast hD_eq
  rw [Nat.cast_mul, hnum_cast]
  calc
    ((D / q.den : ℕ) : ℚ) * (q.num : ℚ)
        = (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
          field_simp [hden_ne]
    _ = (D : ℚ) * q := by rw [hcast, ← hq_eq]

/-- Clearing-fractions step used in the proof of Scott's Theorem 1.2, converse
direction: the combinatorial finite-cancellation axiom implies rational
non-cancellation by clearing denominators. -/
theorem NoCancellation.of_combinatorial {P : ScottPair ℚ V}
    [hcomb : CombinatorialNoCancellation P] : NoCancellation P where
  no_cancel c d hc hd hd_pos hsum := by
    let DX : ℕ := ∏ x ∈ P.X, (c x).den
    let DY : ℕ := ∏ y ∈ P.Y, (d y).den
    let D : ℕ := DX * DY
    have hDX_pos : 0 < DX := Finset.prod_pos fun x _ => (c x).pos
    have hDY_pos : 0 < DY := Finset.prod_pos fun y _ => (d y).pos
    have hD_pos : 0 < D := Nat.mul_pos hDX_pos hDY_pos
    let n : V → ℕ := fun x => (D / (c x).den) * (c x).num.toNat
    let m : V → ℕ := fun y => (D / (d y).den) * (d y).num.toNat
    have hn_eq : ∀ x ∈ P.X, (n x : ℚ) = (D : ℚ) * c x := by
      intro x hx
      have hdvd : (c x).den ∣ D := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hx) DY
      exact rat_mul_nat_of_dvd (hc x hx) hdvd
    have hm_eq : ∀ y ∈ P.Y, (m y : ℚ) = (D : ℚ) * d y := by
      intro y hy
      have hdvd : (d y).den ∣ D := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hy) DX
      exact rat_mul_nat_of_dvd (hd y hy) hdvd
    have hm_sum_pos : 0 < ∑ y ∈ P.Y, m y := by
      have hrat_pos : (0 : ℚ) < ((∑ y ∈ P.Y, m y : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        have hsum_eq : (∑ y ∈ P.Y, (m y : ℚ)) = (D : ℚ) * ∑ y ∈ P.Y, d y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y hy => hm_eq y hy
        rw [hsum_eq]
        exact mul_pos (Nat.cast_pos.mpr hD_pos) hd_pos
      exact Nat.cast_pos.mp hrat_pos
    have hcomb_sum :
        (∑ x ∈ P.X, (n x : ℚ) • x) + (∑ y ∈ P.Y, (m y : ℚ) • y) = 0 := by
      have hX : ∑ x ∈ P.X, (n x : ℚ) • x = (D : ℚ) • ∑ x ∈ P.X, c x • x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hn_eq x hx, mul_smul]
      have hY : ∑ y ∈ P.Y, (m y : ℚ) • y = (D : ℚ) • ∑ y ∈ P.Y, d y • y := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hm_eq y hy, mul_smul]
      rw [hX, hY, ← smul_add, hsum, smul_zero]
    exact hcomb.no_cancel n m hm_sum_pos hcomb_sum

#check NoCancellation.of_combinatorial

/-- Equivalence over `ℚ` of rational non-cancellation and combinatorial finite
cancellation, the clearing-fractions step in the proof of Scott's Theorem 1.2.
Scott's Theorem 1.3 is a different statement and is not formalized here. -/
theorem noCancellation_iff_combinatorial (P : ScottPair ℚ V) :
    NoCancellation P ↔ CombinatorialNoCancellation P :=
  ⟨fun h => @CombinatorialNoCancellation.of_noCancellation V _ _ P h,
   fun h => @NoCancellation.of_combinatorial V _ _ P h⟩

#check noCancellation_iff_combinatorial

end Course21321
