module

public import BachelorsInMeasurementTheory.Course21410.PositiveExtension
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Course21410

variable {B : Type*} [BooleanAlgebra B]

/-- Restriction of a Stone-space functional back to `B`. -/
noncomputable def restrictToB (Λ : StoneFunctional B) : B → ℝ :=
  fun a => Λ (stoneIndicator a)

#check restrictToB

lemma stoneIndicator_top : stoneIndicator (⊤ : B) = fun _ => 1 := by
  ext U
  dsimp [stoneIndicator]
  simp [U.2.mem_top]

lemma stoneIndicator_bot : stoneIndicator (⊥ : B) = 0 := by
  ext U
  dsimp [stoneIndicator]
  simp [U.2.not_mem_bot]

lemma mem_ultrafilter_sup_iff {U : Stone B} {a b : B} :
    a ⊔ b ∈ U.1 ↔ a ∈ U.1 ∨ b ∈ U.1 := by
  constructor
  · intro hab
    by_contra h
    push Not at h
    have ha' : aᶜ ∈ U.1 := (U.2.mem_or a).resolve_left h.1
    have hb' : bᶜ ∈ U.1 := (U.2.mem_or b).resolve_left h.2
    have hcomp : (a ⊔ b)ᶜ ∈ U.1 := by
      rw [compl_sup]
      exact U.2.mem_inf ha' hb'
    have hbot : ⊥ ∈ U.1 := by
      have hinf : (a ⊔ b) ⊓ (a ⊔ b)ᶜ ∈ U.1 := U.2.mem_inf hab hcomp
      rwa [inf_compl_eq_bot] at hinf
    exact U.2.not_mem_bot hbot
  · rintro (ha | hb)
    · exact U.2.upward ha le_sup_left
    · exact U.2.upward hb le_sup_right

lemma stoneIndicator_disjoint_sup {a b : B} (h : Disjoint a b) :
    stoneIndicator (a ⊔ b) = stoneIndicator a + stoneIndicator b := by
  ext U
  dsimp [stoneIndicator]
  have hab_bot : a ⊓ b = ⊥ := disjoint_iff.mp h
  by_cases ha : a ∈ U.1
  · have hb : b ∉ U.1 := by
      intro hb
      have hinf : a ⊓ b ∈ U.1 := U.2.mem_inf ha hb
      rw [hab_bot] at hinf
      exact U.2.not_mem_bot hinf
    have hsup : a ⊔ b ∈ U.1 := mem_ultrafilter_sup_iff.mpr (Or.inl ha)
    simp [ha, hb, hsup]
  · by_cases hb : b ∈ U.1
    · have hsup : a ⊔ b ∈ U.1 := mem_ultrafilter_sup_iff.mpr (Or.inr hb)
      simp [ha, hb, hsup]
    · have hsup : a ⊔ b ∉ U.1 := by
        intro hsup
        rcases mem_ultrafilter_sup_iff.mp hsup with h' | h'
        · exact ha h'
        · exact hb h'
      simp [ha, hb, hsup]

theorem restrict_top (Λ : StoneFunctional B)
    (h1 : Λ (fun _ => 1) = 1) :
    restrictToB Λ ⊤ = 1 := by
  dsimp [restrictToB]
  simpa [stoneIndicator_top] using h1

#check restrict_top

theorem restrict_bot (Λ : StoneFunctional B) :
    restrictToB Λ ⊥ = 0 := by
  dsimp [restrictToB]
  simp [stoneIndicator_bot]

#check restrict_bot

theorem restrict_disjoint_sup (Λ : StoneFunctional B) {a b : B} (h : Disjoint a b) :
    restrictToB Λ (a ⊔ b) = restrictToB Λ a + restrictToB Λ b := by
  dsimp [restrictToB]
  rw [stoneIndicator_disjoint_sup h, map_add]

#check restrict_disjoint_sup

theorem restrict_mono (Λ : StoneFunctional B) {R : B → B → Prop}
    (hR : AgreesWith Λ R) {a b : B} (hab : R a b) :
    restrictToB Λ a ≤ restrictToB Λ b := by
  have := hR a b hab
  dsimp [restrictToB, preferenceDiff] at this ⊢
  simpa [map_sub, sub_nonneg] using this

#check restrict_mono

end Course21410
