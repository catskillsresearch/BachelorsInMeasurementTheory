module

public import BachelorsInMeasurementTheory.Course21410.Measure
import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

open scoped BigOperators Classical

namespace Course21410

def w4 : Fin 4 → ℝ
  | 0 => 0.1
  | 1 => 0.2
  | 2 => 0.3
  | 3 => 0.4

#check w4

lemma w4_nonneg : ∀ x : Fin 4, 0 ≤ w4 x := by
  intro x
  fin_cases x <;> norm_num [w4]

#check w4_nonneg

lemma w4_sum : ∑ x : Fin 4, w4 x = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [w4]

#check w4_sum

noncomputable def μ4 : FinitelyAdditiveMeasure (Fin 4) :=
  measureOfWeights w4 w4_nonneg w4_sum

#check μ4

def setA : Set (Fin 4) := {0, 1}

#check setA
def setB : Set (Fin 4) := {1, 2, 3}

#check setB

theorem example_probA : μ4.prob setA = 0.3 := by
  dsimp [μ4, measureOfWeights, setA]
  rw [Fin.sum_univ_four]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  norm_num [w4]

#check example_probA

theorem example_probB : μ4.prob setB = 0.9 := by
  dsimp [μ4, measureOfWeights, setB]
  rw [Fin.sum_univ_four]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  norm_num [w4]

#check example_probB

theorem example_prob_inter : μ4.prob (setA ∩ setB) = 0.2 := by
  dsimp [μ4, measureOfWeights, setA, setB]
  rw [Fin.sum_univ_four]
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  norm_num [w4]

#check example_prob_inter

theorem example_prob_union : μ4.prob (setA ∪ setB) = 1.0 := by
  dsimp [μ4, measureOfWeights, setA, setB]
  rw [Fin.sum_univ_four]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
  norm_num [w4]

#check example_prob_union

theorem example_inclusion_exclusion :
    μ4.prob (setA ∪ setB) + μ4.prob (setA ∩ setB) = μ4.prob setA + μ4.prob setB := by
  rw [example_prob_union, example_prob_inter, example_probA, example_probB]
  norm_num

#check example_inclusion_exclusion

end Course21410
