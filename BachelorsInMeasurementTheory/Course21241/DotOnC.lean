module

public import BachelorsInMeasurementTheory.Course21241.SeparatingU
public import BachelorsInMeasurementTheory.Course21241.Separation

@[expose] public section

open BigOperators Matrix
open Finset

namespace Course21241

theorem dot_u_c_sum (c : V) :
    dot u c = ∑ i : Fin 3, u i * c i := rfl

#check dot_u_c_sum

theorem dot_u_c_expansion (c : V) :
    dot u c = (1 : ℝ) * c 0 + 0 * c 1 + 0 * c 2 := by
  simp [dot, dotProduct, Fin.sum_univ_three, u_zero, u_one, u_two]

#check dot_u_c_expansion

theorem dot_u_c_eq_coord (c : V) :
    dot u c = c 0 := by
  rw [dot_u_c_expansion]
  ring

#check dot_u_c_eq_coord

theorem dot_u_c_nonneg (c : V) (hc : c ∈ C) :
    0 ≤ dot u c := by
  rw [dot_u_c_eq_coord]
  exact hc 0

#check dot_u_c_nonneg

end Course21241
