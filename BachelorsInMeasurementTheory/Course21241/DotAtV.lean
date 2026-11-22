module

public import BachelorsInMeasurementTheory.Course21241.PointV
public import BachelorsInMeasurementTheory.Course21241.SeparatingU
public import BachelorsInMeasurementTheory.Course21241.Separation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

open BigOperators Matrix
open Finset

namespace Course21241

theorem dot_u_v_sum :
    dot u v = ∑ i : Fin 3, u i * v i := rfl

#check dot_u_v_sum

theorem dot_u_v_expansion :
    dot u v = (1 : ℝ) * (-1) + 0 * 1 + 0 * 1 := by
  simp [dot, dotProduct, Fin.sum_univ_three, u_zero, u_one, u_two,
    v_zero, v_one, v_two]

#check dot_u_v_expansion

theorem dot_u_v_eval : dot u v = -1 := by
  rw [dot_u_v_expansion]
  ring

#check dot_u_v_eval

theorem dot_u_v_neg : dot u v < 0 := by
  rw [dot_u_v_eval]
  norm_num

#check dot_u_v_neg

end Course21241
