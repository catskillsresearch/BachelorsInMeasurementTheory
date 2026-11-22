module

public import BachelorsInMeasurementTheory.Course21241.Space
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

open BigOperators

namespace Course21241

/-- Standard primal basis vectors of V. -/
def e (i : Fin 3) : V := Pi.single i 1

#check e

/-- Every vector \(x \in V\) expands uniquely in the primal basis. -/
theorem vector_eq_sum (x : V) :
    x = ∑ i : Fin 3, x i • e i := by
  ext j
  simp [e, Pi.single_apply, smul_eq_mul, Finset.sum_ite_eq]

#check vector_eq_sum

/-- The basis vectors \(\{e\,0, e\,1, e\,2\}\) are linearly independent. -/
theorem e_linearIndependent :
    LinearIndependent ℝ e :=
  Pi.linearIndependent_single_one (Fin 3) ℝ

#check e_linearIndependent

end Course21241
