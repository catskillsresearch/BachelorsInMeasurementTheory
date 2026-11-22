module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

open Filter Topology

namespace Course21355

noncomputable section

/-- Monotone Convergence: a nondecreasing sequence bounded above converges
    to the supremum of its range. -/
theorem monotone_convergence_nondec {a : ℕ → ℝ} (hmono : Monotone a)
    (hbdd : BddAbove (Set.range a)) :
    Tendsto a atTop (𝓝 (sSup (Set.range a))) :=
  tendsto_atTop_isLUB hmono (isLUB_csSup (Set.range_nonempty a) hbdd)

#check monotone_convergence_nondec

/-- A nonincreasing sequence bounded below converges to the infimum of its range. -/
theorem monotone_convergence_noninc {a : ℕ → ℝ} (hanti : Antitone a)
    (hbdd : BddBelow (Set.range a)) :
    Tendsto a atTop (𝓝 (sInf (Set.range a))) :=
  tendsto_atTop_isGLB hanti (isGLB_csInf (Set.range_nonempty a) hbdd)

#check monotone_convergence_noninc

end

end Course21355
