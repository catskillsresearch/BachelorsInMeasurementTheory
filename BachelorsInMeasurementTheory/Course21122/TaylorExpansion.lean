module

import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

namespace Course21122Taylor

/-! ### Truncated expansions of the factors

Following the note: expand $\sin(t^2)$ and $1/(1+t^2)$ around $t=0$,
multiply through degree $8$, then integrate term by term. -/

/-- Truncation of $\sin(t^2) = t^2 - t^6/6 + O(t^{10})$. -/
def sinTrunc (t : ℝ) : ℝ := t ^ 2 - t ^ 6 / 6

#check sinTrunc

/-- Next term in $\sin(t^2)$ after `sinTrunc`: $t^{10}/120$. -/
def sinNextTerm (t : ℝ) : ℝ := t ^ 10 / 120

#check sinNextTerm

/-- Sin truncation through the $t^{10}$ term. -/
def sinTrunc10 (t : ℝ) : ℝ := sinTrunc t + sinNextTerm t

#check sinTrunc10

/-- Truncation of $1/(1+t^2) = 1 - t^2 + t^4 - t^6 + O(t^8)$. -/
def geomTrunc (t : ℝ) : ℝ := 1 - t ^ 2 + t ^ 4 - t ^ 6

#check geomTrunc

/-- Next geometric term after `geomTrunc`: $t^8$. -/
def geomNextTerm (t : ℝ) : ℝ := t ^ 8

#check geomNextTerm

/-- Geometric truncation through degree $8$. -/
def geomTrunc8 (t : ℝ) : ℝ := geomTrunc t + geomNextTerm t

#check geomTrunc8

/-- Exact product of the two factor truncations (still includes degree $\ge 10$). -/
def productExact (t : ℝ) : ℝ := sinTrunc t * geomTrunc t

#check productExact

/-- Terms of degree $\ge 10$ in the exact product:
$-\frac16 t^{10} + \frac16 t^{12}$. -/
def productTail (t : ℝ) : ℝ := -(1 / 6) * t ^ 10 + (1 / 6) * t ^ 12

#check productTail

/-- Degree-8 truncation of the product:
$t^2 - t^4 + \frac56 t^6 - \frac56 t^8$. -/
def gTrunc (t : ℝ) : ℝ :=
  t ^ 2 - t ^ 4 + (5 / 6) * t ^ 6 - (5 / 6) * t ^ 8

#check gTrunc

/-- Expanding the product recovers the claimed degree-8 polynomial plus
an explicit $O(t^{10})$ remainder. -/
theorem productExact_eq (t : ℝ) :
    productExact t = gTrunc t + productTail t := by
  simp [productExact, sinTrunc, geomTrunc, gTrunc, productTail]
  ring

#check productExact_eq

/-- Multiplying truncations and discarding degree $\ge 10$ yields `gTrunc`. -/
theorem product_trunc_eq (t : ℝ) :
    productExact t - productTail t = gTrunc t := by
  rw [productExact_eq]
  ring

#check product_trunc_eq

/-! ### Term-by-term integration

Each monomial $c\,t^n$ in `gTrunc` integrates from $0$ to $x$ as
$c\,x^{n+1}/(n+1)$. -/

/-- Formal indefinite integral of a monomial $c\,t^n$, evaluated at $x$
(vanishing at $0$). -/
def integrateMonomial (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  c * x ^ (n + 1) / (n + 1)

#check integrateMonomial

/-- Degree-9 polynomial obtained by integrating `gTrunc` term by term. -/
def T9 (x : ℝ) : ℝ :=
  integrateMonomial 1 2 x +
    integrateMonomial (-1) 4 x +
    integrateMonomial (5 / 6) 6 x +
    integrateMonomial (-(5 / 6)) 8 x

#check T9

/-- Unfolded form of the term-by-term integral. -/
theorem T9_eq_sum (x : ℝ) :
    T9 x =
      x ^ 3 / 3 - x ^ 5 / 5 + (5 / 6) * (x ^ 7 / 7) - (5 / 6) * (x ^ 9 / 9) := by
  simp [T9, integrateMonomial]
  ring

#check T9_eq_sum

/-- Integrating the $t^6$ coefficient: $\frac56 / 7 = \frac5{42}$. -/
theorem integrate_coeff_t6 : (5 / 6 : ℝ) / 7 = 5 / 42 := by norm_num

#check integrate_coeff_t6

/-- Integrating the $t^8$ coefficient: $\frac56 / 9 = \frac5{54}$. -/
theorem integrate_coeff_t8 : (5 / 6 : ℝ) / 9 = 5 / 54 := by norm_num

#check integrate_coeff_t8

/-- Simplifying the integrated coefficients recovers the form in the note:
$\frac{x^3}{3} - \frac{x^5}{5} + \frac{5}{42}x^7 - \frac{5}{54}x^9$. -/
theorem T9_simplified (x : ℝ) :
    T9 x = x ^ 3 / 3 - x ^ 5 / 5 + 5 * x ^ 7 / 42 - 5 * x ^ 9 / 54 := by
  rw [T9_eq_sum]
  have h6 : (5 / 6 : ℝ) * (x ^ 7 / 7) = 5 * x ^ 7 / 42 := by
    calc
      (5 / 6 : ℝ) * (x ^ 7 / 7) = ((5 / 6) / 7) * x ^ 7 := by ring
      _ = (5 / 42) * x ^ 7 := by rw [integrate_coeff_t6]
      _ = 5 * x ^ 7 / 42 := by ring
  have h8 : (5 / 6 : ℝ) * (x ^ 9 / 9) = 5 * x ^ 9 / 54 := by
    calc
      (5 / 6 : ℝ) * (x ^ 9 / 9) = ((5 / 6) / 9) * x ^ 9 := by ring
      _ = (5 / 54) * x ^ 9 := by rw [integrate_coeff_t8]
      _ = 5 * x ^ 9 / 54 := by ring
  rw [h6, h8]

#check T9_simplified

end Course21122Taylor
