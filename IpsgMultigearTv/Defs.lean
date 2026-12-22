module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace IpsgMultigearTv

open Filter Finset
open scoped Topology BigOperators

def geom (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, x ^ i
def tri (x : ℝ) (r : ℕ) : ℝ := ∑ i ∈ Finset.range (r + 1), geom x (i + 1)

noncomputable def rho (k : ℕ) (x : ℝ) : ℝ := (1 - x) ^ k / (1 - (1 - x) ^ k)
noncomputable def a (x : ℝ) : ℝ := -Real.log x
noncomputable def h (k : ℕ) (x : ℝ) : ℝ := max (Real.log (rho k x)) 0

noncomputable def exponent (k : ℕ) (p q : ℝ) : ℝ :=
  |h k p * a q - h k q * a p| / (h k p + h k q + (k : ℝ) * (a p + a q))

noncomputable def firstLimit (k : ℕ) (q : ℝ) : ℝ := (a q - h k q) / ((k : ℝ) + 1)

noncomputable def N (x : ℝ) : ℝ := Real.log (1 + x + x ^ 2)
noncomputable def D (x : ℝ) : ℝ := Real.log (1 + x)
noncomputable def H (x : ℝ) : ℝ := N x / D x

def F (d f t : ℝ) : ℝ := d + t * (f - d)
def G (d g t : ℝ) : ℝ := d - t * (d - g)
noncomputable def mgRate (a b d f g t : ℝ) : ℝ :=
  (b * F d f t + a * G d g t) / (2 * (b + G d g t))
noncomputable def SA (a b d : ℝ) : ℝ := d * (a + b) / (2 * a)
noncomputable def BOS (d : ℝ) : ℝ := d / 2

noncomputable def scaledA (x : ℝ) (m : ℕ) : ℝ := x ^ m * tri (rho 4 x) m
def scaledB (x : ℝ) (m : ℕ) : ℝ := x * geom x m
noncomputable def phase (x : ℝ) (m : ℕ) : ℝ := scaledA x m / (scaledA x m + scaledB x m)
noncomputable def low (m : ℕ) : ℝ := 1 / ((m : ℝ) * 4 ^ m)
noncomputable def high (m : ℕ) : ℝ := (m : ℝ) / 4 ^ m

end IpsgMultigearTv
