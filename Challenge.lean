module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Constructive Deterministic Finite-Memory Hypothesis Testing: `IPSG` `ln 4 / 5` Rate, Multi-Gear StrictDomination, and Stationary Total-Variation Phase Jump

Standalone constructive companion to `PALOMAR-2026-12-21-000016`, formalizing the Interleaved
 Phrase-Sync Gear (`IPSG`) asymptotic exponent `ln k / (k + 1)` peaking at `k* = 4` (`ln 4 / 5`),
strict `Multi-Gear (v = 2)` domination over the Shubert–Anderson and Berg–Ordentlich–Shayevitz
benchmarks, and the `4^{-m}` stationary phase transition (`phase(low m) - phase(high m) → 1`)
addressing Shayevitz's stationary total-variation sensitivity question.
-/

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


/-- Iterated small-noise limits of the `k`-phrase `IPSG` deterministic hypothesis-testing exponent
converging to `ln k / (k + 1)` as `p → 0⁺` then `q → 0⁺`. -/
theorem ipsg_iterated_exponent_limits (k : ℕ) (hk : 0 < k) :
    (∀ q : ℝ, 0 < q → q < 1 →
      Tendsto (fun p : ℝ => exponent k p q) (𝓝[>] 0) (𝓝 (firstLimit k q))) ∧
    Tendsto (firstLimit k) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log k / ((k : ℝ) + 1))) := by
  sorry

/-- Exact integer optimization of `ln k / (k + 1)` over all `k ≥ 2`, uniquely attained at `k = 4`
with optimal asymptotic rate `ln 4 / 5`. -/
theorem ipsg_optimal_gear_four :
    (∀ k : ℕ, 2 ≤ k → Real.log (k : ℝ) / ((k : ℝ) + 1) ≤ Real.log 4 / 5) ∧
    Real.log ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1) = Real.log 4 / 5 ∧
    Tendsto (firstLimit 4) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 4 / 5)) := by
  sorry

/-- Strict convexity/chord inequality `N(u) D(w) < N(w) D(u)` (`H(u) < H(w)`) for the `v = 2`
Multi-Gear log-polynomial ratio across `0 < u ≤ 1` and `u < w`. -/
theorem multigear_log_chord_strict (u w : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    N u * D w < N w * D u ∧ H u < H w := by
  sorry

/-- Strict Multi-Gear (`v = 2`) exponent hierarchy `BOS(d) < SA(a, b, d) < mgRate(a, b, d, f, g, t)`
strictly exceeding both Berg–Ordentlich–Shayevitz (`d / 2`) and Shubert–Anderson. -/
theorem multigear_strictly_beats_sa_and_bos (u w : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      let a := N w
      let b := N u
      let d := a - b
      let f := d + D u
      let g := d - D w
      0 < G d g t ∧ BOS d < SA a b d ∧ SA a b d < mgRate a b d f g t := by
  sorry

/-- Exponential `O(m / 4^m)` stationary phase jump: between `low m = 1 / (m · 4^m)` and
`high m = m / 4^m`, the stationary mass share jumps by at least `1 - 8 / m → 1` while
`|high m - low m| < m / 4^m`. -/
theorem stationary_phase_jump_limit :
    (∀ m : ℕ, 4 ≤ m → 1 - 8 / (m : ℝ) ≤ phase (low m) m - phase (high m) m ∧
      high m - low m < (m : ℝ) / 4 ^ m) ∧
    Tendsto (fun m : ℕ => phase (low m) m - phase (high m) m) atTop (𝓝 1) := by
  sorry

end IpsgMultigearTv
