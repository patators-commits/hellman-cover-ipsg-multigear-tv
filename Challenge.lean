module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace IpsgMultigearTv

open Filter Finset
open scoped Topology BigOperators

noncomputable section

/-!
# Interrupted Phrase-Gear Finite-Memory Hypothesis-Testing Automata: Global Stationary Balance, Exact Type-I/II Error Mass Ratios, and Exponential Total-Variation Sensitivity

Standalone operational formalization of `(r + 1) k + l`-state Interrupted Phrase-Gear (`IPSG`)
deterministic time-invariant hypothesis-testing automata (`ipsg k r l : HTAutomaton (budget k r l)`):
1. Global Markov stationary balance `IsStationary (ipsg k r l) x (law k r l x)` for every `k, l ≥ 1`,
   `r : ℕ`, and `0 < x < 1`, strict state-wise positivity, and exact closed-form Type-I and Type-II
   stationary error masses `massB l x / total k r l x` and `massA k r l x / total k r l x` driven by
   the phrase-gear amplification ratio `ρ_k(x) = (1 - x)^k / (1 - (1 - x)^k)`;
2. Finite-`m` operational stationary total-variation separation on the `(5m + 4)`-state two-wing
   automaton `twoWingAutomaton 4 m`: at perturbation scale `|high m - low m| < m / 4^m`, the true
   stationary laws satisfy `1 - 8 / m ≤ tvDist(stationaryLaw(low m), stationaryLaw(high m)) < 1`;
3. Asymptotic stationary total-variation phase transition `tvDist → 1` as `m → ∞` under
   exponentially vanishing parameter perturbations `O(m · 4^(-m))` in `O(m)` states.
-/

/-- Deterministic `S`-state binary hypothesis-testing automaton (`step` maps `(state, observation_bit)`
to next state; `acceptH1` partitions states into `H_1` versus `H_0` decisions). -/
structure HTAutomaton (S : ℕ) where
  step : Fin S → Bool → Fin S
  acceptH1 : Fin S → Bool

variable {S : ℕ}

/-- Single-step Markov transition kernel of `T : HTAutomaton S` under Bernoulli parameter `x`. -/
def kernel (T : HTAutomaton S) (x : ℝ) (i j : Fin S) : ℝ :=
  (if T.step i true = j then x else 0) +
  (if T.step i false = j then 1 - x else 0)

/-- Stationary probability distribution `π` of `T` under Bernoulli parameter `x`. -/
def IsStationary (T : HTAutomaton S) (x : ℝ)
    (π : Fin S → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
  ∀ j, (∑ i, π i * kernel T x i j) = π j

/-- Stationary Type-I error mass `∑_{acceptH1 i = true} π i`. -/
def typeIError (T : HTAutomaton S) (_p : ℝ)
    (π : Fin S → ℝ) : ℝ :=
  ∑ i, if T.acceptH1 i then π i else 0

/-- Stationary Type-II error mass `∑_{acceptH1 i = false} π i`. -/
def typeIIError (T : HTAutomaton S) (_q : ℝ)
    (π : Fin S → ℝ) : ℝ :=
  ∑ i, if T.acceptH1 i then 0 else π i

/-- Total-variation distance `(1 / 2) ∑_i |π_i - μ_i|` between state distributions on `Fin S`. -/
def tvDist (π μ : Fin S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, |π i - μ i|

/-- Classical `S`-state Cover–Hellman Birth-and-Death linear chain automaton (`+1` on `true`,
`-1` on `false`, upper-half acceptance `S ≤ 2 * i`). -/
def chAutomaton (S : ℕ) : HTAutomaton S where
  step i b :=
    if b then
      if h : i.val + 1 < S then ⟨i.val + 1, h⟩ else i
    else
      ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  acceptH1 i := decide (S ≤ 2 * i.val)

/-- Partial geometric sum `∑_{i < n} x^i`. -/
def geom (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x ^ i

/-- Triangular double geometric sum `∑_{i < n + 1} geom x (i + 1)`. -/
def tri (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), geom x (i + 1)

/-- Phrase-gear amplification ratio `ρ_k(x) = (1 - x)^k / (1 - (1 - x)^k)`. -/
def rho (k : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ k / (1 - (1 - x) ^ k)

/-- Unnormalized stationary mass `x^l · tri(ρ_k(x), r)` of the `H_0` `(r + 1) × k` gear wing. -/
def massA (k r l : ℕ) (x : ℝ) : ℝ :=
  x ^ l * tri (rho k x) r

/-- Unnormalized stationary mass `x · geom(x, l)` of the `H_1` `l`-rung confirmation wing. -/
def massB (l : ℕ) (x : ℝ) : ℝ :=
  x * geom x l

/-- Total unnormalized stationary mass `massA k r l x + massB l x`. -/
def total (k r l : ℕ) (x : ℝ) : ℝ :=
  massA k r l x + massB l x

/-- Balanced `k = 4`, `r = l = m` `H_0`-wing mass `massA 4 m m x`. -/
def scaledA (x : ℝ) (m : ℕ) : ℝ := massA 4 m m x
/-- Balanced `l = m` `H_1`-wing mass `massB m x`. -/
def scaledB (x : ℝ) (m : ℕ) : ℝ := massB m x

/-- Stationary `H_0`-wing occupancy share `scaledA x m / (scaledA x m + scaledB x m)`. -/
def phase (x : ℝ) (m : ℕ) : ℝ :=
  scaledA x m / (scaledA x m + scaledB x m)

/-- Sub-critical Bernoulli parameter `low m = 1 / (m · 4^m)`. -/
def low (m : ℕ) : ℝ := 1 / ((m : ℝ) * 4 ^ m)
/-- Super-critical Bernoulli parameter `high m = m / 4^m`. -/
def high (m : ℕ) : ℝ := (m : ℝ) / 4 ^ m

/-- Structured state space `(Fin (r + 1) × Fin k) ⊕ Fin l` of the `(k, r, l)` Interrupted Phrase-Gear
Automaton (`IPSG`). -/
abbrev Q (k r l : ℕ) :=
  (Fin (r + 1) × Fin k) ⊕ Fin l

/-- Exact finite-memory state budget `(r + 1) * k + l` of `ipsg k r l`. -/
def budget (k r l : ℕ) : ℕ := (r + 1) * k + l

/-- Constructive bijection `Q k r l ≃ Fin (budget k r l)` without `Classical.choice` or tactics. -/
def encoding (k r l : ℕ) : Q k r l ≃ Fin (budget k r l) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin l))).trans finSumFinEquiv

/-- Safe modular index `i mod n` in `Fin n` for `[NeZero n]`. -/
def idx (n : ℕ) [NeZero n] (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt i (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Entry state of gear level `i` in `Q k r l` (`i = 0` enters the `H_1` run wing; `i ≥ 1` enters
row `min (i - 1) r` at phrase counter `0`). -/
def head (k r l : ℕ) [NeZero k] [NeZero l] (i : ℕ) : Q k r l :=
  if i = 0 then Sum.inr (idx l 0)
  else Sum.inl
    (⟨min (i - 1) r, Nat.lt_succ_of_le (min_le_right _ _)⟩, idx k 0)

/-- Phrase-counter advance within gear row `i : Fin (r + 1)` (promoting to `head (i + 2)` at `j = k`). -/
def row (k r l : ℕ) [NeZero k] [NeZero l]
    (i : Fin (r + 1)) (j : ℕ) : Q k r l :=
  if j < k then Sum.inl (i, idx k j)
  else head k r l (i.val + 2)

/-- Confirmation-run advance in the `H_1` wing (resetting to deep gear `head (r + 1)` upon completion `j = l`). -/
def run (k r l : ℕ) [NeZero k] [NeZero l] (j : ℕ) : Q k r l :=
  if j < l then Sum.inr (idx l j)
  else head k r l (r + 1)

/-- Deterministic state-transition function of the `(k, r, l)` Interrupted Phrase-Gear Automaton on `Q k r l`. -/
def move (k r l : ℕ) [NeZero k] [NeZero l] :
    Q k r l → Bool → Q k r l
  | .inl (i, _), true => head k r l i.val
  | .inl (i, j), false => row k r l i (j.val + 1)
  | .inr j, true => run k r l (j.val + 1)
  | .inr _, false => head k r l 0

/-- Binary hypothesis decision on `Q k r l` (`false` on `.inl`, `true` on `.inr`). -/
def decision (k r l : ℕ) : Q k r l → Bool
  | .inl _ => false
  | .inr _ => true

/-- Operational `(r + 1) * k + l`-state Interrupted Phrase-Gear Automaton `ipsg k r l : HTAutomaton (budget k r l)`. -/
def ipsg (k r l : ℕ) [NeZero k] [NeZero l] :
    HTAutomaton (budget k r l) where
  step i b := encoding k r l
    (move k r l ((encoding k r l).symm i) b)
  acceptH1 i := decision k r l ((encoding k r l).symm i)

/-- Unnormalized stationary state weight on `Q k r l` solving global Markov balance `π P_x = π`. -/
def weight (k r l : ℕ) (x : ℝ) : Q k r l → ℝ
  | .inl (i, j) =>
    x ^ l * x * (1 + rho k x) *
      geom (rho k x) (i.val + 1) * (1 - x) ^ j.val
  | .inr j => x * x ^ j.val

/-- Normalized stationary probability distribution of `ipsg k r l` on `Fin (budget k r l)`. -/
def law (k r l : ℕ) (x : ℝ) :
    Fin (budget k r l) → ℝ :=
  fun i => weight k r l x ((encoding k r l).symm i) /
    total k r l x

/-- Balanced two-wing `(k, m, m)` Interrupted Phrase-Gear Automaton on `(m + 1) * k + m` states. -/
def twoWingAutomaton (k m : ℕ) [NeZero k] [NeZero m] :=
  ipsg k m m

/-- Exact stationary distribution of `twoWingAutomaton k m` under Bernoulli parameter `x`. -/
def stationaryLaw (k m : ℕ) (x : ℝ) := law k m m x

/-- **Global Stationary Balance & Exact Type-I / Type-II Error Formula for Operational `(k, r, l)` IPSG Automata**:
for every `k, r, l : ℕ` (`[NeZero k]`, `[NeZero l]`) and every Bernoulli parameter `0 < x < 1`,
`law k r l x` is an exact, strictly positive stationary distribution of the `(r + 1) k + l`-state
deterministic automaton `ipsg k r l`, with stationary Type-I error `massB l x / total k r l x` and
stationary Type-II error `massA k r l x / total k r l x`. -/
theorem cover_hellman_chain_and_bos_sa_benchmark_derivation
    (k r l : ℕ) [NeZero k] [NeZero l]
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    IsStationary (ipsg k r l) x (law k r l x) ∧
    (∀ i, 0 < law k r l x i) ∧
    typeIError (ipsg k r l) x (law k r l x) =
      massB l x / total k r l x ∧
    typeIIError (ipsg k r l) x (law k r l x) =
      massA k r l x / total k r l x := by
  sorry

/-- **Finite-`m` Operational Exponential Total-Variation Sensitivity in `5m + 4` States**:
for every `m ≥ 4` (`[NeZero m]`), the `(5m + 4)`-state deterministic automaton `twoWingAutomaton 4 m`
admits exact stationary distributions at `low m = 1 / (m · 4^m)` and `high m = m / 4^m` with
perturbation `|high m - low m| < m / 4^m` yet stationary total-variation distance satisfying
`1 - 8 / m ≤ tvDist (stationaryLaw 4 m (low m)) (stationaryLaw 4 m (high m)) < 1`. -/
theorem finite_operational_tv (m : ℕ) (hm : 4 ≤ m) [NeZero m] :
    budget 4 m m = 5 * m + 4 ∧
    IsStationary (twoWingAutomaton 4 m) (low m)
      (stationaryLaw 4 m (low m)) ∧
    IsStationary (twoWingAutomaton 4 m) (high m)
      (stationaryLaw 4 m (high m)) ∧
    |high m - low m| < (m : ℝ) / 4 ^ m ∧
    1 - 8 / (m : ℝ) ≤
      tvDist (stationaryLaw 4 m (low m))
        (stationaryLaw 4 m (high m)) ∧
    tvDist (stationaryLaw 4 m (low m))
      (stationaryLaw 4 m (high m)) < 1 := by
  sorry

/-- **Asymptotic Unit Total-Variation Jump Under Exponentially Small Parameter Perturbations**:
as `m → ∞`, the stationary total-variation distance between `stationaryLaw 4 m (low m)` and
`stationaryLaw 4 m (high m)` on `twoWingAutomaton 4 m` converges to `1`. -/
theorem tv_tendsto_one :
    Tendsto (fun m : ℕ =>
      tvDist (stationaryLaw 4 m (low m))
        (stationaryLaw 4 m (high m))) atTop (𝓝 1) := by
  sorry

end

end IpsgMultigearTv
