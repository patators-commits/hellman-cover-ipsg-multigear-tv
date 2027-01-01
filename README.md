# Interrupted Phrase-Gear Finite-Memory Hypothesis-Testing Automata: Global Stationary Balance, Exact Error-Mass Formulas, and Exponential Total-Variation Sensitivity

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634352.svg)](https://doi.org/10.5281/zenodo.25634352)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of `(r + 1) k + l`-state deterministic Interrupted Phrase-Gear (`IPSG`) finite-memory hypothesis-testing automata (`ipsg k r l : HTAutomaton (budget k r l)`).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`IpsgMultigearTv.cover_hellman_chain_and_bos_sa_benchmark_derivation`** — Proves exact global Markov stationary balance `IsStationary (ipsg k r l) x (law k r l x)` for every `k, l ≥ 1`, `r ≥ 0`, and `0 < x < 1`, strict state-wise positivity, and exact closed-form Type-I and Type-II stationary error masses `massB l x / total k r l x` and `massA k r l x / total k r l x`.
2. **`IpsgMultigearTv.finite_operational_tv`** — Proves that on the `(5m + 4)`-state two-wing automaton `twoWingAutomaton 4 m` (`m ≥ 4`), an exponentially small Bernoulli parameter shift `|high m - low m| < m / 4^m` drives the true stationary distributions to total-variation distance `1 - 8 / m ≤ tvDist < 1`.
3. **`IpsgMultigearTv.tv_tendsto_one`** — Proves `tvDist (stationaryLaw 4 m (low m)) (stationaryLaw 4 m (high m)) → 1` as `m → ∞`.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
