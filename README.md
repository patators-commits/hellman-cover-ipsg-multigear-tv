# Constructive Deterministic Finite-Memory Hypothesis Testing: `IPSG` $\ln 4 / 5$ Rate, Multi-Gear Domination, and Stationary Phase Jump

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** constructive companion to [`PALOMAR-2026-12-21-000016`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000016&version=1), proving the `IPSG` $\ln 4 / 5$ small-noise rate, strict `Multi-Gear (v = 2)` domination over Shubert–Anderson and BOS, and exponential $O(m/4^m)$ stationary phase sensitivity.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`IpsgMultigearTv.ipsg_iterated_exponent_limits`** — iterated `p → 0⁺`, `q → 0⁺` limit `ln k / (k + 1)` of `k`-phrase `IPSG`.
2. **`IpsgMultigearTv.ipsg_optimal_gear_four`** — global integer maximum `ln 4 / 5` at `k = 4`.
3. **`IpsgMultigearTv.multigear_log_chord_strict`** — strict log-polynomial chord inequality `N(u) D(w) < N(w) D(u)`.
4. **`IpsgMultigearTv.multigear_strictly_beats_sa_and_bos`** — `BOS < SA < Multi-Gear` across `0 < u ≤ 1`, `u < w`.
5. **`IpsgMultigearTv.stationary_phase_jump_limit`** — `phase(low m) - phase(high m) ≥ 1 - 8/m → 1` across parameter gap `< m / 4^m`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `IpsgMultigearTv/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `IpsgMultigearTv/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `IpsgMultigearTv.lean` — top-level bridge connecting `IpsgMultigearTv/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
