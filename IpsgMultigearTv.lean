module

public import IpsgMultigearTv.Defs
public import IpsgMultigearTv.Core

@[expose] public section

namespace IpsgMultigearTv

open Filter
open scoped Topology

theorem ipsg_iterated_exponent_limits (k : ℕ) (hk : 0 < k) :
    (∀ q : ℝ, 0 < q → q < 1 →
      Tendsto (fun p : ℝ => exponent k p q) (𝓝[>] 0) (𝓝 (firstLimit k q))) ∧
    Tendsto (firstLimit k) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log k / ((k : ℝ) + 1))) :=
  ⟨fun _ hq hq1 => Core.IPSG_first_limit hk hq hq1, Core.IPSG_second_limit hk⟩

theorem ipsg_optimal_gear_four :
    (∀ k : ℕ, 2 ≤ k → Real.log (k : ℝ) / ((k : ℝ) + 1) ≤ Real.log 4 / 5) ∧
    Real.log ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1) = Real.log 4 / 5 ∧
    Tendsto (firstLimit 4) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 4 / 5)) :=
  ⟨Core.integer_log_max, Core.integer_log_max_attained.2, Core.IPSG_four_limit⟩

theorem multigear_log_chord_strict (u w : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    N u * D w < N w * D u ∧ H u < H w :=
  ⟨Core.MG.strict_chord hu hu1 huw, Core.MG.H_strict hu hu1 huw⟩

theorem multigear_strictly_beats_sa_and_bos (u w : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      let a := N w
      let b := N u
      let d := a - b
      let f := d + D u
      let g := d - D w
      0 < G d g t ∧ BOS d < SA a b d ∧ SA a b d < mgRate a b d f g t := by
  have hd : 0 < Core.MG.N w - Core.MG.N u := by
    unfold Core.MG.N
    have hlt : 1 + u + u ^ 2 < 1 + w + w ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr huw) (show 0 < u + w by linarith)]
    exact sub_pos.mpr (Real.log_lt_log (by positivity) hlt)
  have hDw : 0 < Core.MG.D w := Core.MG.D_pos (lt_trans hu huw)
  obtain ⟨t, ht0, ht1, hG⟩ := Core.MG.admissible_share hd (by linarith : Core.MG.N w - Core.MG.N u - Core.MG.D w < Core.MG.N w - Core.MG.N u)
  have hch := Core.MG.strict_chain hu hu1 huw ht0 hG.le
  exact ⟨t, ht0, ht1, hG, hch.1, hch.2⟩

theorem stationary_phase_jump_limit :
    (∀ m : ℕ, 4 ≤ m → 1 - 8 / (m : ℝ) ≤ phase (low m) m - phase (high m) m ∧
      high m - low m < (m : ℝ) / 4 ^ m) ∧
    Tendsto (fun m : ℕ => phase (low m) m - phase (high m) m) atTop (𝓝 1) := by
  refine ⟨fun m hm => ⟨Core.TV.phase_separation m hm, ?_⟩, Core.TV.phase_separation_limit⟩
  have hlow_pos : 0 < low m := (Core.TV.parameter_bounds m hm).1
  change high m - low m < high m
  linarith

end IpsgMultigearTv
