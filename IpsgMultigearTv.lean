module

public import IpsgMultigearTv.Defs
public import IpsgMultigearTv.Core

@[expose] public section

namespace IpsgMultigearTv

open Filter Finset
open scoped Topology BigOperators

noncomputable section

variable {S : ℕ}





lemma fin_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, f i.val) = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sum_range_succ]
    exact congrArg (fun z => z + f n) ih

lemma fin_geom (n : ℕ) (x : ℝ) :
    (∑ i : Fin n, x ^ i.val) = geom x n :=
  fin_range n (fun j => x ^ j)

lemma geom_right (x : ℝ) (n : ℕ) :
    geom x (n + 1) = geom x n + x ^ n := by
  exact sum_range_succ (fun i => x ^ i) n

lemma geom_left (x : ℝ) (n : ℕ) :
    geom x (n + 1) = 1 + x * geom x n := by
  unfold geom
  rw [sum_range_succ']
  simp only [pow_zero, pow_succ', ← mul_sum]
  ring

lemma geom_identity (x : ℝ) (n : ℕ) :
    (1 - x) * geom x n = 1 - x ^ n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_right, pow_succ]
    linear_combination ih

lemma geom_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ geom x n := by
  exact sum_nonneg fun i _ => pow_nonneg hx i

lemma geom_one (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 ≤ geom x (n + 1) := by
  rw [geom_left]
  exact le_add_of_nonneg_right
    (mul_nonneg hx (geom_nonneg x hx n))

lemma geom_pos (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    0 < geom x n := by
  cases n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ n => exact lt_of_lt_of_le zero_lt_one (geom_one x hx n)

lemma tri_bounds (x : ℝ) (hx : 2 ≤ x) (n : ℕ) :
    x ^ n ≤ tri x n ∧ tri x n ≤ 4 * x ^ n := by
  have h0 : 0 ≤ x := by linarith
  have hg (j : ℕ) : geom x (j + 1) ≤ 2 * x ^ j := by
    induction j with
    | zero => norm_num [geom]
    | succ j ih =>
      rw [geom_right, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hx (pow_nonneg h0 j)]
  induction n with
  | zero => norm_num [tri, geom]
  | succ n ih =>
    have ht : tri x (n + 1) = tri x n + geom x (n + 2) := by
      unfold tri
      rw [sum_range_succ]
    rw [ht]
    constructor
    · rw [geom_right]
      have h := geom_nonneg x h0 (n + 1)
      have h' := pow_nonneg h0 n
      linarith [ih.1]
    · have h := hg (n + 1)
      rw [pow_succ] at h ⊢
      nlinarith [ih.2, mul_le_mul_of_nonneg_right hx (pow_nonneg h0 n)]

lemma rho_facts (k : ℕ) (hk : 0 < k) (x : ℝ)
    (hx : 0 < x) (hx1 : x < 1) :
    0 < rho k x ∧
    (1 + rho k x) * (1 - x) ^ k = rho k x ∧
    x * (1 + rho k x) * geom (1 - x) k = 1 := by
  have hz : 0 < 1 - x := by linarith
  have hz1 : 1 - x < 1 := by linarith
  have hp : (1 - x) ^ k < 1 :=
    pow_lt_one₀ hz.le hz1 (Nat.ne_of_gt hk)
  have hd : 0 < 1 - (1 - x) ^ k := by linarith
  have he : x * geom (1 - x) k = 1 - (1 - x) ^ k := by
    simpa only [sub_sub_cancel] using geom_identity (1 - x) k
  unfold rho
  refine ⟨div_pos (pow_pos hz k) hd, ?_, ?_⟩
  · field_simp
    <;> ring
  · rw [mul_right_comm, he]
    field_simp
    <;> ring

lemma phrase_flux (n : ℕ) (y a : ℝ) (f : ℕ → ℝ) :
    (∑ j : Fin n, y ^ j.val *
      ((1 - y) * a + y * f (j.val + 1) - f j.val)) =
    (1 - y) * geom y n * a + y ^ n * f n - f 0 := by
  rw [fin_range n (fun j =>
    y ^ j * ((1 - y) * a + y * f (j + 1) - f j))]
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [sum_range_succ, ih, geom_right, pow_succ]
    ring

lemma gear_flux (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    (∑ i : Fin n, geom t (i.val + 1) *
      (f i.val - f (i.val + 1) +
        t * (f (i.val + 2) - f (i.val + 1)))) =
    f 0 - f n + t * geom t n * (f (n + 1) - f n) := by
  rw [fin_range n (fun i => geom t (i + 1) *
    (f i - f (i + 1) + t * (f (i + 2) - f (i + 1))))]
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [sum_range_succ, ih, geom_left]
    ring

lemma sum_div {ι : Type _} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_inv_mul, mul_sum]

@[simp] lemma idx_val (n : ℕ) [NeZero n] (i : Fin n) :
    idx n i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

variable (k r l : ℕ) [NeZero k] [NeZero l]

lemma head_reflect :
    head k r l (r + 2) = head k r l (r + 1) := by
  simp [head, min_eq_right (Nat.le_succ r)]

lemma row_start (i : Fin (r + 1)) :
    row k r l i 0 = head k r l (i.val + 1) := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  simp [row, head, hk, min_eq_left hi]

lemma weight_sums (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (∑ s : Fin (r + 1) × Fin k,
      weight k r l x (.inl s)) = massA k r l x ∧
    (∑ j : Fin l, weight k r l x (.inr j)) = massB l x := by
  have hc := (rho_facts k (Nat.pos_of_ne_zero (NeZero.ne k))
    x hx hx1).2.2
  constructor
  · rw [Fintype.sum_prod_type]
    unfold massA tri
    rw [← fin_range (r + 1) (fun i => geom (rho k x) (i + 1)),
      mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [weight, ← mul_sum, fin_geom]
    calc
      _ = x ^ l * geom (rho k x) (i.val + 1) *
          (x * (1 + rho k x) * geom (1 - x) k) := by ring
      _ = _ := by rw [hc, mul_one]
  · simp only [weight, ← mul_sum, fin_geom, massB]

lemma raw_flux (x : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (f : Q k r l → ℝ) :
    (∑ s, weight k r l x s *
      (x * f (move k r l s true) +
       (1 - x) * f (move k r l s false) - f s)) = 0 := by
  let U : ℕ → ℝ := fun i => f (head k r l i)
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  obtain ⟨_, hr, hc⟩ := rho_facts k hk x hx hx1
  have ha (i : Fin (r + 1)) :
      (∑ j : Fin k, weight k r l x (.inl (i, j)) *
        (x * f (move k r l (.inl (i, j)) true) +
         (1 - x) * f (move k r l (.inl (i, j)) false) -
         f (.inl (i, j)))) =
      x ^ l * x * (geom (rho k x) (i.val + 1) *
        (U i.val - U (i.val + 1) +
          rho k x * (U (i.val + 2) - U (i.val + 1)))) := by
    let V : ℕ → ℝ := fun j => f (row k r l i j)
    have hj (j : Fin k) : V j.val = f (.inl (i, j)) := by
      simp [V, row, j.isLt]
    have hv0 : V 0 = U (i.val + 1) := by
      simp only [V, U, row_start]
    have hvk : V k = U (i.val + 2) := by
      simp [V, U, row]
    have e := phrase_flux k (1 - x) (U i.val) V
    rw [sub_sub_cancel, hv0, hvk] at e
    calc
      _ = (x ^ l * x * (1 + rho k x) *
          geom (rho k x) (i.val + 1)) *
          ∑ j : Fin k, (1 - x) ^ j.val *
            (x * U i.val + (1 - x) * V (j.val + 1) - V j.val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [hj j]
        simp only [weight, move, U, V]
        ring
      _ = _ := by
        rw [e]
        have he : (1 + rho k x) *
            (x * geom (1 - x) k * U i.val +
             (1 - x) ^ k * U (i.val + 2) - U (i.val + 1)) =
            U i.val - U (i.val + 1) +
              rho k x * (U (i.val + 2) - U (i.val + 1)) := by
          linear_combination U i.val * hc + U (i.val + 2) * hr
        rw [← he]
        ring
  have hb :
      (∑ j : Fin l, weight k r l x (.inr j) *
        (x * f (move k r l (.inr j) true) +
         (1 - x) * f (move k r l (.inr j) false) - f (.inr j))) =
      x ^ l * x * (U (r + 1) - U 0) := by
    let V : ℕ → ℝ := fun j => f (run k r l j)
    have hj (j : Fin l) : V j.val = f (.inr j) := by
      simp [V, run, j.isLt]
    have hv0 : V 0 = U 0 := by simp [V, U, run, head, hl]
    have hvl : V l = U (r + 1) := by simp [V, U, run]
    have e := phrase_flux l x (U 0) V
    rw [hv0, hvl, geom_identity] at e
    calc
      _ = x * ∑ j : Fin l, x ^ j.val *
          ((1 - x) * U 0 + x * V (j.val + 1) - V j.val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [hj j]
        simp only [weight, move, U, V]
        ring
      _ = _ := by rw [e]; ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hb]
  simp_rw [ha]
  rw [← mul_sum, gear_flux]
  have hu : U (r + 1 + 1) = U (r + 1) := by
    exact congrArg f (head_reflect k r l)
  rw [hu]
  ring

theorem cover_hellman_chain_and_bos_sa_benchmark_derivation
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    IsStationary (ipsg k r l) x (law k r l x) ∧
    (∀ i, 0 < law k r l x i) ∧
    typeIError (ipsg k r l) x (law k r l x) =
      massB l x / total k r l x ∧
    typeIIError (ipsg k r l) x (law k r l x) =
      massA k r l x / total k r l x := by
  have hr := (rho_facts k (Nat.pos_of_ne_zero (NeZero.ne k))
    x hx hx1).1
  have hw (s : Q k r l) : 0 < weight k r l x s := by
    rcases s with ⟨i, j⟩ | j
    · have hg := geom_pos (rho k x) hr.le (i.val + 1)
        (Nat.succ_pos _)
      have hz : 0 < 1 - x := by linarith
      simp only [weight]
      positivity
    · simp only [weight]
      positivity
  obtain ⟨ha, hb⟩ := weight_sums k r l x hx hx1
  have hsum : (∑ s, weight k r l x s) = total k r l x := by
    unfold total
    rw [Fintype.sum_sum_type, ha, hb]
  have ht : 0 < total k r l x := by
    rw [← hsum]
    apply sum_pos
    · exact fun i _ => hw i
    · exact ⟨Sum.inr (idx l 0), mem_univ _⟩
  have hp (i) : 0 < law k r l x i :=
    div_pos (hw _) ht
  have hn : (∑ i, law k r l x i) = 1 := by
    rw [← Equiv.sum_comp (encoding k r l)]
    simp only [law, Equiv.symm_apply_apply, ← sum_div, hsum,
      div_self ht.ne']
  have hf (f : Fin (budget k r l) → ℝ) :
      (∑ i, law k r l x i *
        (x * f ((ipsg k r l).step i true) +
         (1 - x) * f ((ipsg k r l).step i false) - f i)) = 0 := by
    rw [← Equiv.sum_comp (encoding k r l)]
    simp only [law, ipsg, Equiv.symm_apply_apply,
      div_mul_eq_mul_div, ← sum_div]
    rw [raw_flux k r l x hx hx1 (fun s => f (encoding k r l s))]
    exact zero_div _
  refine ⟨⟨fun i => (hp i).le, hn, ?_⟩, hp, ?_, ?_⟩
  · intro j
    have e := hf (fun i => if i = j then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, mul_sub,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at e
    unfold kernel
    exact sub_eq_zero.mp e
  · unfold typeIError
    rw [← Equiv.sum_comp (encoding k r l), Fintype.sum_sum_type]
    simp only [ipsg, law, Equiv.symm_apply_apply, decision,
      Bool.false_eq_true, if_false, if_true, sum_const_zero,
      zero_add, ← sum_div, hb]
  · unfold typeIIError
    rw [← Equiv.sum_comp (encoding k r l), Fintype.sum_sum_type]
    simp only [ipsg, law, Equiv.symm_apply_apply, decision,
      Bool.false_eq_true, if_false, if_true, sum_const_zero,
      add_zero, ← sum_div, ha]

lemma tv_event (T : HTAutomaton S) (x y : ℝ)
    (π μ : Fin S → ℝ)
    (hp : IsStationary T x π) (hq : IsStationary T y μ) :
    typeIIError T x π - typeIIError T y μ ≤ tvDist π μ := by
  have e :
      (∑ i, (2 * ((if T.acceptH1 i then 0 else π i) -
        (if T.acceptH1 i then 0 else μ i)) - (π i - μ i))) ≤
      ∑ i, |π i - μ i| := by
    apply sum_le_sum
    intro i _
    cases h : T.acceptH1 i
    · simp only [Bool.false_eq_true, if_false]
      linarith [le_abs_self (π i - μ i)]
    · simp only [if_true]
      linarith [neg_le_abs (π i - μ i)]
  simp only [sum_sub_distrib, ← mul_sum, hp.2.1, hq.2.1] at e
  unfold typeIIError tvDist
  linarith

lemma tv_strict (T : HTAutomaton S) (x y : ℝ)
    (π μ : Fin S → ℝ)
    (hp : IsStationary T x π) (hq : IsStationary T y μ)
    (hπ : ∀ i, 0 < π i) (hμ : ∀ i, 0 < μ i)
    (j : Fin S) : tvDist π μ < 1 := by
  have e : (∑ i, |π i - μ i|) < ∑ i, (π i + μ i) := by
    apply sum_lt_sum
    · intro i _
      rw [abs_le]
      constructor <;> linarith [hπ i, hμ i]
    · refine ⟨j, mem_univ _, ?_⟩
      rw [abs_lt]
      constructor <;> linarith [hπ j, hμ j]
  rw [sum_add_distrib, hp.2.1, hq.2.1] at e
  unfold tvDist
  linarith

lemma bernoulli_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (n : ℕ) : 1 - n * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hz : 0 ≤ 1 - x := by linarith
    have h := mul_le_mul_of_nonneg_right ih hz
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith [mul_nonneg hn (sq_nonneg x)]

lemma gear_four_bounds (x : ℝ) (hx : 0 < x) (hs : x ≤ 1 / 16) :
    2 ≤ rho 4 x ∧
    1 - 4 * x ≤ 4 * (x * rho 4 x) ∧
    4 * (x * rho 4 x) ≤ 1 := by
  have hx1 : x < 1 := by linarith
  have hz : 0 < 1 - x := by linarith
  have hz1 : 1 - x < 1 := by linarith
  have hd : 0 < 1 - (1 - x) ^ 4 := by
    have h : (1 - x) ^ 4 < 1 :=
      pow_lt_one₀ hz.le hz1 (by norm_num)
    linarith
  have h0 := bernoulli_lower x hx.le hx1.le 4
  norm_num at h0
  have hr := (rho_facts 4 (by norm_num) x hx hx1).1
  have he : (1 - (1 - x) ^ 4) * rho 4 x = (1 - x) ^ 4 := by
    unfold rho
    field_simp
  have hl : 1 - 4 * x ≤ 4 * (x * rho 4 x) := by
    have e := mul_le_mul_of_nonneg_right
      (show 1 - (1 - x) ^ 4 ≤ 4 * x by linarith) hr.le
    linarith
  have hu : 4 * (x * rho 4 x) ≤ 1 := by
    have hp : 0 ≤ 10 - 20 * x + x ^ 2 * (15 - 4 * x) := by
      have h : 0 ≤ 15 - 4 * x := by linarith
      linarith [mul_nonneg (sq_nonneg x) h]
    have e : 4 * x * (1 - x) ^ 4 ≤ 1 - (1 - x) ^ 4 := by
      nlinarith [mul_nonneg (sq_nonneg x) hp]
    unfold rho
    rw [← mul_assoc, ← mul_div_assoc]
    exact (div_le_iff₀ hd).2 (by simpa using e)
  refine ⟨?_, hl, hu⟩
  by_contra h
  have h' : rho 4 x < 2 := lt_of_not_ge h
  nlinarith [mul_lt_mul_of_pos_left h' hx]

lemma wing_bounds (x : ℝ) (hx : 0 < x) (hs : x ≤ 1 / 16)
    (m : ℕ) (hm : 0 < m) :
    (x * rho 4 x) ^ m ≤ scaledA x m ∧
    scaledA x m ≤ 4 * (x * rho 4 x) ^ m ∧
    x ≤ scaledB x m ∧ scaledB x m ≤ 2 * x := by
  obtain ⟨hr, _, _⟩ := gear_four_bounds x hx hs
  obtain ⟨ht, hu⟩ := tri_bounds (rho 4 x) hr m
  have hg : 1 ≤ geom x m := by
    cases m with
    | zero => exact (lt_irrefl 0 hm).elim
    | succ n => exact geom_one x hx.le n
  have hg2 : geom x m ≤ 2 := by
    have e := geom_identity x m
    have h := pow_nonneg hx.le m
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1 / 2 ≤ 1 - x by linarith) (geom_nonneg x hx.le m)]
  unfold scaledA scaledB massA massB
  rw [mul_pow]
  refine ⟨mul_le_mul_of_nonneg_left ht (pow_nonneg hx.le m), ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hu (pow_nonneg hx.le m)
    linarith
  · simpa using mul_le_mul_of_nonneg_left hg hx.le
  · nlinarith [mul_le_mul_of_nonneg_left hg2 hx.le]

lemma four_growth (m : ℕ) (hm : 4 ≤ m) :
    16 * (m : ℝ) ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    push_cast
    have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

lemma noise_bounds (m : ℕ) (hm : 4 ≤ m) :
    0 < low m ∧ low m ≤ high m ∧ high m ≤ 1 / 16 ∧
    |high m - low m| < (m : ℝ) / 4 ^ m := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hp : 0 < (4 : ℝ) ^ m := by positivity
  have hl : 0 < low m := by unfold low; positivity
  have he : low m ≤ high m := by
    unfold low high
    rw [div_le_div_iff₀ (by positivity) hp]
    have h2 : 1 ≤ (m : ℝ) * m := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]
  have hu : high m ≤ 1 / 16 := by
    unfold high
    rw [div_le_div_iff₀ hp (by norm_num)]
    linarith [four_growth m hm]
  refine ⟨hl, he, hu, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  change high m - low m < high m
  linarith

lemma phase_separation (m : ℕ) (hm : 4 ≤ m) :
    1 - 8 / (m : ℝ) ≤ phase (low m) m - phase (high m) m := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm' : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hp : 0 < (4 : ℝ) ^ m := by positivity
  obtain ⟨hl, hlh, hh, _⟩ := noise_bounds m hm
  have hh0 := lt_of_lt_of_le hl hlh
  have hls := le_trans hlh hh
  obtain ⟨ha, _, hb, hc⟩ := wing_bounds (low m) hl hls m hm'
  obtain ⟨hd, he, hf, _⟩ := wing_bounds (high m) hh0 hh m hm'
  obtain ⟨_, hrl, _⟩ := gear_four_bounds (low m) hl hls
  obtain ⟨_, _, hrh⟩ := gear_four_bounds (high m) hh0 hh
  have hpow : (16 : ℝ) ≤ 4 ^ m := by
    linarith [four_growth m hm]
  have hsmall : (m : ℝ) * (4 * low m) ≤ 1 / 2 := by
    have e : (m : ℝ) * (4 * low m) = 4 / (4 : ℝ) ^ m := by
      unfold low
      field_simp
    rw [e, div_le_iff₀ hp]
    linarith
  have hbern :
      1 / 2 ≤ (1 - 4 * low m) ^ m := by
    have e := bernoulli_lower (4 * low m)
      (by positivity) (by linarith) m
    linarith
  have hal : 1 / 2 ≤ (4 : ℝ) ^ m * scaledA (low m) m := by
    calc
      1 / 2 ≤ (1 - 4 * low m) ^ m := hbern
      _ ≤ (4 * (low m * rho 4 (low m))) ^ m :=
        pow_le_pow_left₀ (by linarith) hrl m
      _ = (4 : ℝ) ^ m * (low m * rho 4 (low m)) ^ m :=
        mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hp.le
  have hah : (4 : ℝ) ^ m * scaledA (high m) m ≤ 4 := by
    have hrpos := (rho_facts 4 (by norm_num) (high m)
      hh0 (by linarith)).1
    have ep : (4 * (high m * rho 4 (high m))) ^ m ≤ 1 := by
      simpa using pow_le_pow_left₀
        (show 0 ≤ 4 * (high m * rho 4 (high m)) by positivity)
        hrh m
    calc
      _ ≤ (4 : ℝ) ^ m *
          (4 * (high m * rho 4 (high m)) ^ m) :=
        mul_le_mul_of_nonneg_left he hp.le
      _ = 4 * (4 * (high m * rho 4 (high m))) ^ m := by
        rw [mul_pow (4 : ℝ) (high m * rho 4 (high m))]
        ring
      _ ≤ 4 := by linarith
  have hbl :
      (4 : ℝ) ^ m * ((m : ℝ) * scaledB (low m) m) ≤ 2 := by
    calc
      _ ≤ (4 : ℝ) ^ m * ((m : ℝ) * (2 * low m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc hm0.le) hp.le
      _ = 2 := by
        unfold low
        field_simp
  have hbh : (m : ℝ) ≤ (4 : ℝ) ^ m * scaledB (high m) m := by
    calc
      (m : ℝ) = (4 : ℝ) ^ m * high m := by
        unfold high
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hf hp.le
  have hAl : 0 < scaledA (low m) m := by
    by_contra hn
    have e := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn)
    linarith
  have hAh : 0 ≤ scaledA (high m) m := by
    have hrpos := (rho_facts 4 (by norm_num) (high m)
      hh0 (by linarith)).1
    exact le_trans (pow_nonneg (mul_nonneg hh0.le hrpos.le) m) hd
  have hBl : 0 < scaledB (low m) m := lt_of_lt_of_le hl hb
  have hBh : 0 < scaledB (high m) m := lt_of_lt_of_le hh0 hf
  have hratioL :
      (m : ℝ) * scaledB (low m) m ≤ 4 * scaledA (low m) m := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hratioH :
      (m : ℝ) * scaledA (high m) m ≤ 4 * scaledB (high m) m := by
    apply le_of_mul_le_mul_left _ hp
    have e := mul_le_mul_of_nonneg_left hah hm0.le
    linarith
  have hphaseL : 1 - 4 / (m : ℝ) ≤ phase (low m) m := by
    unfold phase
    have ht : 0 < scaledA (low m) m + scaledB (low m) m :=
      add_pos hAl hBl
    rw [le_div_iff₀ ht]
    field_simp
    <;> nlinarith
  have hphaseH : phase (high m) m ≤ 4 / (m : ℝ) := by
    unfold phase
    have ht : 0 < scaledA (high m) m + scaledB (high m) m :=
      add_pos_of_nonneg_of_pos hAh hBh
    rw [div_le_div_iff₀ ht hm0]
    nlinarith
  have e : 8 / (m : ℝ) = 4 / (m : ℝ) + 4 / (m : ℝ) := by
    ring
  rw [e]
  linarith

theorem state_budget_eq (m : ℕ) : budget 4 m m = 5 * m + 4 := by
  unfold budget
  ring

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
  obtain ⟨hl, he, hh, hd⟩ := noise_bounds m hm
  have hh0 := lt_of_lt_of_le hl he
  obtain ⟨hp, hpp, _, hap⟩ :=
    cover_hellman_chain_and_bos_sa_benchmark_derivation
      4 m m (low m) hl (by linarith)
  obtain ⟨hq, hqq, _, haq⟩ :=
    cover_hellman_chain_and_bos_sa_benchmark_derivation
      4 m m (high m) hh0 (by linarith)
  refine ⟨state_budget_eq m, hp, hq, hd, ?_, ?_⟩
  · have e := tv_event (ipsg 4 m m) (low m) (high m)
      (law 4 m m (low m)) (law 4 m m (high m)) hp hq
    rw [hap, haq] at e
    exact le_trans (phase_separation m hm) e
  · exact tv_strict (ipsg 4 m m) (low m) (high m)
      (law 4 m m (low m)) (law 4 m m (high m))
      hp hq hpp hqq
      (encoding 4 m m (Sum.inr (idx m 0)))

theorem tv_tendsto_one :
    Tendsto (fun m : ℕ =>
      tvDist (stationaryLaw 4 m (low m))
        (stationaryLaw 4 m (high m))) atTop (𝓝 1) := by
  have hg : Tendsto (fun m : ℕ => 1 - 8 / (m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg
    tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.2 ⟨4, fun m hm => ?_⟩
    haveI : NeZero m := ⟨by omega⟩
    exact (finite_operational_tv m hm).2.2.2.2.1
  · refine Filter.eventually_atTop.2 ⟨4, fun m hm => ?_⟩
    haveI : NeZero m := ⟨by omega⟩
    exact (finite_operational_tv m hm).2.2.2.2.2.le


end

end IpsgMultigearTv
