module

public import Mathlib

@[expose] public section

open Filter Finset Set
open scoped Topology BigOperators

noncomputable section

namespace IpsgMultigearTv.Core
/- ================================================================
   1. Геометрические суммы и треугольная сумма IPSG
   ================================================================ -/

def geom (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x ^ i

def tri (x : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), geom x (i + 1)

@[simp]
theorem geom_zero (x : ℝ) : geom x 0 = 0 := by
  simp [geom]

@[simp]
theorem geom_one (x : ℝ) : geom x 1 = 1 := by
  simp [geom]

theorem geom_succ (x : ℝ) (n : ℕ) :
    geom x (n + 1) = geom x n + x ^ n := by
  simp [geom, Finset.sum_range_succ]

theorem geom_succ_left (x : ℝ) (n : ℕ) :
    geom x (n + 1) = 1 + x * geom x n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [geom_succ x (n + 1), pow_succ]
      conv_rhs =>
        rw [geom_succ x n]
      rw [ih]
      ring

theorem geom_mul (x : ℝ) (n : ℕ) :
    (1 - x) * geom x n = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [geom_succ, pow_succ]
      calc
        (1 - x) * (geom x n + x ^ n) =
            (1 - x) * geom x n + (1 - x) * x ^ n := by ring
        _ = 1 - x ^ n * x := by
          rw [ih]
          ring

theorem geom_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ geom x n := by
  unfold geom
  exact Finset.sum_nonneg fun i _ => pow_nonneg hx i

theorem geom_lower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 ≤ geom x (n + 1) := by
  rw [geom_succ_left]
  exact le_add_of_nonneg_right (mul_nonneg hx (geom_nonneg hx n))

theorem geom_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 < geom x (n + 1) :=
  lt_of_lt_of_le zero_lt_one (geom_lower hx n)

theorem geom_last {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ geom x (n + 1) := by
  rw [geom_succ]
  exact le_add_of_nonneg_left (geom_nonneg hx n)

@[simp]
theorem tri_zero (x : ℝ) : tri x 0 = 1 := by
  simp [tri]

theorem tri_succ (x : ℝ) (r : ℕ) :
    tri x (r + 1) = tri x r + geom x (r + 2) := by
  unfold tri
  rw [Finset.sum_range_succ]

theorem tri_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    0 ≤ tri x r := by
  unfold tri
  exact Finset.sum_nonneg fun i _ => geom_nonneg hx (i + 1)

theorem tri_last {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    geom x (r + 1) ≤ tri x r := by
  cases r with
  | zero => simp
  | succ r =>
      rw [tri_succ]
      exact le_add_of_nonneg_left (tri_nonneg hx r)

theorem tri_lower {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (max 1 x) ^ r ≤ tri x r := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact (geom_lower hx r).trans (tri_last hx r)
  · rw [max_eq_right h]
    exact (geom_last hx r).trans (tri_last hx r)

theorem geom_upper_aux {x : ℝ} (hx : 0 ≤ x)
    {i r : ℕ} (hi : i ≤ r) :
    geom x (i + 1) ≤
      ((r : ℝ) + 1) * (max 1 x) ^ r := by
  have hm : 1 ≤ max (1 : ℝ) x := le_max_left _ _
  have hm0 : 0 ≤ max (1 : ℝ) x := by linarith
  calc
    geom x (i + 1)
        ≤ ∑ _j ∈ Finset.range (i + 1), (max 1 x) ^ r := by
          unfold geom
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j ≤ r := by
            have h := Finset.mem_range.mp hj
            omega
          exact (pow_le_pow_left₀ hx (le_max_right 1 x) j).trans
            (pow_le_pow_right₀ hm hj')
    _ = ((i : ℝ) + 1) * (max 1 x) ^ r := by
          simp [nsmul_eq_mul]
    _ ≤ ((r : ℝ) + 1) * (max 1 x) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm0 r)
          have hir : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
          linarith

theorem tri_upper {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    tri x r ≤ ((r : ℝ) + 1) ^ 2 * (max 1 x) ^ r := by
  unfold tri
  calc
    (∑ i ∈ Finset.range (r + 1), geom x (i + 1))
        ≤ ∑ _i ∈ Finset.range (r + 1),
          ((r : ℝ) + 1) * (max 1 x) ^ r := by
            apply Finset.sum_le_sum
            intro i hi
            apply geom_upper_aux hx
            have h := Finset.mem_range.mp hi
            omega
    _ = ((r : ℝ) + 1) ^ 2 * (max 1 x) ^ r := by
          simp [nsmul_eq_mul] <;> ring

theorem geom_upper_unit {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (n : ℕ) :
    geom x n ≤ (n : ℝ) := by
  unfold geom
  calc
    (∑ i ∈ Finset.range n, x ^ i)
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact pow_le_one₀ hx hx1
    _ = (n : ℝ) := by simp

/- ================================================================
   2. Каноническая топология IPSG
   ================================================================ -/

inductive Node (r k l : ℕ) where
  | A : Fin (r + 1) → Fin (k + 1) → Node r k l
  | B : Fin (l + 1) → Node r k l
  deriving DecidableEq

def step {r k l : ℕ} (s : Node r k l) (bit : Bool) :
    Node r k l :=
  match s, bit with
  | .A i _, true =>
      if i.val = 0 then
        .B 0
      else
        .A ⟨i.val - 1, by omega⟩ 0
  | .A i c, false =>
      if h : c.val < k then
        .A i ⟨c.val + 1, by omega⟩
      else
        .A ⟨min (i.val + 1) r, by omega⟩ 0
  | .B _, false => .B 0
  | .B j, true =>
      if h : j.val < l then
        .B ⟨j.val + 1, by omega⟩
      else
        .A ⟨r, by omega⟩ 0

theorem bottom_merge_one {r k l : ℕ}
    (c d : Fin (k + 1)) :
    step (Node.A (r := r) (k := k) (l := l)
      ⟨r, by omega⟩ c) true =
    step (Node.A (r := r) (k := k) (l := l)
      ⟨r, by omega⟩ d) true := by
  rfl

theorem B_zero_loop {r k l : ℕ} :
    step (Node.B (r := r) (k := k) (l := l) 0) false =
      Node.B 0 := by
  rfl

def rho (k : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ k / (1 - (1 - x) ^ k)

def wA (k : ℕ) (x : ℝ) (r c : ℕ) : ℝ :=
  (1 - x) ^ c / (1 - (1 - x) ^ k) *
    geom (rho k x) (r + 1)

def wB (x : ℝ) (l j : ℕ) : ℝ :=
  x ^ j / x ^ (l + 1)

def TA (k : ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  tri (rho k x) r / x

def TB (x : ℝ) (l : ℕ) : ℝ :=
  geom x (l + 1) / x ^ (l + 1)

theorem den_pos {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < 1 - (1 - x) ^ k := by
  have hz : 0 ≤ 1 - x := by linarith
  have hz1 : 1 - x < 1 := by linarith
  exact sub_pos.mpr (pow_lt_one₀ hz hz1 (Nat.ne_of_gt hk))

theorem rho_pos {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < rho k x := by
  unfold rho
  exact div_pos (pow_pos (by linarith) k) (den_pos hk hx hx1)

theorem wA_pos {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (r c : ℕ) :
    0 < wA k x r c := by
  unfold wA
  exact mul_pos
    (div_pos (pow_pos (by linarith) c) (den_pos hk hx hx1))
    (geom_pos (rho_pos hk hx hx1).le r)

theorem wB_pos {x : ℝ} (hx : 0 < x) (l j : ℕ) :
    0 < wB x l j := by
  unfold wB
  positivity

theorem A_buffer_balance (k : ℕ) (x : ℝ) (r c : ℕ) :
    (1 - x) * wA k x r c = wA k x r (c + 1) := by
  unfold wA
  rw [pow_succ (1 - x) c]
  ring

theorem A_row_sum {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (r : ℕ) :
    (∑ c ∈ Finset.range k, wA k x r c) =
      geom (rho k x) (r + 1) / x := by
  have hd := (den_pos hk hx hx1).ne'
  have hg : x * geom (1 - x) k = 1 - (1 - x) ^ k := by
    simpa using geom_mul (1 - x) k
  have hs :
      geom (1 - x) k / (1 - (1 - x) ^ k) = 1 / x := by
    apply (div_eq_div_iff hd hx.ne').mpr
    linarith only [hg]
  unfold wA
  rw [← Finset.sum_mul, ← Finset.sum_div]
  change geom (1 - x) k / (1 - (1 - x) ^ k) *
      geom (rho k x) (r + 1) = _
  rw [hs]
  ring

theorem A_total {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (r : ℕ) :
    (∑ i ∈ Finset.range (r + 1),
      ∑ c ∈ Finset.range k, wA k x i c) = TA k x r := by
  simp_rw [A_row_sum hk hx hx1]
  unfold TA tri
  rw [← Finset.sum_div]

theorem B_total (x : ℝ) (l : ℕ) :
    (∑ j ∈ Finset.range (l + 1), wB x l j) = TB x l := by
  unfold wB TB geom
  rw [← Finset.sum_div]

theorem B_closed {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (l : ℕ) :
    TB x l =
      (1 - x ^ (l + 1)) / ((1 - x) * x ^ (l + 1)) := by
  have hz : 1 - x ≠ 0 := by linarith
  have hp : x ^ (l + 1) ≠ 0 := pow_ne_zero _ hx.ne'
  unfold TB
  apply (div_eq_div_iff hp (mul_ne_zero hz hp)).mpr
  rw [← geom_mul x (l + 1)]
  ring

theorem B_internal_balance (x : ℝ) (l j : ℕ) :
    x * wB x l j = wB x l (j + 1) := by
  unfold wB
  rw [pow_succ x j]
  ring

theorem B_exit_balance {x : ℝ} (hx : 0 < x) (l : ℕ) :
    x * wB x l l = 1 := by
  unfold wB
  rw [← mul_div_assoc, mul_comm x (x ^ l), ← pow_succ]
  exact div_self (pow_ne_zero _ hx.ne')

theorem B_entry_balance {x : ℝ} (hx : 0 < x) (l : ℕ) :
    (1 - x) * TB x l + 1 = wB x l 0 := by
  have hp : x ^ (l + 1) ≠ 0 := pow_ne_zero _ hx.ne'
  unfold TB wB
  rw [pow_zero]
  apply (eq_div_iff hp).mpr
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp, geom_mul]
  ring

theorem A_entry_weight {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (r : ℕ) :
    wA k x r 0 =
      (1 + rho k x) * geom (rho k x) (r + 1) := by
  have hd := (den_pos hk hx hx1).ne'
  have he : 1 / (1 - (1 - x) ^ k) = 1 + rho k x := by
    unfold rho
    apply (div_eq_iff hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd]
    ring
  unfold wA
  rw [pow_zero, he]

theorem A_rollback (k : ℕ) (x : ℝ) (r : ℕ) :
    (1 - x) * wA (k + 1) x r k =
      rho (k + 1) x * geom (rho (k + 1) x) (r + 1) := by
  exact A_buffer_balance (k + 1) x r k

theorem A_middle_balance (z : ℝ) (r : ℕ) :
    (1 + z) * geom z (r + 1) =
      z * geom z r + geom z (r + 2) := by
  rw [geom_succ_left z (r + 1)]
  have h := geom_succ_left z r
  nlinarith only [h]

theorem A_bottom_balance (z : ℝ) (r : ℕ) :
    (1 + z) * geom z (r + 1) =
      z * geom z r + z * geom z (r + 1) + 1 := by
  have h := geom_succ_left z r
  linarith only [h]

theorem A_exit_balance {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    x * (∑ c ∈ Finset.range k, wA k x 0 c) = 1 := by
  rw [A_row_sum hk hx hx1, geom_one]
  rw [← mul_div_assoc, mul_one, div_self hx.ne']

theorem IPSG_mass_ratio {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (r l : ℕ) :
    (∑ i ∈ Finset.range (r + 1),
      ∑ c ∈ Finset.range k, wA k x i c) /
    (∑ j ∈ Finset.range (l + 1), wB x l j) =
    (tri (rho k x) r / x) /
      ((1 - x ^ (l + 1)) / ((1 - x) * x ^ (l + 1))) := by
  simp only [A_total hk hx hx1, B_total, B_closed hx hx1, TA]

/- ================================================================
   3. Конечные оценки без деления на rho - 1
   ================================================================ -/

theorem TA_bounds {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (r : ℕ) :
    (max 1 (rho k x)) ^ r / x ≤ TA k x r ∧
    TA k x r ≤
      (((r : ℝ) + 1) ^ 2 * (max 1 (rho k x)) ^ r) / x := by
  have hz := (rho_pos hk hx hx1).le
  unfold TA
  exact ⟨div_le_div_of_nonneg_right (tri_lower hz r) hx.le,
    div_le_div_of_nonneg_right (tri_upper hz r) hx.le⟩

theorem TB_bounds {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (l : ℕ) :
    1 / x ^ (l + 1) ≤ TB x l ∧
    TB x l ≤ ((l : ℝ) + 1) / x ^ (l + 1) := by
  unfold TB
  constructor
  · exact div_le_div_of_nonneg_right
      (geom_lower hx.le l) (pow_nonneg hx.le _)
  · apply div_le_div_of_nonneg_right _ (pow_nonneg hx.le _)
    simpa using geom_upper_unit hx.le hx1.le (l + 1)

/- ================================================================
   4. Исправленная экспонента и оптимизация доли
   ================================================================ -/

def a (x : ℝ) : ℝ := -Real.log x

def h (k : ℕ) (x : ℝ) : ℝ :=
  max (Real.log (rho k x)) 0

def c (k : ℕ) (x : ℝ) : ℝ :=
  h k x / (k : ℝ)

def alpha (A B C D : ℝ) : ℝ :=
  (A + B) / (C + D + A + B)

def optimum (A B C D : ℝ) : ℝ :=
  (C * B - D * A) / (C + D + A + B)

def exponent (k : ℕ) (p q : ℝ) : ℝ :=
  |h k p * a q - h k q * a p| /
    (h k p + h k q + (k : ℝ) * (a p + a q))

theorem a_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < a x := by
  unfold a
  exact neg_pos.mpr (Real.log_neg hx hx1)

theorem h_nonneg (k : ℕ) (x : ℝ) : 0 ≤ h k x :=
  le_max_right _ _

theorem c_nonneg (k : ℕ) (x : ℝ) : 0 ≤ c k x :=
  div_nonneg (h_nonneg k x) (Nat.cast_nonneg k)

theorem exponent_nonneg {k : ℕ} (hk : 0 < k)
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    0 ≤ exponent k p q := by
  have h1 := a_pos hp hp1
  have h2 := a_pos hq hq1
  have h3 := h_nonneg k p
  have h4 := h_nonneg k q
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold exponent
  exact div_nonneg (abs_nonneg _)
    (add_nonneg (add_nonneg h3 h4)
      (mul_nonneg hk'.le (add_nonneg h1.le h2.le)))

theorem exponent_symm (k : ℕ) (p q : ℝ) :
    exponent k p q = exponent k q p := by
  unfold exponent
  rw [abs_sub_comm, add_comm (h k p) (h k q),
    add_comm (a p) (a q)]

theorem exponent_diag (k : ℕ) (p : ℝ) :
    exponent k p p = 0 := by
  simp [exponent]

theorem exponent_inactive {k : ℕ} {p q : ℝ}
    (hp : Real.log (rho k p) ≤ 0)
    (hq : Real.log (rho k q) ≤ 0) :
    exponent k p q = 0 := by
  simp [exponent, h, max_eq_right hp, max_eq_right hq]

theorem exponent_equiv {k : ℕ} (hk : 0 < k)
    (p q : ℝ) :
    exponent k p q =
      |c k p * a q - c k q * a p| /
        (c k p + c k q + a p + a q) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn :
      c k p * a q - c k q * a p =
      (h k p * a q - h k q * a p) / (k : ℝ) := by
    unfold c
    ring
  have hd :
      c k p + c k q + a p + a q =
      (h k p + h k q + (k : ℝ) * (a p + a q)) / (k : ℝ) := by
    unfold c
    field_simp [hk'.ne'] <;> ring
  rw [hn, hd, abs_div, abs_of_pos hk']
  unfold exponent
  rw [div_div_div_cancel_right₀ hk'.ne']

theorem share_bounds {A B C D : ℝ}
    (ha : 0 < A) (hb : 0 < B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 < alpha A B C D ∧ alpha A B C D ≤ 1 := by
  unfold alpha
  have hs : 0 < C + D + A + B := by linarith
  exact ⟨div_pos (by linarith) hs,
    (div_le_iff₀ hs).mpr (by linarith)⟩

theorem balance_left {A B C D : ℝ}
    (hs : 0 < C + D + A + B) :
    alpha A B C D * C - (1 - alpha A B C D) * A =
      optimum A B C D := by
  unfold alpha optimum
  field_simp [hs.ne'] <;> ring

theorem balance_right {A B C D : ℝ}
    (hs : 0 < C + D + A + B) :
    (1 - alpha A B C D) * B - alpha A B C D * D =
      optimum A B C D := by
  unfold alpha optimum
  field_simp [hs.ne'] <;> ring

def orientedRate (A B C D t : ℝ) : ℝ :=
  min (max (t * C - (1 - t) * A) 0)
      (max ((1 - t) * B - t * D) 0)

theorem optimal_share {A B C D : ℝ}
    (ha : 0 < A) (hb : 0 < B)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hor : D * A ≤ C * B) :
    orientedRate A B C D (alpha A B C D) = optimum A B C D ∧
    ∀ t : ℝ, orientedRate A B C D t ≤ optimum A B C D := by
  have hs : 0 < C + D + A + B := by linarith
  have he : 0 ≤ optimum A B C D :=
    div_nonneg (sub_nonneg.mpr hor) hs.le
  have hl := balance_left hs
  have hr := balance_right hs
  constructor
  · unfold orientedRate
    rw [hl, hr, max_eq_left he, min_self]
  · intro t
    unfold orientedRate
    rcases le_total t (alpha A B C D) with ht | ht
    · apply le_trans (min_le_left _ _)
      apply max_le _ he
      have hm := mul_nonneg (sub_nonneg.mpr ht)
        (show 0 ≤ C + A by linarith)
      nlinarith only [hl, hm]
    · apply le_trans (min_le_right _ _)
      apply max_le _ he
      have hm := mul_nonneg (sub_nonneg.mpr ht)
        (show 0 ≤ B + D by linarith)
      nlinarith only [hr, hm]

/- ================================================================
   5. Регуляризация логарифма при x → 0+
   ================================================================ -/

def cost : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => (cost n x + 1) / (1 - x)

def psi (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (cost k x)

theorem cost_zero (k : ℕ) :
    cost k 0 = (k : ℝ) := by
  induction k with
  | zero => simp [cost]
  | succ k ih => simp [cost, ih]

theorem cost_nonneg {x : ℝ} (hx : x < 1) (k : ℕ) :
    0 ≤ cost k x := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
      rw [cost]
      exact div_nonneg (by linarith) (by linarith)

theorem cost_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    {k : ℕ} (hk : 0 < k) :
    1 ≤ cost k x := by
  cases k with
  | zero => omega
  | succ k =>
      rw [cost]
      apply (le_div_iff₀ (by linarith : 0 < 1 - x)).mpr
      have h := cost_nonneg hx1 k
      linarith

theorem cost_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1)
    (k : ℕ) :
    cost k x ≤ cost k y := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
      rw [cost, cost]
      have hdx : 0 < 1 - x := by linarith
      have hdy : 0 < 1 - y := by linarith
      have hcy := cost_nonneg hy k
      apply (div_le_div_iff₀ hdx hdy).mpr
      exact mul_le_mul
        (by linarith : cost k x + 1 ≤ cost k y + 1)
        (by linarith : 1 - y ≤ 1 - x)
        hdy.le
        (by linarith)

theorem cost_identity {x : ℝ} (hx : x < 1) (k : ℕ) :
    (1 - x) ^ k * cost k x = geom (1 - x) k := by
  have hz : 1 - x ≠ 0 := by linarith
  induction k with
  | zero => simp [cost]
  | succ k ih =>
      rw [cost, pow_succ, geom_succ]
      calc
        (1 - x) ^ k * (1 - x) * ((cost k x + 1) / (1 - x)) =
            (1 - x) ^ k * (cost k x + 1) := by
              rw [mul_assoc, mul_div_cancel₀ _ hz]
        _ = (1 - x) ^ k * cost k x + (1 - x) ^ k := by ring
        _ = _ := by rw [ih]

theorem rho_regular {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    rho k x = 1 / (x * cost k x) := by
  have hc : 0 < cost k x :=
    lt_of_lt_of_le zero_lt_one (cost_lower hx.le hx1 hk)
  have hd := den_pos hk hx hx1
  have hg : x * geom (1 - x) k = 1 - (1 - x) ^ k := by
    simpa using geom_mul (1 - x) k
  unfold rho
  apply (div_eq_div_iff hd.ne' (mul_pos hx hc).ne').mpr
  rw [← hg, ← cost_identity hx1 k]
  ring

theorem log_rho_regular {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Real.log (rho k x) = a x - psi k x := by
  have hc : 0 < cost k x :=
    lt_of_lt_of_le zero_lt_one (cost_lower hx.le hx1 hk)
  rw [rho_regular hk hx hx1, one_div, Real.log_inv,
    Real.log_mul hx.ne' hc.ne']
  unfold a psi
  ring

theorem psi_nonneg {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 ≤ psi k x :=
  Real.log_nonneg (cost_lower hx.le hx1 hk)

theorem h_le_a {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    h k x ≤ a x := by
  unfold h
  rw [log_rho_regular hk hx hx1]
  exact max_le (sub_le_self _ (psi_nonneg hk hx hx1))
    (a_pos hx hx1).le

theorem oriented_det {k : ℕ} (hk : 0 < k)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    h k q * a p ≤ h k p * a q := by
  have hq : 0 < q := by linarith
  have hp1 : p < 1 := by linarith
  have haq := a_pos hq hq1
  have ha : a q ≤ a p := by
    unfold a
    exact neg_le_neg (Real.log_le_log hp hpq.le)
  have hcp : 0 < cost k p :=
    lt_of_lt_of_le zero_lt_one (cost_lower hp.le hp1 hk)
  have hψ : psi k p ≤ psi k q :=
    Real.log_le_log hcp (cost_mono hpq.le hq1 k)
  have hψp := psi_nonneg hk hp hp1
  have hprod : psi k p * a q ≤ psi k q * a p :=
    mul_le_mul hψ ha haq.le (hψp.trans hψ)
  unfold h
  rw [log_rho_regular hk hp hp1, log_rho_regular hk hq hq1]
  rcases le_total (a q - psi k q) 0 with hz | hz
  · rw [max_eq_right hz, zero_mul]
    exact mul_nonneg (le_max_right _ _) haq.le
  · rw [max_eq_left hz]
    have hm := mul_le_mul_of_nonneg_right
      (le_max_left (a p - psi k p) 0) haq.le
    nlinarith only [hprod, hm]

theorem cost_continuous_zero (k : ℕ) :
    ContinuousAt (cost k) 0 := by
  induction k with
  | zero =>
      change ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0
      exact continuousAt_const
  | succ k ih =>
      change ContinuousAt
        (fun x : ℝ => (cost k x + 1) / (1 - x)) 0
      have hn : ContinuousAt (fun x : ℝ => cost k x + 1) 0 :=
        ih.add continuousAt_const
      have hd : ContinuousAt (fun x : ℝ => 1 - x) 0 :=
        continuousAt_const.sub continuousAt_id
      exact hn.div hd (by norm_num)

theorem psi_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (psi k) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log k)) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hc := cost_continuous_zero k
  have hlog : ContinuousAt (psi k) 0 := by
    unfold psi
    exact hc.log (by rw [cost_zero]; exact hk')
  have ht := hlog.continuousWithinAt
    (s := Set.Ioi (0 : ℝ))
  have he : psi k 0 = Real.log k := by
    simp [psi, cost_zero]
  rw [← he]
  exact ht

theorem a_limit :
    Tendsto a (𝓝[>] (0 : ℝ)) atTop := by
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem inv_a_limit :
    Tendsto (fun x : ℝ => (a x)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp a_limit

theorem eventually_active {k : ℕ} (hk : 0 < k) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, h k x = a x - psi k x := by
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x :=
    self_mem_nhdsWithin
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds
  have hu := (psi_limit hk).eventually
    (eventually_lt_nhds (show Real.log (k : ℝ) <
      Real.log (k : ℝ) + 1 by linarith))
  have hl := a_limit.eventually
    (eventually_ge_atTop (Real.log (k : ℝ) + 1))
  filter_upwards [hp, hx, hu, hl] with x hp' hx' hu' hl'
  unfold h
  rw [log_rho_regular hk hp' hx']
  exact max_eq_left (by linarith)

theorem h_div_a_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun x : ℝ => h k x / a x)
      (𝓝[>] 0) (𝓝 1) := by
  have hone :
      Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds
  have ht :
      Tendsto (fun x : ℝ => 1 - psi k x * (a x)⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
    simpa using hone.sub ((psi_limit hk).mul inv_a_limit)
  apply ht.congr'
  have hp := a_limit.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [eventually_active hk, hp] with x hx ha
  change 1 - psi k x * (a x)⁻¹ = h k x / a x
  rw [hx, sub_div, div_self ha.ne', div_eq_mul_inv]

def firstLimit (k : ℕ) (q : ℝ) : ℝ :=
  (a q - h k q) / ((k : ℝ) + 1)

theorem IPSG_first_limit {k : ℕ} (hk : 0 < k)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun p : ℝ => exponent k p q)
      (𝓝[>] 0) (𝓝 (firstLimit k q)) := by
  have ht := h_div_a_limit hk
  have hu := inv_a_limit
  have hn :
      Tendsto
        (fun p : ℝ => |h k p / a p * a q - h k q|)
        (𝓝[>] 0) (𝓝 (a q - h k q)) := by
    have H := ((ht.mul_const (a q)).sub_const (h k q)).abs
    simpa [abs_of_nonneg (sub_nonneg.mpr (h_le_a hk hq hq1))]
      using H
  have hd :
      Tendsto
        (fun p : ℝ =>
          h k p / a p + h k q * (a p)⁻¹ +
            (k : ℝ) * (1 + a q * (a p)⁻¹))
        (𝓝[>] 0) (𝓝 ((k : ℝ) + 1)) := by
    have H := (ht.add (hu.const_mul (h k q))).add
      (((hu.const_mul (a q)).const_add 1).const_mul (k : ℝ))
    simpa [add_comm] using H
  have hr := hn.div hd (by positivity)
  unfold firstLimit
  apply hr.congr'
  have hp := a_limit.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hp] with p hp'
  change
    |h k p / a p * a q - h k q| /
      (h k p / a p + h k q * (a p)⁻¹ +
        (k : ℝ) * (1 + a q * (a p)⁻¹)) =
    exponent k p q
  have hn' :
      h k p / a p * a q - h k q =
        (h k p * a q - h k q * a p) / a p := by
    field_simp [hp'.ne'] <;> ring
  have hd' :
      h k p / a p + h k q * (a p)⁻¹ +
        (k : ℝ) * (1 + a q * (a p)⁻¹) =
        (h k p + h k q + (k : ℝ) * (a p + a q)) / a p := by
    field_simp [hp'.ne'] <;> ring
  unfold exponent
  rw [hn', hd', abs_div, abs_of_pos hp',
    div_div_div_cancel_right₀ hp'.ne']

theorem IPSG_second_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (firstLimit k) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log k / ((k : ℝ) + 1))) := by
  have ht := (psi_limit hk).div_const ((k : ℝ) + 1)
  apply ht.congr'
  filter_upwards [eventually_active hk] with q hq
  change psi k q / ((k : ℝ) + 1) = firstLimit k q
  unfold firstLimit
  rw [hq]
  ring

/- ================================================================
   6. Дискретный максимум ln(k)/(k+1)
   ================================================================ -/

theorem fifth_power_step {x : ℝ} (hx : 4 ≤ x) :
    (x + 1) ^ 5 ≤ 4 * x ^ 5 := by
  have hm : x + 1 ≤ (5 / 4 : ℝ) * x := by linarith
  have hx0 : 0 ≤ x := by linarith
  calc
    (x + 1) ^ 5 ≤ ((5 / 4 : ℝ) * x) ^ 5 :=
      pow_le_pow_left₀ (by linarith) hm _
    _ = (5 / 4 : ℝ) ^ 5 * x ^ 5 := by rw [mul_pow]
    _ ≤ 4 * x ^ 5 := by
      exact mul_le_mul_of_nonneg_right
        (by norm_num) (pow_nonneg hx0 _)

theorem fifth_power_large (k : ℕ) (hk : 4 ≤ k) :
    (k : ℝ) ^ 5 ≤ (4 : ℝ) ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc
        ((k + 1 : ℕ) : ℝ) ^ 5 =
            ((k : ℝ) + 1) ^ 5 := by simp
        _ ≤ 4 * (k : ℝ) ^ 5 := fifth_power_step hk'
        _ ≤ 4 * (4 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4 : ℝ) ^ (k + 1 + 1) := by
            rw [pow_succ (4 : ℝ) (k + 1)]
            ring

theorem fifth_power_all (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) ^ 5 ≤ (4 : ℝ) ^ (k + 1) := by
  by_cases h4 : 4 ≤ k
  · exact fifth_power_large k h4
  · have hk' : k < 4 := by omega
    interval_cases k <;> norm_num

theorem integer_log_max (k : ℕ) (hk : 2 ≤ k) :
    Real.log (k : ℝ) / ((k : ℝ) + 1) ≤ Real.log 4 / 5 := by
  have hk0 : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_le_log
    (pow_pos hk0 5) (fifth_power_all k hk)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  apply (div_le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 5)).mpr
  nlinarith only [hlog]

theorem integer_log_max_attained :
    (∀ k : ℕ, 2 ≤ k →
      Real.log (k : ℝ) / ((k : ℝ) + 1) ≤ Real.log 4 / 5) ∧
    Real.log ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1) =
      Real.log 4 / 5 := by
  constructor
  · exact integer_log_max
  · norm_num

theorem IPSG_four_limit :
    Tendsto (firstLimit 4) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log 4 / 5)) := by
  have ht := IPSG_second_limit (k := 4) (by norm_num)
  norm_num at ht
  exact ht

/- ================================================================
   7. Кубический порог при k = 2
   ================================================================ -/

theorem cubic_aux {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hc : 1 < x ^ 3 + x) :
    1 < x ^ 2 + x := by
  have ht : x ^ 3 ≤ x ^ 2 := by
    have hm := mul_nonneg (pow_nonneg hx.le 2)
      (sub_nonneg.mpr hx1.le)
    nlinarith only [hm]
  linarith

theorem cost_two {x : ℝ} (hx : 0 < x) :
    cost 2 (1 - x) = (1 + x) / x ^ 2 := by
  norm_num [cost] <;> field_simp [hx.ne'] <;> ring

theorem cubic_threshold {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1)
    (hc : 1 < x ^ 3 + x) :
    -Real.log x < firstLimit 2 (1 - x) := by
  have hq : 0 < 1 - x := by linarith
  have hq1 : 1 - x < 1 := by linarith
  have haux := cubic_aux hx hx1 hc
  have ha : -3 * Real.log x < a (1 - x) := by
    have hlt : 1 - x < x ^ 3 := by linarith
    have hl := Real.log_lt_log hq hlt
    rw [Real.log_pow] at hl
    norm_num at hl
    unfold a
    linarith
  have hp : -3 * Real.log x < psi 2 (1 - x) := by
    have hlt : 1 / x ^ 3 < (1 + x) / x ^ 2 := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have hm := mul_lt_mul_of_pos_left haux (sq_pos_of_pos hx)
      nlinarith only [hm]
    have hl := Real.log_lt_log
      (by positivity : 0 < 1 / x ^ 3) hlt
    rw [one_div, Real.log_inv, Real.log_pow] at hl
    norm_num at hl
    unfold psi
    rw [cost_two hx]
    linarith
  unfold firstLimit h
  rw [log_rho_regular (by norm_num : 0 < 2) hq hq1]
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  rcases le_total (a (1 - x) - psi 2 (1 - x)) 0 with hz | hz
  · rw [max_eq_right hz]
    linarith
  · rw [max_eq_left hz]
    linarith

theorem cubic_eventually {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (hc : 1 < (1 - q) ^ 3 + (1 - q)) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      -Real.log (1 - q) < exponent 2 p q := by
  have hx : 0 < 1 - q := by linarith
  have hx1 : 1 - q < 1 := by linarith
  have ht := cubic_threshold hx hx1 hc
  rw [sub_sub_cancel] at ht
  exact (IPSG_first_limit (k := 2) (by norm_num) hq hq1).eventually
    (eventually_gt_nhds ht)

/- ================================================================
   8. Нулевой аттрактор конечного автомата
   ================================================================ -/

def periodicPoint {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ f^[n] x = x

theorem periodic_after_card {X : Type*} [Fintype X]
    (f : X → X) (x : X) :
    periodicPoint f (f^[Fintype.card X - 1] x) := by
  let N := Fintype.card X
  let g : Fin (N + 1) → X := fun i => f^[i.val] x
  have hn : ¬ Function.Injective g := by
    intro hi
    have hc := Fintype.card_le_of_injective g hi
    simp only [Fintype.card_fin] at hc
    unfold N at hc
    omega
  have hp : ∃ i j : Fin (N + 1), i ≠ j ∧ g i = g j := by
    by_contra he
    apply hn
    intro i j hij
    by_contra hne
    exact he ⟨i, j, hne, hij⟩
  obtain ⟨i, j, hij, he⟩ := hp
  have hne : i.val ≠ j.val := by
    intro h
    exact hij (Fin.ext h)
  have hpair :
      ∃ u v : ℕ, u < v ∧ v ≤ N ∧ f^[u] x = f^[v] x := by
    change f^[i.val] x = f^[j.val] x at he
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i.val, j.val, h, by omega, he⟩
    · exact ⟨j.val, i.val, h, by omega, he.symm⟩
  obtain ⟨u, v, huv, hv, heq⟩ := hpair
  have hu : u ≤ N - 1 := by omega
  have hp0 : f^[v - u] (f^[u] x) = f^[u] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel huv.le]
    exact heq.symm
  change periodicPoint f (f^[N - 1] x)
  refine ⟨v - u, by omega, ?_⟩
  have hs : N - 1 = (N - 1 - u) + u := by omega
  rw [hs, Function.iterate_add_apply]
  rw [← Function.iterate_add_apply,
    Nat.add_comm (v - u) (N - 1 - u),
    Function.iterate_add_apply, hp0]

structure StationaryEvents (X : Type*) (f₀ f₁ : X → X)
    (q : ℝ) where
  mass : (X → Prop) → ℝ
  nonneg : ∀ E : X → Prop, 0 ≤ mass E
  total : mass (fun _ => True) = 1
  mono : ∀ E F : X → Prop, (∀ x, E x → F x) → mass E ≤ mass F
  balance : ∀ E : X → Prop,
    mass E =
      (1 - q) * mass (fun x => E (f₀ x)) +
        q * mass (fun x => E (f₁ x))

theorem zero_word_bound {X : Type*} {f₀ f₁ : X → X}
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : StationaryEvents X f₀ f₁ q)
    (E : X → Prop) (n : ℕ) :
    (1 - q) ^ n * μ.mass (fun x => E (f₀^[n] x)) ≤ μ.mass E := by
  induction n generalizing E with
  | zero => simp
  | succ n ih =>
      have h := ih (fun x => E (f₀ x))
      have hm := mul_le_mul_of_nonneg_left h
        (sub_nonneg.mpr hq1)
      have hb := μ.balance E
      have hn := mul_nonneg hq (μ.nonneg (fun x => E (f₁ x)))
      simp only [Function.iterate_succ_apply']
      rw [pow_succ]
      nlinarith only [hm, hb, hn]

theorem zero_attractor_ceiling {X : Type*} [Fintype X]
    {f₀ f₁ : X → X} {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : StationaryEvents X f₀ f₁ q)
    (D : X → Prop)
    (hD : ∀ x, periodicPoint f₀ x → D x) :
    (1 - q) ^ (Fintype.card X - 1) ≤ μ.mass D := by
  let n := Fintype.card X - 1
  have hm : 1 ≤ μ.mass (fun x => D (f₀^[n] x)) := by
    rw [← μ.total]
    apply μ.mono
    intro x _
    exact hD _ (periodic_after_card f₀ x)
  have hp := pow_nonneg (sub_nonneg.mpr hq1) n
  have h := mul_le_mul_of_nonneg_left hm hp
  rw [mul_one] at h
  exact h.trans (zero_word_bound hq hq1 μ D n)

/- ================================================================
   9. Multi-Gear. Корень и передаточный полином
   ================================================================ -/

namespace MG

def P (D : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => D
  | n + 2 => D * (P D (n + 1) + P D n)

@[simp]
theorem P_zero (D : ℝ) : P D 0 = 1 := rfl

@[simp]
theorem P_one (D : ℝ) : P D 1 = D := rfl

theorem P_rec (D : ℝ) (n : ℕ) :
    P D (n + 2) = D * (P D (n + 1) + P D n) := rfl

theorem P_pos {D : ℝ} (hD : 0 < D) (n : ℕ) :
    0 < P D n := by
  have hh : ∀ m : ℕ, 0 < P D m ∧ 0 < P D (m + 1) := by
    intro m
    induction m with
    | zero => simp [hD]
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        change 0 < P D (m + 2)
        rw [P_rec]
        exact mul_pos hD (add_pos ih.2 ih.1)
  exact (hh n).1

theorem P_two_checks :
    P 2 2 = 6 ∧ P (1 / 2) 2 = 3 / 4 := by
  norm_num [P]

theorem characteristic {θ u : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hu : 0 < u) :
    u + u ^ 2 = θ / (1 - θ) ↔
      (u⁻¹) ^ 2 = ((1 - θ) / θ) * (u⁻¹ + 1) := by
  have hz : 1 - θ ≠ 0 := by linarith
  constructor
  · intro h
    have he := (eq_div_iff hz).mp h
    field_simp [hθ.ne', hu.ne']
    nlinarith only [he]
  · intro h
    field_simp [hθ.ne', hu.ne'] at h
    apply (eq_div_iff hz).mpr
    nlinarith only [h]

theorem neutral_root :
    (1 : ℝ) + 1 ^ 2 = (2 / 3) / (1 - 2 / 3) := by
  norm_num

theorem root_unique {u v t : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hu' : u + u ^ 2 = t) (hv' : v + v ^ 2 = t) :
    u = v := by
  have he : (u - v) * (1 + u + v) = 0 := by nlinarith
  have hn : 1 + u + v ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)

theorem transfer_power {D z : ℝ}
    (hz : z ^ 2 = D * (z + 1)) (n : ℕ) :
    z ^ (n + 2) = D * (z ^ (n + 1) + z ^ n) := by
  rw [pow_add z n 2, hz, pow_succ z n]
  ring

theorem transfer_bounds {D z L U : ℝ}
    (hD : 0 < D)
    (hz : z ^ 2 = D * (z + 1))
    (hl : L ≤ 1) (hu : 1 ≤ U)
    (hl1 : L * z ≤ D) (hu1 : D ≤ U * z)
    (n : ℕ) :
    L * z ^ n ≤ P D n ∧ P D n ≤ U * z ^ n := by
  let Q : ℕ → Prop := fun i =>
    L * z ^ i ≤ P D i ∧ P D i ≤ U * z ^ i
  have hh : ∀ m : ℕ, Q m ∧ Q (m + 1) := by
    intro m
    induction m with
    | zero =>
        simp [Q, hl, hu, hl1, hu1]
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        change L * z ^ (m + 2) ≤ P D (m + 2) ∧
          P D (m + 2) ≤ U * z ^ (m + 2)
        rw [P_rec, transfer_power hz]
        have h1 := mul_le_mul_of_nonneg_left
          (add_le_add ih.2.1 ih.1.1) hD.le
        have h2 := mul_le_mul_of_nonneg_left
          (add_le_add ih.2.2 ih.1.2) hD.le
        constructor
        · nlinarith only [h1]
        · nlinarith only [h2]
  exact (hh n).1

/- M = t + 1. Параметр b задаёт общую нормировку ворот. -/

def leftGate (D b : ℝ) (t n m : ℕ) : ℝ :=
  D ^ t * b * D ^ (m + 1) * P D n

def rightGate (D b : ℝ) (n m : ℕ) : ℝ :=
  b / D ^ m * P D⁻¹ n

theorem gate_ratio {D b : ℝ} (hD : 0 < D) (hb : 0 < b)
    (t n m : ℕ) :
    rightGate D b n m / leftGate D b t n m =
      P D⁻¹ n / (D ^ (t + 1 + 2 * m) * P D n) := by
  have hp := P_pos hD n
  have he : t + 1 + 2 * m = t + (m + 1) + m := by omega
  unfold rightGate leftGate
  rw [he, pow_add D (t + (m + 1)) m, pow_add D t (m + 1)]
  field_simp [hD.ne', hb.ne', hp.ne'] <;> ring

theorem literal_gate_counterexample :
    ((5 / 16 : ℝ) / 64 = 5 / 1024) ∧
    ((5 / 16 : ℝ) / 64 ≠ 1 / 128) ∧
    ((39 / 16 : ℝ) / (102 + 39 / 16) = 13 / 557) := by
  norm_num

theorem repaired_gate_check :
    ((9 / 16 : ℝ) / 72 = 1 / 128) ∧
    ((43 / 16 : ℝ) / (110 + 43 / 16) = 43 / 1803) := by
  norm_num

/- ================================================================
   10. Строгая хорда
   ================================================================ -/

def N (x : ℝ) : ℝ := Real.log (1 + x + x ^ 2)

def D (x : ℝ) : ℝ := Real.log (1 + x)

def J (x : ℝ) : ℝ :=
  (1 + 2 * x) * (1 + x) / (1 + x + x ^ 2)

def H (x : ℝ) : ℝ := N x / D x

theorem D_pos {x : ℝ} (hx : 0 < x) : 0 < D x := by
  unfold D
  exact Real.log_pos (by linarith)

theorem N_pos {x : ℝ} (hx : 0 < x) : 0 < N x := by
  unfold N
  exact Real.log_pos (by nlinarith [sq_nonneg x])

theorem J_strict {x y : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hxy : x < y) :
    J x < J y := by
  have hy : 0 < y := by linarith
  have hdx : 0 < 1 + x + x ^ 2 := by positivity
  have hdy : 0 < 1 + y + y ^ 2 := by positivity
  have hf : 0 < 2 + x + y - x * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hy.le]
  have hm := mul_pos (sub_pos.mpr hxy) hf
  unfold J
  apply (div_lt_div_iff₀ hdx hdy).mpr
  nlinarith only [hm]

theorem deriv_N {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt N ((1 + 2 * x) / (1 + x + x ^ 2)) x := by
  have hn : 1 + x + x ^ 2 ≠ 0 := by positivity
  have hd :
      HasDerivAt (fun y : ℝ => 1 + y + y ^ 2) (1 + 2 * x) x := by
    convert
      (((hasDerivAt_id' x).const_add (1 : ℝ)).add
        ((hasDerivAt_id' x).pow 2)) using 1
    <;> norm_num
    <;> ring
  exact hd.log hn

theorem deriv_D {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt D (1 / (1 + x)) x := by
  have hn : 1 + x ≠ 0 := by positivity
  exact ((hasDerivAt_id' x).const_add (1 : ℝ)).log hn

def K (t x : ℝ) : ℝ := t * D x - N x

theorem deriv_K (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (K t) ((t - J x) / (1 + x)) x := by
  have h1 : 1 + x ≠ 0 := by positivity
  have h2 : 1 + x + x ^ 2 ≠ 0 := by positivity
  have he :
      (t - J x) / (1 + x) =
        t * (1 / (1 + x)) - (1 + 2 * x) / (1 + x + x ^ 2) := by
    unfold J
    field_simp [h1, h2] <;> ring
  rw [he]
  exact ((deriv_D hx).const_mul t).sub (deriv_N hx)

theorem tangent_left {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    N u < J u * D u := by
  have hm : StrictMonoOn (K (J u)) (Set.Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (deriv_K (J u) hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x ≤ 1 := hx.2.le.trans hu1
      have hj := J_strict hx.1.le hx1 hx.2
      rw [(deriv_K (J u) hx.1.le).deriv]
      exact div_pos (sub_pos.mpr hj) (add_pos zero_lt_one hx.1)
  have ht := hm
    (show (0 : ℝ) ∈ Set.Icc 0 u from ⟨le_rfl, hu.le⟩)
    (show u ∈ Set.Icc 0 u from ⟨hu.le, le_rfl⟩) hu
  have h0 : K (J u) 0 = 0 := by
    simp [K, N, D]
  rw [h0] at ht
  unfold K at ht
  linarith

theorem tangent_right {u w : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    J u * (D w - D u) < N w - N u := by
  have hm : StrictMonoOn (fun x => -K (J u) x) (Set.Icc u w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      have hx0 : 0 ≤ x := hu.le.trans hx.1
      exact (deriv_K (J u) hx0).neg.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hu.le.trans hx.1.le
      have hj := J_strict hu.le hu1 hx.1
      have hder :
          HasDerivAt (fun y => -K (J u) y)
            (-((J u - J x) / (1 + x))) x :=
        (deriv_K (J u) hx0).neg
      rw [hder.deriv]
      exact neg_pos.mpr
        (div_neg_of_neg_of_pos (sub_neg.mpr hj) (by linarith))
  have ht := hm
    (show u ∈ Set.Icc u w from ⟨le_rfl, huw.le⟩)
    (show w ∈ Set.Icc u w from ⟨huw.le, le_rfl⟩) huw
  change -K (J u) u < -K (J u) w at ht
  unfold K at ht
  linarith

theorem strict_chord {u w : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    N u * D w < N w * D u := by
  have hd := D_pos hu
  have hdw : D u < D w := by
    unfold D
    exact Real.log_lt_log (by linarith) (by linarith)
  have hl := tangent_left hu hu1
  have hr := tangent_right hu hu1 huw
  have h1 := mul_lt_mul_of_pos_right hl (sub_pos.mpr hdw)
  have h2 := mul_lt_mul_of_pos_right hr hd
  nlinarith only [h1, h2]

theorem H_strict {u w : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w) :
    H u < H w := by
  unfold H
  apply (div_lt_div_iff₀ (D_pos hu) (D_pos (hu.trans huw))).mpr
  exact strict_chord hu hu1 huw

/- ================================================================
   11. Алгебраический зазор MG > SA > BOS
   ================================================================ -/

def F (d f t : ℝ) : ℝ := d + t * (f - d)

def G (d g t : ℝ) : ℝ := d - t * (d - g)

def rate (a b d f g t : ℝ) : ℝ :=
  (b * F d f t + a * G d g t) / (2 * (b + G d g t))

def SA (a b d : ℝ) : ℝ := d * (a + b) / (2 * a)

def BOS (d : ℝ) : ℝ := d / 2

theorem gap_identity (a b f g t : ℝ) :
    a * (b * F (a - b) f t + a * G (a - b) g t) -
      (a - b) * (a + b) * (b + G (a - b) g t) =
    t * b * (a * (f - (a - b)) - b * ((a - b) - g)) := by
  unfold F G
  ring

theorem SA_gt_BOS {a b : ℝ}
    (hb : 0 < b) (hba : b < a) :
    BOS (a - b) < SA a b (a - b) := by
  have ha : 0 < a := by linarith
  unfold BOS SA
  apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)
    (by positivity : 0 < 2 * a)).mpr
  nlinarith [mul_pos hb (sub_pos.mpr hba)]

theorem rate_gt_SA {a b f g t : ℝ}
    (hb : 0 < b) (hba : b < a)
    (ht : 0 < t)
    (hg : 0 ≤ G (a - b) g t)
    (hch : b * ((a - b) - g) < a * (f - (a - b))) :
    SA a b (a - b) < rate a b (a - b) f g t := by
  have ha : 0 < a := by linarith
  have hden : 0 < b + G (a - b) g t := by linarith
  have hid := gap_identity a b f g t
  have hp := mul_pos (mul_pos ht hb) (sub_pos.mpr hch)
  unfold SA rate
  apply (div_lt_div_iff₀ (by positivity : 0 < 2 * a)
    (by positivity : 0 < 2 * (b + G (a - b) g t))).mpr
  nlinarith only [hid, hp]

theorem admissible_share {d g : ℝ}
    (hd : 0 < d) (hg : g < d) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < G d g t := by
  let t := min 1 (d / (d - g)) / 2
  have hden : 0 < d - g := by linarith
  have hp : 0 < d / (d - g) := div_pos hd hden
  have hm : 0 < min 1 (d / (d - g)) := lt_min zero_lt_one hp
  have ht : 0 < t := by
    unfold t
    exact div_pos hm (by norm_num)
  have h1 := min_le_left (1 : ℝ) (d / (d - g))
  have h2 := min_le_right (1 : ℝ) (d / (d - g))
  have hlt : t < d / (d - g) := by
    unfold t
    linarith
  have hmul := (lt_div_iff₀ hden).mp hlt
  refine ⟨t, ht, ?_, ?_⟩
  · unfold t
    linarith
  · unfold G
    linarith

theorem strict_chain {u w t : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (huw : u < w)
    (ht : 0 < t)
    (hg : 0 ≤ G (N w - N u) (N w - N u - D w) t) :
    let a := N w
    let b := N u
    let d := a - b
    let f := d + D u
    let g := d - D w
    BOS d < SA a b d ∧ SA a b d < rate a b d f g t := by
  dsimp only
  have hb := N_pos hu
  have hba : N u < N w := by
    unfold N
    apply Real.log_lt_log (by positivity)
    nlinarith [mul_pos (sub_pos.mpr huw)
      (show 0 < u + w by linarith)]
  have hc := strict_chord hu hu1 huw
  constructor
  · exact SA_gt_BOS hb hba
  · apply rate_gt_SA hb hba ht hg
    nlinarith only [hc]

theorem boundary_rate {a b f g : ℝ}
    (hb : 0 < b) (hba : b < a) (hg : g < a - b) :
    rate a b (a - b) f g ((a - b) / ((a - b) - g)) =
      (a - b) * (f - g) / (2 * ((a - b) - g)) := by
  have hn : a - b - g ≠ 0 := by
    linarith only [hg, hba]
  have hz : G (a - b) g ((a - b) / (a - b - g)) = 0 := by
    unfold G
    rw [div_mul_cancel₀ _ hn, sub_self]
  unfold rate
  simp only [hz, mul_zero, add_zero]
  unfold F
  field_simp [hb.ne', hn] <;> ring

/- ================================================================
   12. Внешний рубеж MG

   err n означает фактическую стационарную ошибку.
   action n означает вычисленное действие блоков.
   polyError означает конечный полиномиальный множитель.
   ================================================================ -/

structure SpineEstimate (E : ℝ) where
  size : ℕ → ℝ
  err : ℕ → ℝ
  action : ℕ → ℝ
  polyError : ℕ → ℝ
  size_pos : ∀ n, 0 < size n
  err_pos : ∀ n, 0 < err n
  err_le_one : ∀ n, err n ≤ 1
  finite_bound : ∀ n,
    |(-Real.log (err n)) - action n| ≤ polyError n
  action_limit :
    Tendsto (fun n => action n / size n) atTop (𝓝 E)
  overhead_limit :
    Tendsto (fun n => polyError n / size n) atTop (𝓝 0)

theorem stationary_rate {E : ℝ} (W : SpineEstimate E) :
    Tendsto (fun n => -Real.log (W.err n) / W.size n)
      atTop (𝓝 E) := by
  have hlo :
      Tendsto (fun n : ℕ => W.action n / W.size n -
        W.polyError n / W.size n) atTop (𝓝 E) := by
    simpa using W.action_limit.sub W.overhead_limit
  have hhi :
      Tendsto (fun n : ℕ => W.action n / W.size n +
        W.polyError n / W.size n) atTop (𝓝 E) := by
    simpa using W.action_limit.add W.overhead_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro n
    change W.action n / W.size n - W.polyError n / W.size n ≤
      -Real.log (W.err n) / W.size n
    have h := (abs_le.mp (W.finite_bound n)).1
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (W.size_pos n).le
    linarith only [h]
  · intro n
    change -Real.log (W.err n) / W.size n ≤
      W.action n / W.size n + W.polyError n / W.size n
    have h := (abs_le.mp (W.finite_bound n)).2
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (W.size_pos n).le
    linarith only [h]

end MG

/- ================================================================
   13. TV. Алгебраическое ядро универсальной верхней оценки
   ================================================================ -/

namespace TV

theorem event_cross_bound {x y r : ℝ}
    (hx : x ≤ 1) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hr : 1 ≤ r)
    (hcross : x * (1 - y) ≤ r ^ 2 * y * (1 - x)) :
    x - y ≤ (r - 1) / (r + 1) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hs : 4 * y * (1 - x) ≤ (1 - (x - y)) ^ 2 := by
    nlinarith [sq_nonneg (y - (1 - x))]
  have hm := mul_le_mul_of_nonneg_left hs hr2
  have hsq :
      (1 + (x - y)) ^ 2 ≤ (r * (1 - (x - y))) ^ 2 := by
    nlinarith only [hm, hcross]
  have hp : 0 ≤ r * (1 - (x - y)) :=
    mul_nonneg hr0.le (by linarith)
  have hlin : 1 + (x - y) ≤ r * (1 - (x - y)) := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    have ht := mul_pos (sub_pos.mpr hlt)
      (show 0 < 1 + (x - y) + r * (1 - (x - y)) by
        linarith only [hp, hxy])
    nlinarith only [ht, hsq]
  apply (le_div_iff₀ (by linarith : 0 < r + 1)).mpr
  nlinarith only [hlin]

theorem event_abs_bound {x y r : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hr : 1 ≤ r)
    (hxy : x * (1 - y) ≤ r ^ 2 * y * (1 - x))
    (hyx : y * (1 - x) ≤ r ^ 2 * x * (1 - y)) :
    |x - y| ≤ (r - 1) / (r + 1) := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact event_cross_bound hx1 hy0 h hr hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact event_cross_bound hy1 hx0 h hr hyx

theorem tree_log_width {a b n x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -n * y ≤ a * x - b * y ∧ a * x - b * y ≤ n * x := by
  constructor
  · nlinarith [mul_nonneg ha hx,
      mul_nonneg (show 0 ≤ n - b by linarith) hy]
  · nlinarith [mul_nonneg hb hy,
      mul_nonneg (show 0 ≤ n - a by linarith) hx]

/- ================================================================
   14. Отражённая лестница
   ================================================================ -/

def ladderUp (r : ℝ) (i : ℕ) : ℝ := r ^ i

def ladderDown (r : ℝ) (s i : ℕ) : ℝ := r ^ (s - 1 - i)

theorem ladder_balance {θ r : ℝ}
    (hr : θ = (1 - θ) * r) (i : ℕ) :
    θ * ladderUp r i = (1 - θ) * ladderUp r (i + 1) := by
  unfold ladderUp
  rw [pow_succ]
  calc
    θ * r ^ i = ((1 - θ) * r) * r ^ i :=
      congrArg (fun z : ℝ => z * r ^ i) hr
    _ = _ := by ring

theorem geom_double (r : ℝ) (n : ℕ) :
    geom r (2 * n) = (1 + r ^ n) * geom r n := by
  rw [two_mul]
  unfold geom
  rw [Finset.sum_range_add]
  simp_rw [pow_add]
  rw [← Finset.mul_sum]
  ring

def ladderEvenTV (r : ℝ) (n : ℕ) : ℝ :=
  (r ^ n * geom r n - geom r n) / geom r (2 * n)

theorem ladder_even_formula {r : ℝ} (hr : 1 ≤ r)
    {n : ℕ} (hn : 0 < n) :
    ladderEvenTV r n = (r ^ n - 1) / (r ^ n + 1) := by
  have hr0 : 0 ≤ r := by linarith
  have hg : 0 < geom r n := by
    cases n with
    | zero => omega
    | succ n => exact geom_pos hr0 n
  have hp : 0 < 1 + r ^ n := by positivity
  have hp' : 0 < r ^ n + 1 := by positivity
  unfold ladderEvenTV
  rw [geom_double]
  apply (div_eq_div_iff (mul_pos hp hg).ne' hp'.ne').mpr
  ring

theorem bernoulli_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      push_cast
      have hm := mul_le_mul_of_nonneg_right ih
        (show 0 ≤ 1 + x by linarith)
      have hn : 0 ≤ (n : ℝ) := by positivity
      nlinarith [mul_nonneg hn (sq_nonneg x)]

theorem ladder_limit {r : ℕ → ℝ}
    (hr : ∀ n : ℕ, 1 ≤ r n)
    (hg : Tendsto (fun n : ℕ => (n : ℝ) * (r n - 1))
      atTop atTop) :
    Tendsto (fun n : ℕ => ladderEvenTV (r n) n)
      atTop (𝓝 1) := by
  have hmono :
      (fun n : ℕ => (n : ℝ) * (r n - 1)) ≤
        (fun n : ℕ => (r n) ^ n) := by
    intro n
    change (n : ℝ) * (r n - 1) ≤ (r n) ^ n
    have h := bernoulli_power (sub_nonneg.mpr (hr n)) n
    rw [show 1 + (r n - 1) = r n by ring] at h
    linarith only [h]
  have hp :
      Tendsto (fun n : ℕ => (r n) ^ n) atTop atTop :=
    tendsto_atTop_mono hmono hg
  have hmono' :
      (fun n : ℕ => (r n) ^ n) ≤
        (fun n : ℕ => (r n) ^ n + 1) := by
    intro n
    change (r n) ^ n ≤ (r n) ^ n + 1
    exact le_add_of_nonneg_right zero_le_one
  have hp' :
      Tendsto (fun n : ℕ => (r n) ^ n + 1) atTop atTop :=
    tendsto_atTop_mono hmono' hp
  have hu :
      Tendsto (fun n : ℕ => ((r n) ^ n + 1)⁻¹)
        atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hp'
  have hone :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have ht :
      Tendsto (fun n : ℕ => 1 - 2 * ((r n) ^ n + 1)⁻¹)
        atTop (𝓝 1) := by
    simpa using hone.sub (hu.const_mul 2)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change 1 - 2 * ((r n) ^ n + 1)⁻¹ = ladderEvenTV (r n) n
  rw [ladder_even_formula (hr n) hn]
  have hr0 : 0 < r n := by linarith [hr n]
  have hd : (r n) ^ n + 1 ≠ 0 := by positivity
  field_simp [hd] <;> ring

theorem odd_ladder_counterexample :
    (((4 : ℝ) ^ 2 - 1) * (4 ^ 1 - 1) / (4 ^ 3 - 1) = 5 / 7) ∧
    ((5 / 7 : ℝ) ≠ 7 / 9) := by
  norm_num

/- ================================================================
   15. Экспоненциальная TV-чувствительность IPSG

   Нормировка обеих масс на x^(m+1).
   ================================================================ -/

def scaledA (x : ℝ) (m : ℕ) : ℝ :=
  x ^ m * tri (rho 4 x) m

def scaledB (x : ℝ) (m : ℕ) : ℝ :=
  x * geom x m

def phase (x : ℝ) (m : ℕ) : ℝ :=
  scaledA x m / (scaledA x m + scaledB x m)

def low (m : ℕ) : ℝ :=
  1 / ((m : ℝ) * 4 ^ m)

def high (m : ℕ) : ℝ :=
  (m : ℝ) / 4 ^ m

theorem scaledA_eq {x : ℝ} (hx : 0 < x) (m : ℕ) :
    scaledA x m = x ^ (m + 1) * TA 4 x m := by
  unfold scaledA TA
  rw [pow_succ, mul_assoc, mul_div_cancel₀ _ hx.ne']

theorem scaledB_eq {x : ℝ} (hx : 0 < x) (m : ℕ) :
    scaledB x (m + 1) = x ^ (m + 2) * TB x m := by
  have hp : x ^ (m + 1) ≠ 0 := pow_ne_zero _ hx.ne'
  unfold scaledB TB
  rw [pow_succ x (m + 1), mul_comm (x ^ (m + 1)) x,
    mul_assoc, mul_div_cancel₀ _ hp]

theorem geom_large {z : ℝ} (hz : 2 ≤ z) (m : ℕ) :
    geom z (m + 1) ≤ 2 * z ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [geom_succ z (m + 1), pow_succ]
      have hz0 : 0 ≤ z := by linarith
      have hm := mul_le_mul_of_nonneg_left hz (pow_nonneg hz0 m)
      nlinarith only [ih, hm]

theorem tri_large {z : ℝ} (hz : 2 ≤ z) (m : ℕ) :
    tri z m ≤ 4 * z ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [tri_succ]
      have hg := geom_large hz (m + 1)
      have hz0 : 0 ≤ z := by linarith
      have hm := mul_le_mul_of_nonneg_left hz (pow_nonneg hz0 m)
      rw [pow_succ] at hg ⊢
      nlinarith only [ih, hg, hm]

theorem geom_small {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (m : ℕ) :
    geom x m ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [geom_succ_left]
      nlinarith [mul_le_mul_of_nonneg_left ih hx]

theorem rho_four_product {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1 / 16) :
    1 - 4 * x ≤ 4 * x * rho 4 x ∧ 4 * x * rho 4 x ≤ 1 := by
  have hx' : x < 1 := by linarith
  have hd := den_pos (k := 4) (by norm_num) hx hx'
  have h1 : 0 ≤ x ^ 2 := sq_nonneg _
  have h2 : 0 ≤ x ^ 3 := by positivity
  have h3 : 0 ≤ x ^ 4 := by positivity
  have h4 : x ^ 3 ≤ x ^ 2 := by
    nlinarith [mul_nonneg h1 (show 0 ≤ 1 - x by linarith)]
  have h5 : x ^ 4 ≤ x ^ 3 := by
    nlinarith [mul_nonneg h2 (show 0 ≤ 1 - x by linarith)]
  have h6 : x ^ 5 ≤ x ^ 4 := by
    nlinarith [mul_nonneg h3 (show 0 ≤ 1 - x by linarith)]
  have h7 : x ^ 3 ≤ x ^ 2 / 16 := by
    nlinarith [mul_nonneg h1 (show 0 ≤ 1 / 16 - x by linarith)]
  unfold rho
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith only [h1, h3, h4]
  · apply (div_le_iff₀ hd).mpr
    nlinarith only [h1, h3, h5, h6, h7]

theorem rho_four_large {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1 / 16) :
    2 ≤ rho 4 x := by
  have hp := (rho_four_product hx hx1).1
  by_contra hn
  have hh := mul_lt_mul_of_pos_left
    (lt_of_not_ge hn) (show 0 < 4 * x by positivity)
  nlinarith only [hp, hh, hx1]

theorem bernoulli_minus {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      push_cast
      have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      have hn : 0 ≤ (m : ℝ) := by positivity
      have hs : 0 ≤ x * x := mul_nonneg hx hx
      have hp := mul_nonneg hn hs
      nlinarith only [hm, hp]

theorem scaledA_bounds {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1 / 16) (m : ℕ) :
    1 - (m : ℝ) * (4 * x) ≤ 4 ^ m * scaledA x m ∧
    4 ^ m * scaledA x m ≤ 4 := by
  have hz := rho_four_large hx hx1
  have hz0 : 0 ≤ rho 4 x := by linarith
  have hp := rho_four_product hx hx1
  have hlow := (geom_last hz0 m).trans (tri_last hz0 m)
  have hupp := tri_large hz m
  have hfactor : 0 ≤ (4 : ℝ) ^ m * x ^ m := by positivity
  have he :
      (4 * x * rho 4 x) ^ m =
        (4 : ℝ) ^ m * x ^ m * rho 4 x ^ m := by
    rw [mul_pow, mul_pow]
  have h0 : 0 ≤ 1 - 4 * x := by linarith
  have hfirst := bernoulli_minus
    (show 0 ≤ 4 * x by positivity)
    (show 4 * x ≤ 1 by linarith) m
  have hsecond :
      (1 - 4 * x) ^ m ≤ (4 * x * rho 4 x) ^ m :=
    pow_le_pow_left₀ h0 hp.1 m
  have hthird : (4 * x * rho 4 x) ^ m ≤ 1 :=
    pow_le_one₀
      (show 0 ≤ 4 * x * rho 4 x by positivity) hp.2
  rw [he] at hsecond hthird
  have hl := mul_le_mul_of_nonneg_left hlow hfactor
  have hu := mul_le_mul_of_nonneg_left hupp hfactor
  unfold scaledA
  constructor
  · calc
      1 - (m : ℝ) * (4 * x)
          ≤ (1 - 4 * x) ^ m := hfirst
      _ ≤ (4 : ℝ) ^ m * x ^ m * rho 4 x ^ m := hsecond
      _ ≤ (4 : ℝ) ^ m * x ^ m * tri (rho 4 x) m := hl
      _ = (4 : ℝ) ^ m * (x ^ m * tri (rho 4 x) m) := by
        rw [mul_assoc]
  · calc
      (4 : ℝ) ^ m * (x ^ m * tri (rho 4 x) m)
          = (4 : ℝ) ^ m * x ^ m * tri (rho 4 x) m := by
            rw [mul_assoc]
      _ ≤ (4 : ℝ) ^ m * x ^ m * (4 * rho 4 x ^ m) := hu
      _ = 4 * ((4 : ℝ) ^ m * x ^ m * rho 4 x ^ m) := by ring
      _ ≤ 4 * 1 :=
        mul_le_mul_of_nonneg_left hthird (by norm_num)
      _ = 4 := by norm_num

theorem scaledB_bounds {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1 / 16)
    {m : ℕ} (hm : 0 < m) :
    x ≤ scaledB x m ∧ scaledB x m ≤ 2 * x := by
  have hg : 1 ≤ geom x m := by
    cases m with
    | zero => omega
    | succ m => exact geom_lower hx.le m
  have hu := geom_small hx.le (by linarith : x ≤ 1 / 2) m
  unfold scaledB
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hg hx.le]
  · nlinarith [mul_le_mul_of_nonneg_left hu hx.le]

theorem high_small (m : ℕ) (hm : 4 ≤ m) :
    16 * (m : ℝ) ≤ (4 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [pow_succ]
      push_cast
      nlinarith only [hm', ih]

theorem parameter_bounds (m : ℕ) (hm : 4 ≤ m) :
    0 < low m ∧ low m ≤ high m ∧ high m ≤ 1 / 16 := by
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hp : 0 < (4 : ℝ) ^ m := by positivity
  have hsq : (1 : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  unfold low high
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_le_div_iff₀ (mul_pos hm0 hp) hp).mpr
    have hmul := mul_le_mul_of_nonneg_right hsq hp.le
    calc
      1 * (4 : ℝ) ^ m
          ≤ ((m : ℝ) * (m : ℝ)) * (4 : ℝ) ^ m := hmul
      _ = (m : ℝ) * ((m : ℝ) * (4 : ℝ) ^ m) := by
        rw [mul_assoc]
  · apply (div_le_iff₀ hp).mpr
    linarith [high_small m hm]

theorem scaledA_pos {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1 / 16) (m : ℕ) :
    0 < scaledA x m := by
  have hz : 0 ≤ rho 4 x := by
    linarith [rho_four_large hx hx1]
  have hl := (geom_pos hz m).trans_le (tri_last hz m)
  unfold scaledA
  exact mul_pos (pow_pos hx m) hl

theorem phase_bounds {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1 / 16)
    {m : ℕ} (hm : 0 < m) :
    0 ≤ phase x m ∧ phase x m ≤ 1 := by
  have ha := scaledA_pos hx hx1 m
  have hb := (scaledB_bounds hx hx1 hm).1
  have hd : 0 < scaledA x m + scaledB x m := by linarith
  unfold phase
  exact ⟨div_nonneg ha.le hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩

theorem low_phase (m : ℕ) (hm : 4 ≤ m) :
    1 - 4 / (m : ℝ) ≤ phase (low m) m := by
  have hpar := parameter_bounds m hm
  have hx := hpar.1
  have hx1 := hpar.2.1.trans hpar.2.2
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hp : 0 < (4 : ℝ) ^ m := by positivity
  have hp8 : (8 : ℝ) ≤ 4 ^ m := by
    linarith [high_small m hm]
  have ha := (scaledA_bounds hx hx1 m).1
  have hb := scaledB_bounds hx hx1 (show 0 < m by omega)
  have he : (m : ℝ) * 4 ^ m * low m = 1 := by
    unfold low
    have hne : (m : ℝ) * 4 ^ m ≠ 0 := (mul_pos hm0 hp).ne'
    rw [← mul_div_assoc, mul_one, div_self hne]
  have hsmall : (m : ℝ) * (4 * low m) ≤ 1 / 2 := by
    have hxmul := mul_le_mul_of_nonneg_left hp8
      (show 0 ≤ (m : ℝ) * low m by positivity)
    nlinarith only [hxmul, he]
  have hA : 1 / 2 ≤ 4 ^ m * scaledA (low m) m := by
    linarith only [ha, hsmall]
  have hB :
      (m : ℝ) * 4 ^ m * scaledB (low m) m ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hb.2
      (show 0 ≤ (m : ℝ) * 4 ^ m by positivity)
    nlinarith only [hmul, he]
  have hAB :
      (m : ℝ) * scaledB (low m) m ≤ 4 * scaledA (low m) m := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hA, hB]
  have hB0 : 0 ≤ scaledB (low m) m := by
    linarith [hb.1]
  have hA0 := scaledA_pos hx hx1 m
  have hd : 0 < scaledA (low m) m + scaledB (low m) m := by
    linarith
  unfold phase
  apply (le_div_iff₀ hd).mpr
  have hfrac :
      scaledB (low m) m ≤
        4 / (m : ℝ) *
          (scaledA (low m) m + scaledB (low m) m) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm0).mpr
    nlinarith only [hAB, hB0]
  rw [sub_mul, one_mul]
  linarith only [hfrac]

theorem high_phase (m : ℕ) (hm : 4 ≤ m) :
    phase (high m) m ≤ 4 / (m : ℝ) := by
  have hpar := parameter_bounds m hm
  have hx := hpar.1.trans_le hpar.2.1
  have hx1 := hpar.2.2
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hp : 0 < (4 : ℝ) ^ m := by positivity
  have ha := (scaledA_bounds hx hx1 m).2
  have hb := (scaledB_bounds hx hx1 (show 0 < m by omega)).1
  have he : (4 : ℝ) ^ m * high m = (m : ℝ) := by
    unfold high
    exact mul_div_cancel₀ _ hp.ne'
  have hA0 := scaledA_pos hx hx1 m
  have hB0 : 0 < scaledB (high m) m := by linarith
  have hd : 0 < scaledA (high m) m + scaledB (high m) m := by
    linarith
  have hab :
      (m : ℝ) * scaledA (high m) m ≤ 4 * scaledB (high m) m := by
    have hmul := mul_le_mul_of_nonneg_left ha hx.le
    have he' := congrArg
      (fun z : ℝ => z * scaledA (high m) m) he
    nlinarith only [hmul, he', hb]
  unfold phase
  apply (div_le_div_iff₀ hd hm0).mpr
  nlinarith only [hab, hA0]

theorem phase_separation (m : ℕ) (hm : 4 ≤ m) :
    1 - 8 / (m : ℝ) ≤ phase (low m) m - phase (high m) m := by
  have hl := low_phase m hm
  have hh := high_phase m hm
  rw [show (8 : ℝ) / (m : ℝ) = 4 / (m : ℝ) + 4 / (m : ℝ)
    by ring]
  linarith

theorem phase_separation_limit :
    Tendsto (fun m : ℕ => phase (low m) m - phase (high m) m)
      atTop (𝓝 1) := by
  have hi :
      Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hl :
      Tendsto (fun m : ℕ => 1 - 8 / (m : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using hu.sub (hi.const_mul 8)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
    exact phase_separation m hm
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with m hm
    change phase (low m) m - phase (high m) m ≤ 1
    have hp := parameter_bounds m hm
    have hlow := phase_bounds hp.1
      (hp.2.1.trans hp.2.2) (show 0 < m by omega)
    have hhigh := phase_bounds (hp.1.trans_le hp.2.1)
      hp.2.2 (show 0 < m by omega)
    linarith only [hlow.2, hhigh.1]

theorem TV_from_event {tv : ℕ → ℝ}
    (hevent : ∀ᶠ m in atTop,
      |phase (low m) m - phase (high m) m| ≤ tv m)
    (hupper : ∀ᶠ m in atTop, tv m ≤ 1) :
    Tendsto tv atTop (𝓝 1) := by
  have hu : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    phase_separation_limit hu
  · filter_upwards [hevent] with m hm
    exact (le_abs_self _).trans hm
  · exact hupper

theorem exponential_parameter_bound (m : ℕ) (hm : 4 ≤ m) :
    |high m - low m| ≤ (m : ℝ) / 4 ^ m := by
  have hp := parameter_bounds m hm
  rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
  change high m - low m ≤ high m
  exact sub_le_self _ hp.1.le

end TV

end IpsgMultigearTv.Core
end
