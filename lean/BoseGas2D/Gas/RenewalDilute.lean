-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RenewalLemmas

/-!
# The renewal bound at the dilute scale

Here `T ≤ C₀ ρ`. A crude lower bound `Z n ≥ 8 ^ (-n)` makes the contact probabilities small. The
renewal inequality over the cycle lengths `k ≤ K` then has total weight above one.
-/

@[expose] public section
noncomputable section

open Finset

namespace BoseGas2D.Gas.Renewal

/-- The constant in the bound for the contact probability. -/
def contactConst (c₁ C₁ C0 : ℝ) : ℝ := (2 * Real.log (16 * C₁) + C₁ * (C0 + 1)) / c₁

/-- The constant in the bound for the loss of one inserted cycle, per unit of length. -/
def lossConst (c₁ C₁ C0 : ℝ) : ℝ := 2 * (contactConst c₁ C₁ C0 + C₁)

/-- The numerical relations at the dilute scale: `l = log (1/ρ)`, `x = log l`, `D` is the
denominator in the temperature threshold, `K` the largest inserted cycle, `r` the loss rate. -/
structure DiluteScale (c₁ C₁ C0 l x D r ρ b : ℝ) (K : ℕ) : Prop where
  hc₁ : 0 < c₁
  hC₁ : 1 ≤ C₁
  hC0 : 0 < C0
  hρ : 0 < ρ
  hb : 0 < b
  hl : 0 < l
  hD : 1 < D
  hDx : D ≤ x
  low : 1 ≤ C0 * (ρ * b)
  high : 4 * Real.pi * (ρ * b) ≤ D
  log_period : l / 2 ≤ Real.log (1 + b)
  log_K : Real.log K ≤ x
  rate : lossConst c₁ C₁ C0 * x / l ≤ r
  loss : K * r ≤ 1 / 2
  harmonic : D + 5 / 2 ≤ Real.log (K + 1)

/-- The sample is large and its density is close to `ρ`. -/
structure LargeSample (D ρ b V : ℝ) (K N : ℕ) : Prop where
  one_le : 1 ≤ ρ * V
  K_le : 4 * Real.pi * b * K ≤ V
  density : (N : ℝ) ≤ ρ * (1 + 1 / D) * V

theorem contactConst_pos {c₁ C₁ C0 : ℝ} (hc₁ : 0 < c₁) (hC₁ : 1 ≤ C₁) (hC0 : 0 < C0) :
    0 < contactConst c₁ C₁ C0 := by
  have h1 : 0 < Real.log (16 * C₁) := Real.log_pos (by linarith)
  have h2 : 0 < C₁ * (C0 + 1) := mul_pos (by linarith) (by linarith)
  exact div_pos (by linarith) hc₁

theorem two_le_lossConst {c₁ C₁ C0 : ℝ} (hc₁ : 0 < c₁) (hC₁ : 1 ≤ C₁) (hC0 : 0 < C0) :
    2 ≤ lossConst c₁ C₁ C0 := by
  have := contactConst_pos hc₁ hC₁ hC0
  unfold lossConst
  linarith

section

variable {c₁ C₁ C0 l x D r ρ b V : ℝ} {K N : ℕ} {Z Z0 q t : ℕ → ℝ}

theorem LargeSample.V_pos (S : LargeSample D ρ b V K N) (hρ : 0 < ρ) : 0 < V :=
  pos_of_mul_pos_right (lt_of_lt_of_le one_pos S.one_le) hρ.le

theorem LargeSample.le_two (S : LargeSample D ρ b V K N) (hD : 1 < D) :
    (N : ℝ) ≤ 2 * (ρ * V) := by
  have h1 : 1 / D ≤ 1 := (div_le_one (by linarith)).2 hD.le
  calc (N : ℝ) ≤ ρ * (1 + 1 / D) * V := S.density
    _ = (1 + 1 / D) * (ρ * V) := by ring
    _ ≤ 2 * (ρ * V) := mul_le_mul_of_nonneg_right (by linarith) (by linarith [S.one_le])

theorem DiluteScale.one_le_K (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) : 1 ≤ K := by
  by_contra h
  have h0 : K = 0 := by omega
  have h1 := P.harmonic
  have h2 := P.hD
  rw [h0] at h1
  norm_num at h1
  linarith

theorem DiluteScale.rate_nonneg (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) : 0 ≤ r := by
  have h1 := two_le_lossConst P.hc₁ P.hC₁ P.hC0
  have h2 : 0 < x := by linarith [P.hD, P.hDx]
  exact le_trans (div_nonneg (mul_nonneg (by linarith) h2.le) P.hl.le) P.rate

theorem DiluteScale.loss_le (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) {k : ℕ} (hk : k ≤ K) :
    k * r ≤ 1 / 2 :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) P.rate_nonneg) P.loss

/-- The weight of a free loop in units of the particle number. -/
theorem RenewalData.weight_ge (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (k : ℕ) (hk : 1 ≤ k) :
    N * ((k : ℝ)⁻¹ / (D + 1)) ≤ t k := by
  refine le_trans ?_ (H.weight k hk).1
  have hb := P.hb
  have hD : 0 < D := by linarith [P.hD]
  have hV := S.V_pos P.hρ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hπ := Real.pi_pos
  have h1 : (N : ℝ) * (4 * Real.pi * b) ≤ (D + 1) * V := by
    calc (N : ℝ) * (4 * Real.pi * b) ≤ ρ * (1 + 1 / D) * V * (4 * Real.pi * b) :=
          mul_le_mul_of_nonneg_right S.density (by positivity)
      _ = 4 * Real.pi * (ρ * b) * ((1 + 1 / D) * V) := by ring
      _ ≤ D * ((1 + 1 / D) * V) := mul_le_mul_of_nonneg_right P.high (by positivity)
      _ = _ := by field_simp
  rw [le_div_iff₀ (by positivity)]
  calc (N : ℝ) * ((k : ℝ)⁻¹ / (D + 1)) * (4 * Real.pi * (k * b))
      = (N : ℝ) * (4 * Real.pi * b) / (D + 1) := by field_simp
    _ ≤ V := by
      rw [div_le_iff₀ (by linarith)]
      linarith

/-- The free partition functions at the dilute scale. -/
theorem RenewalData.free_le_exp (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) :
    Z0 n ≤ 2 ^ n * Real.exp (C₁ * (C0 + 1) * (ρ * V)) := by
  have hb := P.hb
  have hV := S.V_pos P.hρ
  have hC₁ : 0 < C₁ := by linarith [P.hC₁]
  have hVb : V / b ≤ C0 * (ρ * V) := by
    rw [div_le_iff₀ hb]
    calc V = 1 * V := (one_mul V).symm
      _ ≤ C0 * (ρ * b) * V := mul_le_mul_of_nonneg_right P.low hV.le
      _ = _ := by ring
  refine free_le_two_pow ?_ H.Z0_zero (H.weight_nonneg hb hV) ?_ H.free n
  · have h1 := S.one_le
    have h2 := P.hC0
    exact mul_nonneg (mul_nonneg hC₁.le (by linarith)) (by linarith)
  · intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : V / (k * b) ≤ V / b :=
      div_le_div_of_nonneg_left hV.le hb (le_mul_of_one_le_left hb.le hk1)
    calc t k ≤ C₁ * (V / (k * b) + 1) := (H.weight k hk).2.1
      _ ≤ C₁ * (C0 * (ρ * V) + ρ * V) :=
          mul_le_mul_of_nonneg_left (by linarith [S.one_le]) hC₁.le
      _ = _ := by ring

/-- The crude lower bound for `Z n` makes the contact probability small. -/
theorem RenewalData.contact_small (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn : n ≤ N)
    (hZ : (1 / 8 : ℝ) ^ n ≤ Z n) : q n ≤ 2 * contactConst c₁ C₁ C0 * x / l := by
  have hb := P.hb
  have hc₁ := P.hc₁
  have hV := S.V_pos P.hρ
  have hC₁ : 0 < C₁ := by linarith [P.hC₁]
  have hC3 := contactConst_pos P.hc₁ P.hC₁ P.hC0
  have hL : 0 < Real.log (16 * C₁) := Real.log_pos (by linarith [P.hC₁])
  have hZpos : 0 < Z n := lt_of_lt_of_le (by positivity) hZ
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h1 : c₁ * V * Real.log (1 + b) / b * q n ≤
      n * Real.log (16 * C₁) + C₁ * (C0 + 1) * (ρ * V) := by
    refine H.contact_le hZpos ?_
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h2 : 1 ≤ 8 ^ n * Z n := by
      calc (1 : ℝ) = 8 ^ n * (1 / 8) ^ n := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
    calc C₁ ^ n * Z0 n ≤ C₁ ^ n * (2 ^ n * Real.exp (C₁ * (C0 + 1) * (ρ * V))) :=
          mul_le_mul_of_nonneg_left (H.free_le_exp P S n) (by positivity)
      _ = C₁ ^ n * (2 ^ n * Real.exp (C₁ * (C0 + 1) * (ρ * V))) * 1 := (mul_one _).symm
      _ ≤ C₁ ^ n * (2 ^ n * Real.exp (C₁ * (C0 + 1) * (ρ * V))) * (8 ^ n * Z n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (16 * C₁) ^ n * Real.exp (C₁ * (C0 + 1) * (ρ * V)) * Z n := by
          have h3 : (16 * C₁) ^ n = 2 ^ n * 8 ^ n * C₁ ^ n := by
            rw [← mul_pow, ← mul_pow]
            norm_num
          rw [h3]
          ring
  have h4 : c₁ * V * Real.log (1 + b) / b * q n ≤ c₁ * contactConst c₁ C₁ C0 * (ρ * V) := by
    refine h1.trans ?_
    have h5 : c₁ * contactConst c₁ C₁ C0 = 2 * Real.log (16 * C₁) + C₁ * (C0 + 1) := by
      unfold contactConst
      field_simp
    rw [h5]
    have h6 : (n : ℝ) * Real.log (16 * C₁) ≤ 2 * (ρ * V) * Real.log (16 * C₁) :=
      mul_le_mul_of_nonneg_right (hnN.trans (S.le_two P.hD)) hL.le
    linarith
  have h7 : Real.log (1 + b) * q n ≤ contactConst c₁ C₁ C0 * (ρ * b) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < c₁ * V / b by positivity)
    calc c₁ * V / b * (Real.log (1 + b) * q n) = c₁ * V * Real.log (1 + b) / b * q n := by ring
      _ ≤ c₁ * contactConst c₁ C₁ C0 * (ρ * V) := h4
      _ = _ := by field_simp
  have h8 : ρ * b ≤ x := by
    have h9 : 0 < ρ * b := mul_pos P.hρ hb
    have h10 := P.high
    have h11 := P.hDx
    have h12 := Real.pi_gt_three
    nlinarith
  have h13 : l / 2 * q n ≤ contactConst c₁ C₁ C0 * x :=
    calc l / 2 * q n ≤ Real.log (1 + b) * q n :=
          mul_le_mul_of_nonneg_right P.log_period (H.q_nonneg n)
      _ ≤ _ := h7
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 hC3.le
  rw [le_div_iff₀ P.hl]
  linarith

/-- The loss of an inserted cycle of length `k`. -/
theorem RenewalData.loss_ge (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn : n ≤ N)
    (hZ : (1 / 8 : ℝ) ^ n ≤ Z n) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ K) :
    1 - k * r ≤ 1 - k * q n - C₁ * k * Real.log k / Real.log (1 + b) := by
  have hl := P.hl
  have hC₁ : 0 < C₁ := by linarith [P.hC₁]
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx : 0 < x := by linarith [P.hD, P.hDx]
  have h1 := H.contact_small P S n hn hZ
  have h2 : Real.log k ≤ x :=
    (Real.log_le_log (by linarith) (by exact_mod_cast hk)).trans P.log_K
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk0
  have h3 : C₁ * k * Real.log k / Real.log (1 + b) ≤ C₁ * k * x / (l / 2) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      P.log_period
  have h4 : (k : ℝ) * q n ≤ k * (2 * contactConst c₁ C₁ C0 * x / l) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : (k : ℝ) * (lossConst c₁ C₁ C0 * x / l) ≤ k * r :=
    mul_le_mul_of_nonneg_left P.rate (by linarith)
  have h6 : (k : ℝ) * (lossConst c₁ C₁ C0 * x / l) =
      k * (2 * contactConst c₁ C₁ C0 * x / l) + C₁ * k * x / (l / 2) := by
    unfold lossConst
    field_simp
  linarith

/-- The renewal inequality with the explicit loss. -/
theorem RenewalData.renewal_rate (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn : n ≤ N)
    (hZ : ∀ i, i < n → (1 / 8 : ℝ) ^ i ≤ Z i) :
    ∑ k ∈ Icc 1 (min n K), t k * Z (n - k) * (1 - k * r) ≤ n * Z n := by
  have hb := P.hb
  have hV := S.V_pos P.hρ
  have hKb : (K : ℝ) * b ≤ V := by
    refine le_trans ?_ S.K_le
    have h1 : 0 ≤ (K : ℝ) * b := by positivity
    have h2 := Real.pi_gt_three
    nlinarith
  refine le_trans (sum_le_sum fun k hk => ?_) (H.renewal n K hKb)
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hkn : k ≤ n := hk2.trans (min_le_left _ _)
  have hkK : k ≤ K := hk2.trans (min_le_right _ _)
  exact mul_le_mul_of_nonneg_left
    (H.loss_ge P S (n - k) (by omega) (hZ _ (by omega)) k hk1 hkK)
    (mul_nonneg (H.weight_nonneg hb hV k hk1) (H.Z_nonneg _))

/-- The one-step inequality at the dilute scale. -/
theorem RenewalData.one_step_rate (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : n ≤ N) (hZ : ∀ i, i < n → (1 / 8 : ℝ) ^ i ≤ Z i) :
    t 1 * Z (n - 1) * (1 / 2) ≤ n * Z n := by
  have hb := P.hb
  have hV := S.V_pos P.hρ
  have hK := P.one_le_K
  refine le_trans ?_ (H.renewal_rate P S n hn hZ)
  have h1 : t 1 * Z (n - 1) * (1 - (1 : ℕ) * r) ≤
      ∑ k ∈ Icc 1 (min n K), t k * Z (n - k) * (1 - k * r) := by
    refine single_le_sum (f := fun k : ℕ => t k * Z (n - k) * (1 - k * r)) ?_
      (mem_Icc.2 ⟨le_rfl, le_min hn1 hK⟩)
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have h2 := P.loss_le (hk2.trans (min_le_right _ _))
    exact mul_nonneg (mul_nonneg (H.weight_nonneg hb hV k hk1) (H.Z_nonneg _)) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (H.weight_nonneg hb hV 1 le_rfl) (H.Z_nonneg _))) h1
  have h3 := P.loss_le hK
  linarith

/-- **First step.** The crude lower bound. -/
theorem RenewalData.crude (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn : n ≤ N) :
    (1 / 8 : ℝ) ^ n ≤ Z n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [H.Z_zero]
    have hb := P.hb
    have hD := P.hD
    have hV := S.V_pos P.hρ
    have hπ := Real.pi_pos
    have hZ : ∀ i, i < n → (1 / 8 : ℝ) ^ i ≤ Z i := fun i hi => ih i hi (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    have hpow : (1 / 8 : ℝ) ^ n = (1 / 8) ^ (n - 1) * (1 / 8) := by
      rw [← pow_succ]
      congr 1
      omega
    have hp0 : (0 : ℝ) < (1 / 8) ^ (n - 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hn0
    rcases lt_or_ge n K with hnK | hnK
    · -- one step is enough
      refine le_trans ?_ (H.one_step_rate P S n hn1 hn hZ)
      have h1 : (K : ℝ) ≤ t 1 := by
        refine le_trans ?_ (H.weight 1 le_rfl).1
        rw [le_div_iff₀ (by positivity)]
        push_cast
        have := S.K_le
        linarith
      have h2 : (n : ℝ) ≤ K := by exact_mod_cast hnK.le
      have h3 := hZ (n - 1) (by omega)
      calc (n : ℝ) * (1 / 8) ^ n = n * (1 / 8) ^ (n - 1) * (1 / 8) := by rw [hpow]; ring
        _ ≤ t 1 * Z (n - 1) * (1 / 8) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul (h2.trans h1) h3 hp0.le (by linarith)
        _ ≤ t 1 * Z (n - 1) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (by norm_num)
            (mul_nonneg (by linarith) (H.Z_nonneg _))
    · -- all cycles up to length `K`
      have h0 := H.renewal_rate P S n hn hZ
      rw [min_eq_right hnK] at h0
      refine le_trans ?_ h0
      have h1 : ∀ k ∈ Icc 1 K, (N : ℝ) * (1 / 8) ^ (n - 1) / (2 * (D + 1)) * (k : ℝ)⁻¹ ≤
          t k * Z (n - k) * (1 - k * r) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        have h2 := H.weight_ge P S k hk1
        have h3 : (1 / 8 : ℝ) ^ (n - 1) ≤ Z (n - k) :=
          le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (hZ (n - k) (by omega))
        have h4 := P.loss_le hk2
        have h5 : 0 ≤ (N : ℝ) * ((k : ℝ)⁻¹ / (D + 1)) := by positivity
        calc (N : ℝ) * (1 / 8) ^ (n - 1) / (2 * (D + 1)) * (k : ℝ)⁻¹
            = N * ((k : ℝ)⁻¹ / (D + 1)) * (1 / 8) ^ (n - 1) * (1 / 2) := by
              field_simp
          _ ≤ t k * Z (n - k) * (1 / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 hp0.le (h5.trans h2)) (by norm_num)
          _ ≤ t k * Z (n - k) * (1 - k * r) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (h5.trans h2) (H.Z_nonneg _))
      refine le_trans ?_ (sum_le_sum h1)
      rw [← mul_sum]
      have h6 : D + 1 ≤ ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ := by
        have := P.harmonic
        have := log_le_sum_inv K
        linarith
      calc (n : ℝ) * (1 / 8) ^ n = n * ((1 / 8) ^ (n - 1) * (1 / 8)) := by rw [hpow]
        _ ≤ N * ((1 / 8) ^ (n - 1) * (1 / 2)) :=
            mul_le_mul hnN (mul_le_mul_of_nonneg_left (by norm_num) hp0.le) (by positivity)
              (by linarith)
        _ = N * (1 / 8) ^ (n - 1) / (2 * (D + 1)) * (D + 1) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- The lower bound for the weights in the renewal inequality. -/
def renewalWeight (D r : ℝ) (k : ℕ) : ℝ := ((k : ℝ)⁻¹ - r) / (D + 1)

theorem renewalWeight_nonneg (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (k : ℕ)
    (hk : k ∈ Icc 1 K) : 0 ≤ renewalWeight D r k := by
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1 := P.loss_le hk2
  have hD := P.hD
  refine div_nonneg (sub_nonneg.2 ?_) (by linarith)
  rw [← one_div, le_div_iff₀ hk0]
  linarith

/-- **Second step.** The renewal inequality with weights that do not depend on the sample. -/
theorem RenewalData.sharp (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn1 : 1 ≤ n)
    (hnK : K ≤ n) (hn : n ≤ N) : ∑ k ∈ Icc 1 K, renewalWeight D r k * Z (n - k) ≤ Z n := by
  have hD := P.hD
  have h0 := H.renewal_rate P S n hn fun i hi => H.crude P S i (by omega)
  rw [min_eq_right hnK] at h0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hsum : 0 ≤ ∑ k ∈ Icc 1 K, renewalWeight D r k * Z (n - k) :=
    sum_nonneg fun k hk => mul_nonneg (renewalWeight_nonneg P k hk) (H.Z_nonneg _)
  refine le_of_mul_le_mul_left ?_ hn0
  refine le_trans (mul_le_mul_of_nonneg_right hnN hsum) (le_trans ?_ h0)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1 := P.loss_le hk2
  have h2 := H.weight_ge P S k hk1
  calc (N : ℝ) * (renewalWeight D r k * Z (n - k))
      = N * ((k : ℝ)⁻¹ / (D + 1)) * (Z (n - k) * (1 - k * r)) := by
        unfold renewalWeight
        field_simp
    _ ≤ t k * (Z (n - k) * (1 - k * r)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (H.Z_nonneg _) (by linarith))
    _ = _ := by ring

/-- The one-step inequality with a factor that does not depend on the sample. -/
theorem RenewalData.sharp_step (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : n ≤ N) : 1 / (2 * (D + 1)) * Z (n - 1) ≤ Z n := by
  have hD := P.hD
  have h0 := H.one_step_rate P S n hn1 hn fun i hi => H.crude P S i (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h2 := H.weight_ge P S 1 le_rfl
  have hZ := H.Z_nonneg (n - 1)
  have hf : 0 ≤ 1 / (2 * (D + 1)) * Z (n - 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hn0
  refine le_trans (mul_le_mul_of_nonneg_right hnN hf) (le_trans ?_ h0)
  calc (N : ℝ) * (1 / (2 * (D + 1)) * Z (n - 1))
      = N * (((1 : ℕ) : ℝ)⁻¹ / (D + 1)) * (Z (n - 1) * (1 / 2)) := by
        push_cast
        field_simp
    _ ≤ t 1 * (Z (n - 1) * (1 / 2)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- The rate of the exponential decay. -/
def decayRate (D : ℝ) (K : ℕ) : ℝ := Real.log ((D + 2) / (D + 1)) / K

theorem decayRate_pos (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) : 0 < decayRate D K := by
  have hD := P.hD
  have hK : (0 : ℝ) < K := by exact_mod_cast P.one_le_K
  refine div_pos (Real.log_pos ?_) hK
  rw [one_lt_div (by linarith)]
  linarith

/-- The total weight with the exponential factor is at least one. -/
theorem one_le_sum_renewalWeight (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) :
    1 ≤ ∑ k ∈ Icc 1 K, renewalWeight D r k * Real.exp (-decayRate D K * k) := by
  have hD := P.hD
  have hK : (0 : ℝ) < K := by exact_mod_cast P.one_le_K
  have hc := decayRate_pos P
  have hD1 : 0 < D + 1 := by linarith
  have hD2 : 0 < D + 2 := by linarith
  have hexp : Real.exp (-decayRate D K * K) = (D + 1) / (D + 2) := by
    have h1 : -decayRate D K * K = Real.log ((D + 1) / (D + 2)) := by
      unfold decayRate
      rw [← inv_div (D + 2) (D + 1), Real.log_inv]
      field_simp
    rw [h1, Real.exp_log (by positivity)]
  have hsum : (D + 2) / (D + 1) ≤ ∑ k ∈ Icc 1 K, renewalWeight D r k := by
    unfold renewalWeight
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ hD1.le
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    have h1 := P.harmonic
    have h2 := log_le_sum_inv K
    have h3 := P.loss
    have h4 : K + 1 - 1 = K := by omega
    rw [h4]
    linarith
  calc (1 : ℝ) = (D + 2) / (D + 1) * ((D + 1) / (D + 2)) := by field_simp
    _ ≤ (∑ k ∈ Icc 1 K, renewalWeight D r k) * ((D + 1) / (D + 2)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = ∑ k ∈ Icc 1 K, renewalWeight D r k * Real.exp (-decayRate D K * K) := by
        rw [sum_mul, hexp]
    _ ≤ _ := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (renewalWeight_nonneg P k hk)
        have h5 : (k : ℝ) ≤ K := by exact_mod_cast (mem_Icc.1 hk).2
        nlinarith

/-- The constant in front of the exponential. -/
def ratioConst (D : ℝ) (K : ℕ) : ℝ :=
  (Real.exp (-decayRate D K * K) * (1 / (2 * (D + 1))) ^ K)⁻¹

theorem ratioConst_pos {D : ℝ} (hD : 1 < D) (K : ℕ) : 0 < ratioConst D K := by
  have : 0 < 1 / (2 * (D + 1)) := by
    have : 0 < D + 1 := by linarith
    positivity
  unfold ratioConst
  positivity

/-- The ratio bound at the dilute scale. -/
theorem RenewalData.ratio_dilute (H : RenewalData c₁ C₁ b V Z Z0 q t)
    (P : DiluteScale c₁ C₁ C0 l x D r ρ b K) (S : LargeSample D ρ b V K N) (k : ℕ) (hk : k ≤ N) :
    Z (N - k) ≤ ratioConst D K * Real.exp (-decayRate D K * k) * Z N := by
  have hD := P.hD
  have hD1 : 0 < D + 1 := by linarith
  refine renewal_ratio (w := renewalWeight D r) (by positivity) ?_ (decayRate_pos P).le H.Z_nonneg
    (renewalWeight_nonneg P) (H.sharp_step P S) (H.sharp P S) (one_le_sum_renewalWeight P) k hk
  rw [div_le_one (by positivity)]
  linarith

end

end BoseGas2D.Gas.Renewal
