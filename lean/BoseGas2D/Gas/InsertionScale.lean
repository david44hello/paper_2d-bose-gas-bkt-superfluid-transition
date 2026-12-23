-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionBound

/-!
# Insertion: the choice of the scales

The cutoff ends at the distance `ρ^{-1/4}` and the momenta go up to the order `√u`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

section Cut

variable {L b₀ b : ℝ}

theorem isCut_cut (h₀ : 0 < b₀) (h : b₀ < b) : IsCut L (cut L b₀ b) :=
  ⟨⟨_, cut_lipschitz h₀ h⟩, cut_nonneg h₀ h, cut_le_one h₀ h, cut_period⟩

theorem integral_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫ w in cell L, cut L b₀ b w ≤ Real.pi * b ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (cut_nonneg h₀ h))
    (cut_lipschitz h₀ h).continuous.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_cut_le hL h₀ h)

theorem integral_gradP_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫ w in cell L, gradP (cut L b₀ b) w ≤ 2 * Real.pi / Real.log (b / b₀) := by
  have hl := log_ratio_pos h₀ h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gradP_nonneg _))
    (measurable_gradP _).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_gradP_cut_le hL h₀ h)

end Cut

theorem fieldTrace_zero (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) :
    fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by
  unfold fieldTrace
  congr 1
  funext X
  simp

theorem two_pow_le_exp (N : ℕ) : (2 : ℝ) ^ N ≤ Real.exp N := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ zero_le_two h N
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

/-- The number of momenta. -/
theorem exists_momenta {L u : ℝ} (hL : 0 < L) (hu : 0 < u) (h : 144 ≤ L ^ 2 * u) :
    ∃ M : ℕ, 0 < M ∧ (2 * Real.pi / L) ^ 2 * (2 * (M : ℝ) ^ 2) ≤ u ∧
      L ^ 2 * u ≤ 256 * (2 * (M : ℝ) ^ 2) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  set x := √(L ^ 2 * u / (8 * Real.pi ^ 2)) with hx
  have hx2 : x ^ 2 = L ^ 2 * u / (8 * Real.pi ^ 2) := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : 1 ≤ x := by
    rw [hx, Real.one_le_sqrt, one_le_div (by positivity)]
    linarith
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h3 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx1
  have h3' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h3
  refine ⟨⌊x⌋₊, h3, ?_, ?_⟩
  · have h4 : (⌊x⌋₊ : ℝ) ^ 2 ≤ L ^ 2 * u / (8 * Real.pi ^ 2) := by
      rw [← hx2]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    calc _ ≤ (2 * Real.pi / L) ^ 2 * (2 * (L ^ 2 * u / (8 * Real.pi ^ 2))) := by gcongr
      _ = u := by field_simp; ring
  · have h4 : x ≤ 2 * ⌊x⌋₊ := by linarith
    have h5 : L ^ 2 * u / (8 * Real.pi ^ 2) ≤ (2 * ⌊x⌋₊) ^ 2 := by
      rw [← hx2]; exact pow_le_pow_left₀ hx0 h4 2
    rw [div_le_iff₀ (by positivity)] at h5
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_left hpi2 (sq_nonneg (⌊x⌋₊ : ℝ))
    nlinarith

/-- The bound with the scales inserted. -/
theorem boseTrace_le_of_scales {v : ℝ → ℝ≥0∞} (hv : Measurable v) {R b₀ : ℝ}
    (hR : ∀ r, R < r → v r = 0) (hRb : R ≤ b₀) (hb₀ : 1 < b₀) {ρ ℓ t L : ℝ} (hρ : ρ = Real.exp (-ℓ))
    (hℓ14 : 14 ≤ ℓ) (hℓb : 8 * Real.log b₀ ≤ ℓ) (ht : 0 < t) (htu : Real.log ℓ ≤ t * (ρ / ℓ))
    (hL : 0 < L) (hLu : 144 ≤ L ^ 2 * (ρ / ℓ)) (m n : ℕ)
    (hn : ((n + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2) :
    boseTrace L n (energy v L m) t ≤
      Real.exp (2062 * (t * (ρ / ℓ))) * boseTrace L (n + 1) (energy v L m) t := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hρ0 : 0 < ρ := hρ ▸ Real.exp_pos _
  have hℓ0 : 0 < ℓ := by linarith
  set u := ρ / ℓ with hu
  have hu0 : 0 < u := div_pos hρ0 hℓ0
  have h₀ : 0 < b₀ := by linarith
  have hlog₀ : 0 < Real.log b₀ := Real.log_pos hb₀
  have hnn : (n : ℝ) ≤ 8 * ρ * L ^ 2 := by push_cast at hn; linarith
  -- the outer radius of the cutoff
  set b := Real.exp (ℓ / 4) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hbb : b₀ < b := by
    rw [hb, ← Real.log_lt_iff_lt_exp h₀]
    linarith
  have hρb : ρ * b ^ 2 ≤ 1 / 128 := by
    have h1 : ρ * b ^ 2 = (Real.exp (ℓ / 2))⁻¹ := by
      rw [hρ, hb, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have h2 := two_pow_le_exp 7
    have h3 : Real.exp ((7 : ℕ) : ℝ) ≤ Real.exp (ℓ / 2) := by
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h4 := h2.trans h3
    norm_num at h4
    rw [h1, one_div]
    exact inv_anti₀ (by norm_num) h4
  have hΛ : ℓ / 8 ≤ Real.log (b / b₀) := by
    rw [Real.log_div hb0.ne' h₀.ne', hb, Real.log_exp]
    linarith
  have hΛ0 := log_ratio_pos h₀ hbb
  obtain ⟨M, hM, hκ, hM2⟩ := exists_momenta hL hu0 hLu
  have hα2 : 2 * (n * (Real.pi * b ^ 2)) ≤ L ^ 2 / 2 := by
    calc _ ≤ 2 * (8 * ρ * L ^ 2 * (4 * b ^ 2)) := by gcongr
      _ = 64 * L ^ 2 * (ρ * b ^ 2) := by ring
      _ ≤ 64 * L ^ 2 * (1 / 128) := by gcongr
      _ = _ := by ring
  have hkv : ∀ w, v (torusNorm L w) ≠ 0 → cut L b₀ b w = 1 := fun w hw => by
    refine cut_eq_one h₀ hbb (le_trans ?_ hRb)
    by_contra hlt
    exact hw (hR _ (not_le.1 hlt))
  have key := card_mul_boseTrace_le hL hv m n (isCut_cut h₀ hbb) hkv (integral_cut_le hL h₀ hbb) hα2
    (integral_gradP_cut_le hL h₀ hbb) hM hκ ht
  obtain ⟨hUm', B', hB'⟩ := isBdd_energy hv L m (n + 1)
  have hZ0 : 0 ≤ boseTrace L (n + 1) (energy v L m) t :=
    boseTrace_nonneg L hUm' hB' (Limit.energy_nonneg v L m) ht
  set Z' := boseTrace L (n + 1) (energy v L m) t
  set Z := boseTrace L n (energy v L m) t
  -- the kinetic energy of the hole
  have hη : u + (L ^ 2 / 2)⁻¹ * (2 * (n * (2 * Real.pi / Real.log (b / b₀)))) ≤ 2049 * u := by
    have h1 : 2 * Real.pi / Real.log (b / b₀) ≤ 64 / ℓ := by
      rw [div_le_div_iff₀ hΛ0 hℓ0]
      nlinarith
    have h2 : (L ^ 2 / 2)⁻¹ * (2 * (n * (2 * Real.pi / Real.log (b / b₀)))) ≤
        (L ^ 2 / 2)⁻¹ * (2 * (8 * ρ * L ^ 2 * (64 / ℓ))) := by gcongr
    have h3 : (L ^ 2 / 2)⁻¹ * (2 * (8 * ρ * L ^ 2 * (64 / ℓ))) = 2048 * u := by
      rw [hu]; field_simp; norm_num
    linarith
  have hs0 : 1 ≤ t * u := by
    refine le_trans ?_ htu
    rw [Real.le_log_iff_exp_le hℓ0]
    linarith [Real.exp_one_lt_d9]
  -- the number of momenta against the number of particles
  have hpre : 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ 2 * Real.exp (13 * (t * u)) := by
    have h1 : ℓ ≤ Real.exp (t * u) := by
      rw [← Real.log_le_iff_le_exp hℓ0]; exact htu
    have h2 : (4096 : ℝ) ≤ Real.exp (12 * (t * u)) := by
      have h3 := two_pow_le_exp 12
      have h4 : Real.exp ((12 : ℕ) : ℝ) ≤ Real.exp (12 * (t * u)) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      have h5 := h3.trans h4
      norm_num at h5
      exact h5
    have h5 : 4096 * ℓ ≤ Real.exp (13 * (t * u)) := by
      have h6 : Real.exp (13 * (t * u)) = Real.exp (12 * (t * u)) * Real.exp (t * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h6]
      exact mul_le_mul h2 h1 hℓ0.le (Real.exp_pos _).le
    have h7 : ρ = u * ℓ := by rw [hu]; field_simp
    calc 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * (8 * ρ * L ^ 2) := by gcongr
      _ = 16 * ℓ * (L ^ 2 * u) := by rw [h7]; ring
      _ ≤ 16 * ℓ * (256 * (2 * (M : ℝ) ^ 2)) := by gcongr
      _ = 2 * (M : ℝ) ^ 2 * (4096 * ℓ) := by ring
      _ ≤ _ := by gcongr
  have hM0 : (0 : ℝ) < 2 * (M : ℝ) ^ 2 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hexp : Real.exp (t * (u + (L ^ 2 / 2)⁻¹ * (2 * (n * (2 * Real.pi / Real.log (b / b₀)))))) ≤
      Real.exp (2049 * (t * u)) := by
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hη ht.le).trans (le_of_eq ?_))
    ring
  refine le_of_mul_le_mul_left (key.trans ?_) hM0
  calc _ ≤ 2 * (M : ℝ) ^ 2 * Real.exp (13 * (t * u)) * Real.exp (2049 * (t * u)) * Z' := by gcongr
    _ = 2 * (M : ℝ) ^ 2 * (Real.exp (2062 * (t * u)) * Z') := by
      have h1 : Real.exp (2062 * (t * u)) =
          Real.exp (13 * (t * u)) * Real.exp (2049 * (t * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      ring

end BoseGas2D.Gas.Insertion
