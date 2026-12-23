-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsPotential
public import BoseGas2D.Gas.RareArmsStates
public import BoseGas2D.Gas.Slab

/-!
# Rare arms for given scales

All pieces are put together, for given bounds of the partition functions with fields.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

variable {D k M : ℕ} {Ω : Fin D → Finset (Fin 2 → ZMod k)} {L h τ C : ℝ} {b : Fin D → ℝ}

/-- The states have a small weight after the whole period `J h`. -/
theorem state_weight_le (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) {J : ℕ} {R z : ℝ} (hJ : J * h = R * τ)
    (hR : 80 ≤ R) (hz : ∀ d, z ≤ R * b d / 80) (s : WaitState D (k * M)) (hs : Admitted Ω s) :
    ENNReal.ofReal (Real.exp z) * (stateC Ω h τ b (1 / 2) s ^ 2) ^ J ≤
      ENNReal.ofReal (Real.exp (-b s.1) * (boxDist s.2.1 s.2.2 ^ 2)⁻¹) := by
  have hρ := boxDist_pos s.2.1 s.2.2
  have hl := Real.log_nonneg (one_le_boxDist s.2.1 s.2.2)
  rw [← pow_mul, stateC_pow _ s hs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (boxDist s.2.1 s.2.2 ^ 2)⁻¹ = Real.exp (-(2 * Real.log (boxDist s.2.1 s.2.2))) := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log (boxDist s.2.1 s.2.2) =
      ((2 : ℕ) : ℝ) * Real.log (boxDist s.2.1 s.2.2) by norm_num, Real.exp_nat_mul, Real.exp_log hρ]
  rw [h1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : ((2 * J : ℕ) : ℝ) * (h * rate τ b s * (1 / 2) / 2) =
      R * (b s.1 / 20 + Real.log (boxDist s.2.1 s.2.2)) / 2 := by
    calc ((2 * J : ℕ) : ℝ) * (h * rate τ b s * (1 / 2) / 2) = (J * h) * rate τ b s / 2 := by
          push_cast; ring
      _ = _ := by rw [hJ, rate]; field_simp
  rw [h2]
  have h3 := hz s.1
  have h4 := hb s.1
  nlinarith [mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ b s.1),
    mul_le_mul_of_nonneg_right hR hl]

theorem sum_state_weights_le [NeZero (k * M)] (hM : 0 < M) (hτ : 0 < τ)
    (hb : ∀ d, 1 ≤ b d) {J : ℕ} (hJ0 : J ≠ 0) {R z : ℝ} (hJ : J * h = R * τ) (hR : 80 ≤ R)
    (hz : ∀ d, z ≤ R * b d / 80) :
    ∑ s : WaitState D (k * M), 2 * (ENNReal.ofReal (Real.exp z) *
      (stateC Ω h τ b (1 / 2) s ^ 2) ^ J) ≤
        ENNReal.ofReal (2 * (lineSum ^ 2 * M ^ 2 * ∑ d, Real.exp (-b d) * (Ω d).card)) := by
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (sum_admitted_le hM (fun d => (Real.exp_pos _).le) (fun s hs => ?_)
    fun s hs => state_weight_le hτ hb hJ hR hz s hs) _
  simp [stateC, hs, hJ0]

theorem state_weight_le_half (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) {J : ℕ} (hJ0 : J ≠ 0) {R z : ℝ}
    (hJ : J * h = R * τ) (hR : 80 ≤ R) (hz : ∀ d, z ≤ R * b d / 80) (s : WaitState D (k * M)) :
    2 * (ENNReal.ofReal (Real.exp z) * (stateC Ω h τ b (1 / 2) s ^ 2) ^ J) ≤ 1 := by
  by_cases hs : Admitted Ω s
  · refine (mul_le_mul_right (state_weight_le hτ hb hJ hR hz s hs) _).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_one.2 ?_
    have h1 := one_le_boxDist s.2.1 s.2.2
    have h2 : (boxDist s.2.1 s.2.2 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    have h3 : Real.exp (-b s.1) ≤ 1 / 2 := by
      have h4 : 2 ≤ Real.exp (b s.1) := by
        have := Real.add_one_le_exp (b s.1); have := hb s.1; linarith
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    have h5 : Real.exp (-b s.1) * (boxDist s.2.1 s.2.2 ^ 2)⁻¹ ≤ 1 / 2 * 1 :=
      mul_le_mul h3 h2 (by positivity) (by norm_num)
    linarith
  · simp [stateC, hs, hJ0]

/-- The grids that are fine enough. -/
theorem exists_fine_grid [NeZero (k * M)] {v : ℝ → ℝ≥0∞} (hv : Measurable v) {T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) (m n : ℕ) {W : Plane → ℝ} (hW : IsField L W) :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ p ≥ p₀,
      (∀ s : WaitState D (k * M), 1 / T / 2 ^ p * rate τ b s ≤ 1 / 2) ∧
      (∀ s : WaitState D (k * M), 1 / T / 2 ^ p *
        (64 * Fintype.card (WaitState D (k * M)) * ampl τ C b s ^ 2 * τ) ≤ rate τ b s) ∧
      (∀ i ≤ n, fieldGrid L (1 / T) (fieldEnergy v L m W : (Fin i → Plane) → ℝ) (2 ^ p - 1) ≤
        ENNReal.ofReal (5 / 4 * boseTrace L i (fieldEnergy v L m W) (1 / T))) ∧
      ENNReal.ofReal (5 / 8 * fieldTrace v L T m n 0) ≤ gridPart v L T m (2 ^ p - 1) n ∧
      gridPart v L T m (2 ^ p - 1) n ≠ ∞ := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hh : Tendsto (fun p : ℕ => 1 / T / (2 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hsmall : ∀ a c : ℝ, 0 < c → ∀ᶠ p : ℕ in atTop, 1 / T / (2 : ℝ) ^ p * a ≤ c := by
    intro a c hc
    have h1 : Tendsto (fun p : ℕ => 1 / T / (2 : ℝ) ^ p * a) atTop (𝓝 0) := by
      simpa using hh.mul_const a
    exact (h1.eventually (Iio_mem_nhds hc)).mono fun p hp => le_of_lt hp
  have hj : Tendsto (fun p : ℕ => 2 ^ p - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun p => ?_) tendsto_id
    have := Nat.lt_two_pow_self (n := p)
    simp only [id]
    omega
  have h1 : ∀ᶠ p : ℕ in atTop, ∀ s : WaitState D (k * M), 1 / T / 2 ^ p * rate τ b s ≤ 1 / 2 :=
    eventually_all.2 fun s => hsmall _ _ (by norm_num)
  have h2 : ∀ᶠ p : ℕ in atTop, ∀ s : WaitState D (k * M), 1 / T / 2 ^ p *
      (64 * Fintype.card (WaitState D (k * M)) * ampl τ C b s ^ 2 * τ) ≤ rate τ b s :=
    eventually_all.2 fun s => hsmall _ _ (rate_pos hτ hb s)
  have h3 : ∀ᶠ p : ℕ in atTop, ∀ i ≤ n,
      fieldGrid L (1 / T) (fieldEnergy v L m W : (Fin i → Plane) → ℝ) (2 ^ p - 1) ≤
        ENNReal.ofReal (5 / 4 * boseTrace L i (fieldEnergy v L m W) (1 / T)) := by
    refine (Set.finite_Iic n).eventually_all.2 fun i _ => ?_
    have hU := isPotential_fieldEnergy hv m i hW
    have hpos := boseTrace_pos hL hU ht
    have h4 := (tendsto_fieldGrid hL hU ht).comp hj
    refine (h4.eventually (Iio_mem_nhds ?_)).mono fun p hp => le_of_lt hp
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hZ : 0 < fieldTrace v L T m n 0 := by
    rw [← boseTrace_zero_field]
    exact boseTrace_pos hL (isPotential_fieldEnergy hv m n (isField_zero L)) ht
  have h5 := (tendsto_gridPart hv hL hT m n).comp hj
  have h6 : ∀ᶠ p : ℕ in atTop,
      ENNReal.ofReal (5 / 8 * fieldTrace v L T m n 0) ≤ gridPart v L T m (2 ^ p - 1) n := by
    refine (h5.eventually (Ioi_mem_nhds ?_)).mono fun p hp => le_of_lt hp
    exact (ENNReal.ofReal_lt_ofReal_iff hZ).2 (by linarith)
  have h7 : ∀ᶠ p : ℕ in atTop, gridPart v L T m (2 ^ p - 1) n ≠ ∞ :=
    (h5.eventually (Iio_mem_nhds ENNReal.ofReal_lt_top)).mono fun p hp => ne_of_lt hp
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h6.and h7))))
  exact ⟨max p₀ 2, le_max_right _ _, fun p hp => hp₀ p ((le_max_left _ _).trans hp)⟩

/-- Rotation of the time, and the test as a product over the particles. -/
theorem gridMean_test_eq {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {j a r₀ : ℕ} (har : a + r₀ ≤ j) {y : (Fin (r₀ + 1) → Plane) → ℝ} (hy : Measurable y)
    (hy0 : ∀ w, 0 ≤ y w) (hyp : ∀ w (u : Fin 2 → ℤ), y (fun i => w i + period L u) = y w) :
    gridMean v L T m (fun w : Legs n j => ENNReal.ofReal (Real.exp
      (∑ i, y fun k => w i ⟨min k j, by omega⟩))) =
      gridMean v L T m (fun w : Legs n j => ∏ i, (1 + ENNReal.ofReal (Real.exp
        (y fun k => w i ⟨a + k, by omega⟩) - 1))) := by
  let F : (Fin n → Fin (r₀ + 1) → Plane) → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (∑ i, y (w i)))
  have hFm : Measurable F := (Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ =>
    hy.comp (measurable_pi_apply i))).ennreal_ofReal
  have hFprod : ∀ w, F w = ∏ i, (1 + ENNReal.ofReal (Real.exp (y (w i)) - 1)) := by
    intro w
    simp only [F]
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h6 : 0 ≤ Real.exp (y (w i)) - 1 := sub_nonneg.2 (Real.one_le_exp (hy0 _))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h6]
    congr 1
    ring
  have hrot := gridMean_rotate hv hL hT m n (j := j) (r := r₀) a har F hFm
    (fun w u => by simp only [F]; simp_rw [hyp])
    (fun w π => by simp only [F]; rw [Equiv.sum_comp π fun i => y (w i)])
  have h1 : (fun w : Legs n j => ENNReal.ofReal (Real.exp
      (∑ i, y fun k => w i ⟨min k j, by omega⟩))) =
      fun w : Legs n j => F fun i k => w i ⟨k, by omega⟩ := by
    funext w
    simp only [F]
    refine congrArg (fun x => ENNReal.ofReal (Real.exp x)) (Finset.sum_congr rfl fun i _ => ?_)
    refine congrArg y (funext fun l => congrArg (w i) (Fin.ext (min_eq_left ?_)))
    omega
  rw [h1, ← hrot]
  congr 1
  funext w
  exact hFprod _

/-- The gas without mixing, compared with the gas without field. -/
theorem part_states_le [NeZero (k * M)] (hM : 0 < M) {v : ℝ → ℝ≥0∞}
    (hv : Measurable v) {T : ℝ} (hL : 0 < L) (hT : 0 < T) (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) {m n j : ℕ}
    (hh : h = 1 / T / ((j : ℝ) + 1)) {R : ℝ} (hJh : ((j + 1 : ℕ) : ℝ) * h = R * τ) (hR : 80 ≤ R)
    {W : Plane → ℝ} {z E : ℝ} (hz : ∀ d, z ≤ R * b d / 80)
    (hins : ∀ i < n, fieldTrace v L T m i 0 ≤ Real.exp z * fieldTrace v L T m (i + 1) 0)
    (hfield : ∀ i ≤ n, boseTrace L i (fieldEnergy v L m W) (1 / T) ≤
      Real.exp E * fieldTrace v L T m i 0)
    (h3 : ∀ i ≤ n, fieldGrid L (1 / T) (fieldEnergy v L m W : (Fin i → Plane) → ℝ) j ≤
      ENNReal.ofReal (5 / 4 * boseTrace L i (fieldEnergy v L m W) (1 / T)))
    (h4 : ENNReal.ofReal (5 / 8 * fieldTrace v L T m n 0) ≤ gridPart v L T m j n)
    {ω : Plane → ℝ≥0∞} (hωm : Measurable ω) (hωsq : ∀ x, ω x ^ 2 = ENNReal.ofReal (1 + h * W x)) :
    part (siteLegs L (WaitState D (k * M)) j) (legProd fun _ =>
      fieldStep L h ω (stateC Ω h τ b (1 / 2))) (sitePair v L h m) n ≤
        ENNReal.ofReal (2 * Real.exp (E + 2 * (lineSum ^ 2 * M ^ 2 *
          ∑ d, Real.exp (-b d) * (Ω d).card))) * gridPart v L T m j n := by
  set S := 2 * (lineSum ^ 2 * M ^ 2 * ∑ d, Real.exp (-b d) * (Ω d).card) with hS
  have hS0 : 0 ≤ S := mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun d _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)))
  let Dn : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (5 / 4 * (Real.exp E * fieldTrace v L T m i 0))
  have h6 := part_field_le (σ := WaitState D (k * M)) hv L h m j hωm
    (b := stateC Ω h τ b (1 / 2)) (D := Dn) (ζ := ENNReal.ofReal (Real.exp z)) (N := n)
    (fun i hi => ?_) (fun i hi => ?_) (fun s => ?_) n le_rfl
  · refine h6.trans ?_
    have h7 := prod_one_add_le Finset.univ hS0 (sum_state_weights_le (Ω := Ω) (h := h) (b := b) hM
      hτ hb (Nat.succ_ne_zero j) hJh hR hz)
    refine (mul_le_mul_left h7 _).trans ?_
    have h8 : Dn n = ENNReal.ofReal (2 * Real.exp E) *
        ENNReal.ofReal (5 / 8 * fieldTrace v L T m n 0) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.exp_pos _).le)]
      refine congrArg ENNReal.ofReal ?_
      ring
    rw [h8, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' (le_of_eq ?_) h4
    congr 1
    rw [Real.exp_add]
    ring
  · subst hh
    refine (part_field_torus_le (σ := WaitState D (k * M)) hL (one_div_pos.2 hT) m j i
      (stateC Ω _ τ b (1 / 2)) (W := W) fun x => ?_).trans ((h3 i hi).trans ?_)
    · rw [hωsq]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (1 / T / ((j : ℝ) + 1) * W x)
      linarith
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hfield i hi) (by norm_num))
  · simp only [Dn]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 5 / 4 * (Real.exp E * fieldTrace v L T m i 0)
        ≤ 5 / 4 * (Real.exp E * (Real.exp z * fieldTrace v L T m (i + 1) 0)) := by
          gcongr; exact hins i hi
      _ = _ := by ring
  · exact state_weight_le_half hτ hb (Nat.succ_ne_zero j) hJh hR hz s

/-- **Rare arms for given scales**, with the numbers of steps as parameters. -/
theorem gridMean_le_of_steps [NeZero (k * M)] (hk : 0 < k) (hM : 0 < M) {v : ℝ → ℝ≥0∞}
    (hv : IsRepulsive v) {T c₁ : ℝ} (hc₁ : 1 ≤ c₁) (hC : 0 < C)
    (hheat : ∀ (L τ t : ℝ) (k : ℕ) (x x' : Plane), 0 < L → 0 < k → 0 < τ →
      τ / 4 ≤ (L / k) ^ 2 → τ ≤ t → t ≤ 5 * c₁ * τ → pheat L t (x' - x) ≤
        ENNReal.ofReal (C / τ * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹))
    (hL : 0 < L) (hT : 0 < T) (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) (hl : (L / (k * M : ℕ)) ^ 2 ≤ τ)
    (hl' : τ / 4 ≤ (L / (k * M : ℕ)) ^ 2) {m n p j r r₀ : ℕ} (hj : j + 1 = 2 ^ (p + 2)) (hr1 : 0 < r)
    (hrr : r₀ ≤ r) (h8r : 8 * r ≤ j + 1) (hh : h = 1 / T / ((j : ℝ) + 1)) (hrh : r * h = τ)
    {R τ₀ : ℝ} (hJh : ((j + 1 : ℕ) : ℝ) * h = R * τ) (hR : 80 ≤ R) (hτ₀0 : 0 ≤ τ₀) (hτ₀ : τ₀ ≤ τ)
    {W : Plane → ℝ} (hW : ∀ x, stateW M Ω L τ C b x ≤ ENNReal.ofReal (W x))
    (hW0 : ∀ x, 0 ≤ W x) (hWf : IsField L W) {z E : ℝ} (hz : ∀ d, z ≤ R * b d / 80)
    (hins : ∀ i < n, fieldTrace v L T m i 0 ≤ Real.exp z * fieldTrace v L T m (i + 1) 0)
    (hfield : ∀ i ≤ n, boseTrace L i (fieldEnergy v L m W) (1 / T) ≤
      Real.exp E * fieldTrace v L T m i 0)
    (h1 : ∀ s : WaitState D (k * M), h * rate τ b s ≤ 1 / 2)
    (h2 : ∀ s : WaitState D (k * M),
      h * (64 * Fintype.card (WaitState D (k * M)) * ampl τ C b s ^ 2 * τ) ≤ rate τ b s)
    (h3 : ∀ i ≤ n, fieldGrid L (1 / T) (fieldEnergy v L m W : (Fin i → Plane) → ℝ) j ≤
      ENNReal.ofReal (5 / 4 * boseTrace L i (fieldEnergy v L m W) (1 / T)))
    (h4 : ENNReal.ofReal (5 / 8 * fieldTrace v L T m n 0) ≤ gridPart v L T m j n)
    (h5 : gridPart v L T m j n ≠ ∞)
    {f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hfb : ∀ σ₁ σ₂ x x', τ ≤ σ₁ → σ₁ ≤ 2 * τ → τ ≤ σ₂ → σ₂ ≤ 2 * τ →
      bridgeIntegral h σ₁ σ₂ r₀ f x x' ≤ ENNReal.ofReal (∑ d, Real.exp (-2 * b d) *
        {x | boxOf L k x ∈ Ω d}.indicator 1 x * {x | boxOf L k x ∈ Ω d}.indicator 1 x' *
          heat (c₁ * (σ₁ + τ₀ + σ₂)) (x' - x))) :
    gridMean v L T m (fun w : Legs n j => ∏ i, (1 + f fun k => w i ⟨2 * r + k, by omega⟩)) ^ (j + 1) ≤
      ENNReal.ofReal (2 * Real.exp (E + 2 * (lineSum ^ 2 * M ^ 2 *
        ∑ d, Real.exp (-b d) * (Ω d).card))) ^ (5 * r) := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hZ0 : gridPart v L T m j n ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ h4)
    have h6 : 0 < fieldTrace v L T m n 0 := by
      rw [← boseTrace_zero_field]
      exact boseTrace_pos hL (isPotential_fieldEnergy hv.measurable m n (isField_zero L))
        (one_div_pos.2 hT)
    exact ENNReal.ofReal_pos.2 (by linarith)
  let ω : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal √(1 + h * W x)
  have hωm : Measurable ω := ((hWf.measurable.const_mul h).const_add 1).sqrt.ennreal_ofReal
  have hωsq : ∀ x, ω x ^ 2 = ENNReal.ofReal (1 + h * W x) := fun x => by
    have := hW0 x
    simp only [ω]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hX := part_states_le (Ω := Ω) hM hv.measurable hL hT hτ hb hh hJh hR hz hins hfield
    h3 h4 hωm hωsq
  let g : ℝ≥0∞ := ∑ s : WaitState D (k * M), ENNReal.ofReal (h * ampl τ C b s) * 2
  have hg : g ≠ ∞ := ENNReal.sum_ne_top.2 fun s _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hGg : ∀ (s : WaitState D (k * M)) x, stateG Ω L h τ C b s x ≤ g := by
    intro s x
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s))
    unfold stateG
    split_ifs
    · exact mul_le_mul_right (boxInd_le s x) _
    · exact zero_le
  have hB : ∀ i i' : ℕ, r ≤ i → i ≤ 2 * r → r ≤ i' → i' ≤ 2 * r → ∀ F : Plane → ℝ≥0∞, Measurable F →
      Periodic L F → ∀ q, ∫⁻ x', bridgeIntegral h (i * h) (i' * h) r₀ f q x' * F x' ≤
        (r : ℝ≥0∞) ^ 2 * ∑ s : WaitState D (k * M), stateG Ω L h τ C b s q *
          (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * ∫⁻ x' in cell L, stateG Ω L h τ C b s x' * F x') := by
    intro i i' hi1 hi2 hi3 hi4 F hF hFp q
    have hlo : ∀ l : ℕ, r ≤ l → τ ≤ l * h := fun l hl => by
      rw [← hrh]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hh0.le
    have hup : ∀ l : ℕ, l ≤ 2 * r → l * h ≤ 2 * τ := fun l hl => by
      rw [← hrh, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hh0.le
    exact bridge_le_states hk hM hc₁ hC hheat hL hh0 hτ hl' hrh (hlo i hi1) (hup i hi2) (hlo i' hi3)
      (hup i' hi4) hτ₀0 hτ₀ (fun x x' => hfb _ _ x x' (hlo i hi1) (hup i hi2) (hlo i' hi3)
        (hup i' hi4)) hF hFp q
  have hω2 : ∀ x, 1 + ∑ s : WaitState D (k * M), stateR Ω τ C b s ^ 2 * stateG Ω L h τ C b s x ≤
      ω x ^ 2 := by
    intro x
    rw [sum_stateR hh0.le hτ hC hb, hωsq, ENNReal.ofReal_add zero_le_one
      (mul_nonneg hh0.le (hW0 x)), ENNReal.ofReal_one, ENNReal.ofReal_mul hh0.le]
    exact add_le_add_right (mul_le_mul_right (hW x) _) _
  have hcond := state_condition (Ω := Ω) hL hh0 hτ hC hb hl h1 h2
  subst hh
  exact gridMean_tested_pow_le hv.measurable hL hT m n p hj (G := stateG Ω L _ τ C b)
    measurable_stateG (periodic_stateG hL) hg hGg (c := stateC Ω _ τ b 1)
    (stateC_le_one hh0.le hτ hb zero_le_one) (K := 5 * r) (r := r) (r₀ := r₀) hr1 (by omega) (by omega)
    hf hB hωm (stateR_mul_inv hτ hC hb) hω2 hcond hX hZ0 h5

/-- **Rare arms for given scales.** -/
theorem gridMean_le_of_scales [NeZero (k * M)] (hk : 0 < k) (hM : 0 < M) {v : ℝ → ℝ≥0∞}
    (hv : IsRepulsive v) {T c₁ : ℝ} (hc₁ : 1 ≤ c₁) (hC : 0 < C)
    (hheat : ∀ (L τ t : ℝ) (k : ℕ) (x x' : Plane), 0 < L → 0 < k → 0 < τ →
      τ / 4 ≤ (L / k) ^ 2 → τ ≤ t → t ≤ 5 * c₁ * τ → pheat L t (x' - x) ≤
        ENNReal.ofReal (C / τ * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹))
    (hL : 0 < L) (hT : 0 < T) (hb : ∀ d, 1 ≤ b d) (hl : (L / (k * M : ℕ)) ^ 2 ≤ τ)
    (hl' : τ / 4 ≤ (L / (k * M : ℕ)) ^ 2) {m n p q q' : ℕ} (hq' : 3 ≤ q') (hqq : q' ≤ q)
    (hqp : q ≤ p) (hp : 2 ≤ p) (hτq : τ = 1 / T / 2 ^ q') (hR : (80 : ℝ) ≤ 2 ^ q')
    {W : Plane → ℝ} (hW : ∀ x, stateW M Ω L τ C b x ≤ ENNReal.ofReal (W x))
    (hW0 : ∀ x, 0 ≤ W x) (hWf : IsField L W) {z E : ℝ} (hz : ∀ d, z ≤ 2 ^ q' * b d / 80)
    (hins : ∀ i < n, fieldTrace v L T m i 0 ≤ Real.exp z * fieldTrace v L T m (i + 1) 0)
    (hfield : ∀ i ≤ n, boseTrace L i (fieldEnergy v L m W) (1 / T) ≤
      Real.exp E * fieldTrace v L T m i 0)
    (h1 : ∀ s : WaitState D (k * M), 1 / T / 2 ^ p * rate τ b s ≤ 1 / 2)
    (h2 : ∀ s : WaitState D (k * M), 1 / T / 2 ^ p *
      (64 * Fintype.card (WaitState D (k * M)) * ampl τ C b s ^ 2 * τ) ≤ rate τ b s)
    (h3 : ∀ i ≤ n, fieldGrid L (1 / T) (fieldEnergy v L m W : (Fin i → Plane) → ℝ) (2 ^ p - 1) ≤
      ENNReal.ofReal (5 / 4 * boseTrace L i (fieldEnergy v L m W) (1 / T)))
    (h4 : ENNReal.ofReal (5 / 8 * fieldTrace v L T m n 0) ≤ gridPart v L T m (2 ^ p - 1) n)
    (h5 : gridPart v L T m (2 ^ p - 1) n ≠ ∞)
    {y : (Fin (2 ^ (p - q) + 1) → Plane) → ℝ} (hy : Measurable y) (hy0 : ∀ w, 0 ≤ y w)
    (hyp : ∀ w (u : Fin 2 → ℤ), y (fun i => w i + period L u) = y w)
    (hyb : ∀ σ₁ σ₂ x x', τ ≤ σ₁ → σ₁ ≤ 2 * τ → τ ≤ σ₂ → σ₂ ≤ 2 * τ →
      bridgeIntegral (1 / T / 2 ^ p) σ₁ σ₂ (2 ^ (p - q))
        (fun w => ENNReal.ofReal (Real.exp (y w) - 1)) x x' ≤
      ENNReal.ofReal (∑ d, Real.exp (-2 * b d) *
        {x | boxOf L k x ∈ Ω d}.indicator 1 x * {x | boxOf L k x ∈ Ω d}.indicator 1 x' *
          heat (c₁ * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x))) :
    gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
      (∑ i, y fun k => w i ⟨min k (2 ^ p - 1), by omega⟩))) ^ 2 ^ p ≤
      ENNReal.ofReal (2 * Real.exp (E + 2 * (lineSum ^ 2 * M ^ 2 *
        ∑ d, Real.exp (-b d) * (Ω d).card))) ^ (5 * 2 ^ (p - q')) := by
  have hr1 : 0 < 2 ^ (p - q') := by positivity
  have hrr : 2 ^ (p - q) ≤ 2 ^ (p - q') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8r : 8 * 2 ^ (p - q') ≤ 2 ^ p := by
    calc 8 * 2 ^ (p - q') = 2 ^ (3 + (p - q')) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hτ : 0 < τ := by rw [hτq]; positivity
  have hrh : ((2 ^ (p - q') : ℕ) : ℝ) * (1 / T / 2 ^ p) = τ := by
    have h6 : (2 : ℝ) ^ p = 2 ^ (p - q') * 2 ^ q' := by rw [← pow_add]; congr 1; omega
    rw [hτq, h6, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hτ₀ : 1 / T / 2 ^ q ≤ τ := by
    rw [hτq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two hqq)
  have hj : 2 ^ p - 1 + 1 = 2 ^ p := Nat.sub_add_cancel Nat.one_le_two_pow
  have hjr : ((2 ^ p - 1 : ℕ) : ℝ) + 1 = 2 ^ p := by exact_mod_cast hj
  have hJh : ((2 ^ p - 1 + 1 : ℕ) : ℝ) * (1 / T / 2 ^ p) = 2 ^ q' * τ := by
    rw [hτq, hj, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hp2 : 2 ^ p - 1 + 1 = 2 ^ (p - 2 + 2) := by rw [hj]; congr 1; omega
  have har : 2 * 2 ^ (p - q') + 2 ^ (p - q) ≤ 2 ^ p - 1 := by omega
  rw [gridMean_test_eq hv hL hT m n har hy hy0 hyp]
  have hf : Measurable fun w => ENNReal.ofReal (Real.exp (y w) - 1) :=
    ((Real.measurable_exp.comp hy).sub_const 1).ennreal_ofReal
  have h6 := gridMean_le_of_steps (Ω := Ω) (h := 1 / T / 2 ^ p) hk hM hv hc₁ hC hheat hL hT hτ hb hl hl'
    hp2 hr1 hrr (h8r.trans_eq hj.symm) (by rw [hjr]) hrh hJh hR (by positivity) hτ₀ hW hW0 hWf hz hins
    hfield h1 h2 h3 h4 h5 hf hyb
  exact le_trans (le_of_eq (congrArg (fun e => _ ^ e) hj.symm)) h6

end BoseGas2D.Gas.RareArms
