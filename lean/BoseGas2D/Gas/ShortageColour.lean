-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortagePotential
import BoseGas2D.Gas.TrialBasicRegions
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.Colouring
import BoseGas2D.Gas.IdealRegion

/-!
# Shortage: two colours

The inside colour lives in the central two thirds of the boxes, the outside colour keeps away from their
central halves.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

open Unfold

/-- The two colours of the cutoff, and the field that they cost. -/
theorem exists_two_colours : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 2 → ZMod k)), 0 < L → ∃ p : Fin 3 → Plane → ℝ, (∀ c, ContDiff ℝ 1 (p c)) ∧
      (∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x) ∧ (∀ x, ∑ c, p c x ^ 2 = 1) ∧
      (∀ x, ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 ≤ C₀ / (L / k) ^ 2) ∧
      (∀ x, boxOf L k x ∉ B → ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 = 0) ∧
      (∀ x, p 0 x ≠ 0 → boxOf L k x ∈ B ∧ x ∈ boxCore L k) ∧
      (∀ x, p 1 x ≠ 0 → boxOf L (k * 24) x ∉ window B 6 17) ∧ ∀ x, p 2 x = 0 := by
  obtain ⟨C, hC, h⟩ := exists_box_cutoff
  have hpi := Real.pi_pos
  refine ⟨(Real.pi / 2) ^ 2 * (24 * C) ^ 2, by positivity, fun L k _ B hL => ?_⟩
  obtain ⟨θ, hd, hp, h01, hB, hN, hg⟩ := h L (k * 24) (window B 6 17) hL
  have hin : ∀ x, θ x ≠ 0 → boxOf L k x ∈ B ∧ x ∈ boxCore L k := fun x hx => by
    have h1 : boxOf L (k * 24) x ∈ boxNear 2 (window B 6 17) := by
      by_contra hn
      exact hx (hN x hn)
    have h2 := mem_of_mem_boxNear (r := 2) (by norm_num) (by norm_num) h1
    exact ⟨h2.1, mem_boxCore fun i => by have := h2.2 i; push_cast at this; omega⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hdiff : Differentiable ℝ θ := hd.differentiable one_ne_zero
  have hs : ∀ x, HasFDerivAt (fun x => Real.pi / 2 * θ x) ((Real.pi / 2) • fderiv ℝ θ x) x :=
    fun x => (hdiff x).hasFDerivAt.const_mul _
  have hsum : ∀ x, ∑ c, ‖fderiv ℝ ((![fun x => Real.sin (Real.pi / 2 * θ x),
      fun x => Real.cos (Real.pi / 2 * θ x), fun _ => 0] : Fin 3 → Plane → ℝ) c) x‖ ^ 2 =
        (Real.pi / 2) ^ 2 * ‖fderiv ℝ θ x‖ ^ 2 := by
    intro x
    rw [Fin.sum_univ_three]
    change ‖fderiv ℝ (fun x => Real.sin (Real.pi / 2 * θ x)) x‖ ^ 2 +
      ‖fderiv ℝ (fun x => Real.cos (Real.pi / 2 * θ x)) x‖ ^ 2 +
      ‖fderiv ℝ (fun _ : Plane => (0 : ℝ)) x‖ ^ 2 = _
    rw [(hs x).sin.fderiv, (hs x).cos.fderiv, fderiv_fun_const]
    simp only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, Pi.zero_apply, norm_zero]
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * θ x)
    linear_combination (Real.pi / 2) ^ 2 * ‖fderiv ℝ θ x‖ ^ 2 * this
  refine ⟨![fun x => Real.sin (Real.pi / 2 * θ x), fun x => Real.cos (Real.pi / 2 * θ x),
    fun _ => 0], fun c => ?_, fun c x u => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx hb => hx ?_, fun x => rfl⟩
  · fin_cases c
    · exact (contDiff_const.mul hd).sin
    · exact (contDiff_const.mul hd).cos
    · exact contDiff_const
  · fin_cases c
    · change Real.sin (Real.pi / 2 * θ _) = Real.sin (Real.pi / 2 * θ _); rw [hp]
    · change Real.cos (Real.pi / 2 * θ _) = Real.cos (Real.pi / 2 * θ _); rw [hp]
    · rfl
  · rw [Fin.sum_univ_three]
    change Real.sin (Real.pi / 2 * θ x) ^ 2 + Real.cos (Real.pi / 2 * θ x) ^ 2 + 0 ^ 2 = 1
    rw [Real.sin_sq_add_cos_sq]; norm_num
  · rw [hsum]
    calc _ ≤ (Real.pi / 2) ^ 2 * (C * (k * 24 : ℕ) / L) ^ 2 := by
          gcongr
          exact hg x
      _ = _ := by push_cast; field_simp
  · have h0 : θ x = 0 := by
      by_contra h0
      exact hx (hin x h0).1
    have hmin : IsLocalMin θ x := Filter.Eventually.of_forall fun y => by
      rw [h0]; exact (h01 y).1
    rw [hsum, hmin.fderiv_eq_zero]
    simp
  · refine hin x fun h0 => hx ?_
    change Real.sin (Real.pi / 2 * θ x) = 0
    rw [h0, mul_zero, Real.sin_zero]
  · change Real.cos (Real.pi / 2 * θ x) = 0
    rw [hB x hb, mul_one, Real.cos_pi_div_two]

/-- In the empty region there is only the state without particles. -/
theorem boseRegion_empty {L : ℝ} {n : ℕ} (hn : n ≠ 0) (U : (Fin n → Plane) → ℝ) (t : ℝ) :
    boseRegion L n ∅ U t = 0 := by
  refine le_antisymm (TrialBasic.regionTrace_le fun r ξ h1 _ => ?_) bot_le
  have h : ∀ a, ξ a = 0 := fun a => funext fun X =>
    TrialBasic.isTrial_eq_zero (i := ⟨0, Nat.pos_of_ne_zero hn⟩) (h1 a).1 (notMem_empty _)
  simp [h, peierlsTerm]

/-- The empty region counts for one if there is no particle. -/
theorem boseRegion_empty_le (n : ℕ) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    boseRegion L n ∅ 0 t ≤ if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    obtain ⟨C, hC, h⟩ := exists_ideal_region_bound
    simpa using h L t ∅ hL ht MeasurableSet.empty (by simp) 1
  · rw [boseRegion_empty hn]

/-- The sum over three colours, the last of which does not occur. -/
theorem sum_colour_le (n : ℕ) (R₀ R₁ R₂ : ℕ → ℝ≥0∞) (h : ∀ j, R₂ j ≤ if j = 0 then 1 else 0) :
    ∑ k ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun k => k.1 + k.2 ≤ n,
      R₀ k.1 * R₁ k.2 * R₂ (n - k.1 - k.2) ≤ ∑ i ∈ Finset.range (n + 1), R₀ i * R₁ (n - i) := by
  calc _ ≤ ∑ k ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun k => k.1 + k.2 ≤ n,
        if k.2 = n - k.1 then R₀ k.1 * R₁ k.2 else 0 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 := (Finset.mem_filter.1 hk).2
        have h1 := h (n - k.1 - k.2)
        split_ifs with h2
        · rw [ite_eq_left (by omega)] at h1
          exact mul_le_of_le_one_right' h1
        · rw [ite_eq_right (by omega)] at h1
          rw [le_antisymm h1 bot_le, mul_zero]
    _ ≤ ∑ k ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        if k.2 = n - k.1 then R₀ k.1 * R₁ k.2 else 0 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (n - i) fun j => R₀ i * R₁ j,
          ite_eq_left (Finset.mem_range.2 (by omega))]

/-- A constant potential gives a factor. -/
theorem boseRegion_const_le {L : ℝ} (hL : 0 < L) (n : ℕ) (D : Set Plane) (c t : ℝ) :
    boseRegion L n D (fun _ => c) t ≤
      ENNReal.ofReal (Real.exp (-(t * c))) * boseRegion L n D 0 t := by
  refine TrialBasic.regionTrace_le fun r ξ h1 h2 => ?_
  have h : ∀ a, peierlsTerm L (fun _ => c) t (ξ a) =
      Real.exp (-(t * c)) * peierlsTerm L 0 t (ξ a) := fun a => by
    have hn := TrialBasic.isNice_of_isTrial (h1 a).1
    have h3 : formEnergy L (fun _ => c) (ξ a) =
        formEnergy L 0 (ξ a) + c * ∫ X in cells (Fin n) L, ξ a X ^ 2 := by
      unfold formEnergy
      rw [← integral_const_mul, ← integral_add (hn.integrableOn_energy hL (U := 0) measurable_zero (B := 0)
        fun X => by simp) ((hn.sq.integrableOn hL).const_mul c)]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp
    unfold peierlsTerm
    rw [h3]
    rcases (TrialBasic.normSq_nonneg L (ξ a)).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [mul_left_comm, ← Real.exp_add, add_div, mul_div_cancel_right₀ _ h0.ne']
      congr 2
      ring
  simp_rw [h]
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl (TrialBasic.le_regionTrace h1 h2)

/-- **Two colours.** The repulsive field `w` acts on the particles inside, the outside sees the error
field `q` on the boxes. -/
theorem exists_colour_bound {v : ℝ → ℝ≥0∞} (hv : Measurable v) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (L q w t : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k)), 0 < L → 0 < t →
      C₀ / (L / k) ^ 2 ≤ q → 0 ≤ w → ∃ D₀ D₂ : Set Plane, MeasurableSet D₀ ∧
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D₀ ↔ x ∈ D₀) ∧ (∀ x ∈ D₀, boxOf L k x ∈ B) ∧
        (∀ x ∈ D₂, boxOf L (k * 24) x ∉ window B 6 17) ∧
        ENNReal.ofReal (boseTrace L n (fun X => energy v L m X + w * coreCount L k B X) t) ≤
          ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-(t * ((w - q) * i)))) *
            boseRegion L i D₀ 0 t *
              boseRegion L (n - i) D₂ (fun X => energy v L m X - q * boxCount L k B X) t := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := exists_two_colours
  refine ⟨C₀, hC₀, fun L q w t m n k _ B hL ht hq hw => ?_⟩
  obtain ⟨p, hd, hp, hp1, he, he0, hin, hout, h2⟩ := h L k B hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hE := isPotential_energy hv L m
  have hU1 : ∀ i, IsPotential L fun X : Fin i → Plane =>
      energy v L m X - q * boxCount L k B X := fun i =>
    isPotential_sub (hE i) (isPotential_const_mul (isPotential_boxCount hL k _ i) q)
  have hU : IsPotential L fun X : Fin n → Plane => energy v L m X + w * coreCount L k B X := by
    have h3 := isPotential_sub (hE n)
      (isPotential_const_mul (isPotential_coreCount hL k B n) (-w))
    simpa only [neg_mul, sub_neg_eq_add] using h3
  refine ⟨{x | p 0 x ≠ 0}, {x | p 1 x ≠ 0},
    (isOpen_ne_fun (hd 0).continuous continuous_const).measurableSet,
    fun x u => by simp only [mem_ofPred_eq, hp], fun x hx => (hin x hx).1, hout, ?_⟩
  have key := boseTrace_le_sum_colour hL hU ht p hd hp hp1
    (e := fun x => if boxOf L k x ∈ B then q else 0)
    (fun x => by
      by_cases hx : boxOf L k x ∈ B
      · simp only [hx, ite_true]; exact (he x).trans hq
      · simp only [hx, ite_false]; exact (he0 x hx).le)
    ![fun i _ => (w - q) * i, fun i X => energy v L m X - q * boxCount L k B X, fun _ _ => 0]
    (fun c i => by
      fin_cases c
      · exact isPotential_const L i _
      · exact hU1 i
      · exact isPotential_const L i 0)
    (fun n₀ n₁ n₂ σ X h0 h1 h3 => by
      change (w - q) * n₀ + (energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) -
          q * boxCount L k B (fun a => X (σ (Sum.inr (Sum.inl a))))) + 0 ≤ _
      have e1 := energy_split_le v L m σ X
      have e0 := energy_nonneg v L m fun a => X (σ (Sum.inl a))
      have e2 : (n₀ : ℝ) ≤ coreCount L k B X := by
        have h4 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n₀)))
          (t := Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧ X i ∈ boxCore L k)
          (fun a => σ (Sum.inl a)) (fun a _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hin _ (h0 a)⟩)
          (σ.injective.comp Sum.inl_injective).injOn
        rw [Finset.card_univ, Fintype.card_fin] at h4
        unfold coreCount
        exact_mod_cast h4.trans (le_of_eq (by congr!))
      have e3 : ∑ i, (if boxOf L k (X i) ∈ B then q else 0) ≤
          q * n₀ + q * boxCount L k B (fun a => X (σ (Sum.inr (Sum.inl a)))) := by
        rw [← σ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have e4 : ∑ b : Fin n₂, (if boxOf L k (X (σ (Sum.inr (Sum.inr b)))) ∈ B
            then q else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => absurd (h2 _) (h3 b)
        rw [e4, add_zero]
        refine add_le_add ?_ (le_of_eq ?_)
        · refine (Finset.sum_le_card_nsmul _ _ q fun a _ => ?_).trans (le_of_eq ?_)
          · split_ifs <;> simp [hq0]
          · simp [mul_comm]
        · unfold boxCount
          rw [← Finset.sum_boole, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by simp
      have e5 := mul_le_mul_of_nonneg_left e2 hw
      linarith)
  refine key.trans ?_
  have hempty : {x : Plane | p 2 x ≠ 0} = ∅ := by ext x; simp [h2]
  rw [hempty]
  refine (sum_colour_le n
    (fun i => boseRegion L i {x | p 0 x ≠ 0} (fun _ => (w - q) * i) t)
    (fun i => boseRegion L i {x | p 1 x ≠ 0} (fun X => energy v L m X - q * boxCount L k B X) t)
    (fun j => boseRegion L j ∅ (fun _ => 0) t) fun j => boseRegion_empty_le j hL ht).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul' (boseRegion_const_le hL i _ _ t) le_rfl

end BoseGas2D.Gas.Shortage
