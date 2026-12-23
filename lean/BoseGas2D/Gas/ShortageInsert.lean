-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortagePotential
public import BoseGas2D.Gas.ShortageOrbital
import BoseGas2D.Gas.ShortageProduct

/-!
# Shortage: particles in the central quarters

In the central quarters of the boxes there is room for a small fraction of the mean number of particles,
at a small cost for every particle, when the other particles keep away from the central halves.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

open Unfold

theorem two_pow_le_exp (N : ℕ) : (2 : ℝ) ^ N ≤ Real.exp N := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ zero_le_two h N
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

theorem lt_log_inv {ρ c : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-c)) : c < Real.log (1 / ρ) := by
  have h1 := Real.log_lt_log hρ h
  rw [Real.log_exp] at h1
  rw [one_div, Real.log_inv]
  linarith

theorem cut_neg (L b₀ b : ℝ) (w : Plane) : cut L b₀ b (-w) = cut L b₀ b w := by
  rw [cut, torusNorm_neg, cut]

theorem boxCount_le_of_injective (L : ℝ) {k i n : ℕ} (B : Finset (Fin 2 → ZMod k))
    {e : Fin i → Fin n} (he : Function.Injective e) (X : Fin n → Plane) :
    boxCount L k B (fun a => X (e a)) ≤ boxCount L k B X := by
  classical
  unfold boxCount
  refine Finset.card_le_card_of_injOn e (fun a ha => ?_) he.injOn
  have ha := (Finset.mem_filter.1 ha).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩

/-- **A state of `i` particles in the central quarters.** -/
theorem exists_state {L b₀ b M e δ α : ℝ} (hL : 0 < L) (h₀ : 0 < b₀) (hb : b₀ < b) {f : Plane → ℝ}
    (hf : IsOrbital L f M e) (hα : Real.pi * b ^ 2 ≤ α) (hδ : 2 * Real.pi / Real.log (b / b₀) ≤ δ)
    {i : ℕ} (hi : 4 * M * (i * α) ≤ 1) :
    ∃ Ψ : (Fin i → Plane) → ℝ, IsTame Ψ ∧ IsPeriodic L Ψ ∧
      (∀ (π : Equiv.Perm (Fin i)) X, Ψ (X ∘ π) = Ψ X) ∧ ∫ X in cells (Fin i) L, Ψ X ^ 2 = 1 ∧
      ∫ X in cells (Fin i) L, gradSq Ψ X ≤ i * (4 * e + 8 * M * (i * δ)) ∧
      ∀ X, Ψ X ≠ 0 → (∀ a, f (X a) ≠ 0) ∧ ∀ a a', a ≠ a' → b₀ < torusNorm L (X a - X a') := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_chain hL hf (isCut_cut h₀ hb)
    ((integral_cut_le hL h₀ hb).trans hα) ((integral_gradP_cut_le hL h₀ hb).trans hδ) hi i le_rfl
  refine ⟨rms ψ, rms_tame h1, rms_periodic h2, rms_perm ψ, ?_, ?_, fun X hX => ?_⟩
  · rw [integral_rms_sq hL h1, h3]
  · exact (integral_gradSq_rms_le hL h1).trans h4
  · obtain ⟨π, hπ⟩ := exists_of_rms_ne_zero hX
    obtain ⟨h6, h7⟩ := h5 _ hπ
    refine ⟨fun a => by simpa using h6 (π.symm a), fun a a' hne => ?_⟩
    have h8 : cut L b₀ b (X a - X a') ≠ 1 := by
      rcases lt_or_gt_of_ne (π.symm.injective.ne hne) with h | h
      · simpa using h7 _ _ h
      · rw [← neg_sub, cut_neg]
        simpa using h7 _ _ h
    by_contra hle
    exact h8 (cut_eq_one h₀ hb (not_lt.1 hle))

/-- **Particles in the central quarters** of the boxes of `B`. -/
theorem exists_insert_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧
    ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ (L q η t : ℝ) (m l i k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k))
      (D₂ : Set Plane), 0 < L → 0 < t → 0 ≤ q → 0 ≤ η → η ≤ 1 → B.Nonempty →
        1 ≤ (L / k) ^ 2 * energyScale ρ → (i : ℝ) ≤ η * (ρ * (B.card * (L / k) ^ 2)) →
        (∀ x ∈ D₂, boxOf L (k * 24) x ∉ window B 6 17) →
          boseRegion L l D₂ (fun X => energy v L m X - q * boxCount L k B X) t ≤
            ENNReal.ofReal (Real.exp (t * (i * (C * (1 / (L / k) ^ 2 + η * energyScale ρ)))) *
              boseTrace L (i + l) (fun X => energy v L m X - q * boxCount L k B X) t) := by
  obtain ⟨C₀, hC₀, horb⟩ := exists_orbital
  obtain ⟨R, hR⟩ := hv.finite_range
  set b₀ := max R 1 + 1 with hb₀
  have hRb : R < b₀ := by have := le_max_left R 1; linarith
  have hb1 : 1 < b₀ := by have := le_max_right R 1; linarith
  have h₀ : 0 < b₀ := by linarith
  have hlog₀ : 0 < Real.log b₀ := Real.log_pos hb1
  refine ⟨4 * C₀ + 73728, min (Real.exp (-(24 + 8 * Real.log b₀))) (1 / (64 * b₀ ^ 2)),
    by positivity, by positivity,
    fun ρ hρ hρ1 L q η t m l i k _ B D₂ hL ht hq hη hη1 hB hs hi hD => ?_⟩
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hl := lt_log_inv hρ (hρ1.trans_le (min_le_left _ _))
  have hρ2 := hρ1.trans_le (min_le_right _ _)
  have hu : energyScale ρ = ρ / Real.log (1 / ρ) := rfl
  set ℓ := Real.log (1 / ρ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hρℓ : ρ = Real.exp (-ℓ) := by
    rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hρ]
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hs0 : 0 < L / k := by positivity
  -- the side of a box is larger than the range
  have hside : b₀ < L / k / 8 := by
    have h1 : 1 ≤ (L / k) ^ 2 * ρ := by
      refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hu]
      exact div_le_self hρ.le (by linarith)
    have h2 : ρ * (64 * b₀ ^ 2) < 1 := (lt_div_iff₀ (by positivity)).1 hρ2
    have h3 : (8 * b₀) ^ 2 < (L / k) ^ 2 := by
      refine lt_of_mul_lt_mul_right ?_ hρ.le
      linarith
    have h4 := lt_of_pow_lt_pow_left₀ 2 hs0.le h3
    linarith
  -- the outer radius of the cutoff
  set b := Real.exp (ℓ / 4) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hbb : b₀ < b := by
    rw [hb, ← Real.log_lt_iff_lt_exp h₀]
    linarith
  have hρb : ρ * b ^ 2 ≤ 1 / 4096 := by
    have h1 : ρ * b ^ 2 = (Real.exp (ℓ / 2))⁻¹ := by
      rw [hρℓ, hb, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have h2 := two_pow_le_exp 12
    have h3 : Real.exp ((12 : ℕ) : ℝ) ≤ Real.exp (ℓ / 2) := by
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h4 := h2.trans h3
    norm_num at h4
    rw [h1, one_div]
    exact inv_anti₀ (by norm_num) h4
  have hδ : 2 * Real.pi / Real.log (b / b₀) ≤ 64 / ℓ := by
    have hΛ : ℓ / 8 ≤ Real.log (b / b₀) := by
      rw [Real.log_div hb0.ne' h₀.ne', hb, Real.log_exp]
      linarith
    have hΛ0 := log_ratio_pos h₀ hbb
    rw [div_le_div_iff₀ hΛ0 hℓ0]
    nlinarith
  obtain ⟨f, hf, hfs⟩ := horb L k B hL hB
  set A := B.card * (L / k) ^ 2 with hA
  have hA0 : 0 < A := mul_pos hB0 (pow_pos hs0 2)
  have hiA : 144 / A * i ≤ 144 * η * ρ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA0]
    linarith
  have hroom : 4 * (144 / A) * (i * (4 * b ^ 2)) ≤ 1 := by
    calc 4 * (144 / A) * (i * (4 * b ^ 2)) = 16 * b ^ 2 * (144 / A * i) := by ring
      _ ≤ 16 * b ^ 2 * (144 * η * ρ) := by gcongr
      _ = 2304 * η * (ρ * b ^ 2) := by ring
      _ ≤ 2304 * 1 * (1 / 4096) := by gcongr
      _ ≤ 1 := by norm_num
  obtain ⟨Ψ, hΨ, hΨp, hΨs, hΨ1, hΨE, hΨD⟩ := exists_state hL h₀ hbb hf
    (mul_le_mul_of_nonneg_right hpi4 (sq_nonneg b)) hδ hroom
  have hE : i * (4 * (C₀ / (L / k) ^ 2) + 8 * (144 / A) * (i * (64 / ℓ))) ≤
      i * ((4 * C₀ + 73728) * (1 / (L / k) ^ 2 + η * energyScale ρ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg i)
    have h1 : 8 * (144 / A) * (i * (64 / ℓ)) ≤ 73728 * (η * energyScale ρ) := by
      calc _ = 512 / ℓ * (144 / A * i) := by ring
        _ ≤ 512 / ℓ * (144 * η * ρ) := by gcongr
        _ = _ := by rw [hu]; ring
    have h2 : 0 ≤ η * energyScale ρ := by rw [hu]; positivity
    have h3 : 0 ≤ 1 / (L / k) ^ 2 := by positivity
    have h4 : 4 * (C₀ / (L / k) ^ 2) = 4 * C₀ * (1 / (L / k) ^ 2) := by ring
    rw [h4]
    nlinarith [mul_nonneg hC₀.le h2]
  have hU : ∀ n, IsPotential L fun X : Fin n → Plane => energy v L m X - q * boxCount L k B X :=
    fun n => isPotential_sub (isPotential_energy hv.measurable L m n)
      (isPotential_const_mul (isPotential_boxCount hL k B n) q)
  have hwin : ∀ x, f x ≠ 0 → boxOf L (k * 24) x ∈ window B 6 17 := fun x hx => by
    have h1 := (mem_window L x).1 (hfs x hx)
    exact (mem_window L x).2 ⟨h1.1, fun j => by have := h1.2 j; omega⟩
  refine boseRegion_le_insert hL finSumFinEquiv (hU _) (hU _) ht
    (D₁ := {x | boxOf L (k * 24) x ∈ window B 6 17})
    (Set.disjoint_left.2 fun x hx hx' => hD x hx' hx) hΨ hΨp hΨs hΨ1 (hΨE.trans hE)
    (fun X hX a => hwin _ ((hΨD X hX).1 a)) fun X hX hY => ?_
  obtain ⟨h1, h2⟩ := hΨD _ hX
  have h3 : energy v L m X = energy v L m fun a : Fin l => X (finSumFinEquiv (Sum.inr a)) := by
    rw [← energy_comp_equiv v L m finSumFinEquiv X]
    refine energy_eq_right v L m fun a s hs => hR _ (hRb.trans ?_)
    rcases s with a' | a'
    · exact h2 a a' fun h => hs (by rw [h])
    · by_contra hle
      refine hD _ (hY a') ?_
      have h4 := mem_window_of_dist (r := 3) (y := X (finSumFinEquiv (Sum.inr a'))) (by norm_num)
        (by norm_num) hL (hfs _ (h1 a)) ?_
      · simpa using h4
      · rw [← torusNorm_neg, neg_sub]
        refine lt_of_le_of_lt (not_lt.1 hle) (hside.trans_le (le_of_eq ?_))
        push_cast
        field_simp
        norm_num
  have h4 : (boxCount L k B fun a : Fin l => X (finSumFinEquiv (Sum.inr a))) ≤ boxCount L k B X :=
    boxCount_le_of_injective L B (finSumFinEquiv.injective.comp Sum.inr_injective) X
  have h5 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h4) hq
  rw [h3]
  linarith

end BoseGas2D.Gas.Shortage
