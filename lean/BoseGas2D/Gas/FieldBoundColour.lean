-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.Colouring
import BoseGas2D.Gas.IdealRegion

/-!
# Two colours

A cutoff adapted to a set of boxes gives two colours, one inside and one outside. The partition function
is at most the sum over the number of particles with the inside colour.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

open Unfold

/-- The two colours of a cutoff, and the field that they cost. -/
theorem exists_two_colours : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 2 → ZMod k)), 0 < L → ∃ p : Fin 3 → Plane → ℝ, (∀ c, ContDiff ℝ 1 (p c)) ∧
      (∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x) ∧ (∀ x, ∑ c, p c x ^ 2 = 1) ∧
      (∀ x, ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 ≤ C₀ / (L / k) ^ 2) ∧
      (∀ x, boxOf L k x ∉ boxNear 2 B → ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 = 0) ∧
      (∀ x, p 0 x ≠ 0 → boxOf L k x ∈ boxNear 2 B) ∧ (∀ x, p 1 x ≠ 0 → boxOf L k x ∉ B) ∧
      ∀ x, p 2 x = 0 := by
  obtain ⟨C, hC, h⟩ := exists_box_cutoff
  have hpi := Real.pi_pos
  refine ⟨(Real.pi / 2) ^ 2 * C ^ 2, by positivity, fun L k _ B hL => ?_⟩
  obtain ⟨θ, hd, hp, h01, hB, hN, hg⟩ := h L k B hL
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
    calc _ ≤ (Real.pi / 2) ^ 2 * (C * k / L) ^ 2 := by
          gcongr
          exact hg x
      _ = _ := by field_simp
  · have h0 : θ x = 0 := hN x hx
    have hmin : IsLocalMin θ x := Filter.Eventually.of_forall fun y => by
      rw [h0]; exact (h01 y).1
    rw [hsum, hmin.fderiv_eq_zero]
    simp
  · by_contra hb
    apply hx
    change Real.sin (Real.pi / 2 * θ x) = 0
    rw [hN x hb, mul_zero, Real.sin_zero]
  · change Real.cos (Real.pi / 2 * θ x) = 0
    rw [hB x hb, mul_one, Real.cos_pi_div_two]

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

/-- **Two colours.** The field `W` acts on the particles inside only, the outside sees the error field
`q` on the neighbours. -/
theorem exists_colour_bound {v : ℝ → ℝ≥0∞} (hv : Measurable v) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (L q t : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k))
      (W : ∀ i, (Fin i → Plane) → ℝ), 0 < L → 0 < t → C₀ / (L / k) ^ 2 ≤ q →
        (∀ i, IsPotential L (W i)) →
        (∀ (i : ℕ) (e : Fin i → Fin n) (X : Fin n → Plane), Function.Injective e →
          (∀ a ∉ range e, boxOf L k (X a) ∉ B) → W n X ≤ W i (X ∘ e)) →
        ∃ D : Set Plane, MeasurableSet D ∧ (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) ∧
          (∀ x ∈ D, boxOf L k x ∈ boxNear 2 B) ∧
          ENNReal.ofReal (boseTrace L n (fun X => energy v L m X - W n X) t) ≤
            ∑ i ∈ Finset.range (n + 1),
              boseRegion L i D (fun X => energy v L m X - W i X - q * i) t *
                ENNReal.ofReal (boseTrace L (n - i)
                  (fun X => energy v L m X - q * boxCount L k (boxNear 2 B) X) t) := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := exists_two_colours
  refine ⟨C₀, hC₀, fun L q t m n k _ B W hL ht hq hW hloc => ?_⟩
  obtain ⟨p, hd, hp, hp1, he, he0, hin, hout, h2⟩ := h L k B hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hE := isPotential_energy hv L m
  have hU1 : ∀ i, IsPotential L fun X : Fin i → Plane =>
      energy v L m X - q * boxCount L k (boxNear 2 B) X := fun i =>
    isPotential_sub (hE i) (isPotential_const_mul (isPotential_boxCount hL k _ i) q)
  refine ⟨{x | p 0 x ≠ 0}, (isOpen_ne_fun (hd 0).continuous continuous_const).measurableSet,
    fun x u => by simp only [mem_ofPred_eq, hp], hin, ?_⟩
  have key := boseTrace_le_sum_colour hL (isPotential_sub (hE n) (hW n)) ht p hd hp hp1
    (e := fun x => if boxOf L k x ∈ boxNear 2 B then q else 0)
    (fun x => by
      by_cases hx : boxOf L k x ∈ boxNear 2 B
      · simp only [hx, ite_true]; exact (he x).trans hq
      · simp only [hx, ite_false]; exact (he0 x hx).le)
    ![fun i X => energy v L m X - W i X - q * i,
      fun i X => energy v L m X - q * boxCount L k (boxNear 2 B) X, fun _ _ => 0]
    (fun c i => by
      fin_cases c
      · exact isPotential_sub (isPotential_sub (hE i) (hW i)) (isPotential_const L i _)
      · exact hU1 i
      · exact isPotential_const L i 0)
    (fun n₀ n₁ n₂ σ X h0 h1 h3 => by
      change (energy v L m (fun a => X (σ (Sum.inl a))) - W n₀ (fun a => X (σ (Sum.inl a))) - q * n₀) +
        (energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) -
          q * boxCount L k (boxNear 2 B) (fun a => X (σ (Sum.inr (Sum.inl a))))) + 0 ≤ _
      have e1 := energy_split_le v L m σ X
      have e2 : W n X ≤ W n₀ (fun a => X (σ (Sum.inl a))) := by
        refine hloc n₀ (fun a => σ (Sum.inl a)) X (σ.injective.comp Sum.inl_injective) fun a ha => ?_
        obtain ⟨b, rfl⟩ := σ.surjective a
        rcases b with b | b | b
        · exact absurd ⟨b, rfl⟩ ha
        · exact hout _ (h1 b)
        · exact absurd (h2 _) (h3 b)
      have e3 : ∑ i, (if boxOf L k (X i) ∈ boxNear 2 B then q else 0) ≤
          q * n₀ + q * boxCount L k (boxNear 2 B) (fun a => X (σ (Sum.inr (Sum.inl a)))) := by
        rw [← σ.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have e4 : ∑ b : Fin n₂, (if boxOf L k (X (σ (Sum.inr (Sum.inr b)))) ∈ boxNear 2 B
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
      linarith)
  refine key.trans ?_
  have hempty : {x : Plane | p 2 x ≠ 0} = ∅ := by ext x; simp [h2]
  rw [hempty]
  refine (sum_colour_le n
    (fun i => boseRegion L i {x | p 0 x ≠ 0} (fun X => energy v L m X - W i X - q * i) t)
    (fun i => boseRegion L i {x | p 1 x ≠ 0}
      (fun X => energy v L m X - q * boxCount L k (boxNear 2 B) X) t)
    (fun j => boseRegion L j ∅ (fun _ => 0) t) fun j => boseRegion_empty_le j hL ht).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul' le_rfl (boseRegion_le_trace hL (hU1 _) ht _)

end BoseGas2D.Gas.FieldBound
