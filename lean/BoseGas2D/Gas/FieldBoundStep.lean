-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.FieldBoundColour
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.LocalEnergy
import BoseGas2D.Gas.IdealRegion

/-!
# One step of the field bound

A bound for the field `u` on all sets of boxes gives a bound for a stronger field, with a small part of
the constant of the first one.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

open Unfold

/-- The field bound for the field `u`, with the constant `G`, for at most `n` particles. -/
@[expose] def HasField (v : ℝ → ℝ≥0∞) (L T u ρ : ℝ) (m k n : ℕ) (G : ℝ) : Prop :=
  ∀ j ≤ n, ∀ B : Finset (Fin 2 → ZMod k), B.Nonempty →
    fieldTrace v L T m j (fun X => u * boxCount L k B X) ≤
      Real.exp (G * (u / T * (ρ * B.card * (L / k) ^ 2))) * fieldTrace v L T m j 0

theorem fieldTrace_zero (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) :
    fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by
  unfold fieldTrace
  congr 1
  funext X
  exact sub_zero _

theorem fieldTrace_pos {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) : 0 < fieldTrace v L T m n W :=
  boseTrace_pos hL (isPotential_sub (isPotential_energy hv L m n) hW) (by positivity)

/-- Removal of several particles. -/
theorem fieldTrace_sub_le {v : ℝ → ℝ≥0∞} {L T ρ A : ℝ} {m n : ℕ}
    (h : ∀ j, ((j + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2 →
      fieldTrace v L T m j 0 ≤ Real.exp A * fieldTrace v L T m (j + 1) 0)
    (hn : (n : ℝ) ≤ 8 * ρ * L ^ 2) {i : ℕ} (hi : i ≤ n) :
    fieldTrace v L T m (n - i) 0 ≤ Real.exp (A * i) * fieldTrace v L T m n 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h (n - (i + 1)) (le_trans (by exact_mod_cast (by omega : n - (i + 1) + 1 ≤ n)) hn)
    rw [show n - (i + 1) + 1 = n - i by omega] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- **The outside.** The error field `ϑ u` costs the part `ϑ` of the constant. -/
theorem outside_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T u ρ G ϑ : ℝ} (hL : 0 < L) (hT : 0 < T)
    {m k n j : ℕ} (hG : HasField v L T u ρ m k n G) (hj : j ≤ n) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1)
    {N : Finset (Fin 2 → ZMod k)} (hN : N.Nonempty) :
    boseTrace L j (fun X => energy v L m X - ϑ * u * boxCount L k N X) (1 / T) ≤
      Real.exp (ϑ * G * (u / T * (ρ * N.card * (L / k) ^ 2))) *
        fieldTrace v L T m j 0 := by
  have hW := isPotential_const_mul (isPotential_boxCount hL k N j) (u)
  have hE := isPotential_energy hv L m j
  have ht : 0 < 1 / T := by positivity
  set A := u / T * (ρ * N.card * (L / k) ^ 2)
  set Z := fieldTrace v L T m j 0 with hZ
  have hZ0 : 0 < Z := fieldTrace_pos hv hL hT m j (isPotential_const L j 0)
  have hZ1 := fieldTrace_pos hv hL hT m j hW
  have key := boseTrace_convex hL (n := j) (α := Fin 2)
    (U := ![energy v L m, fun X => energy v L m X - u * boxCount L k N X])
    (fun a => by
      fin_cases a
      · exact hE
      · exact isPotential_sub hE hW) ht (θ := ![1 - ϑ, ϑ])
    (fun a => by
      fin_cases a
      · exact sub_nonneg.2 h1
      · exact h0) (by simp [Fin.sum_univ_two])
  rw [Fin.prod_univ_two] at key
  change _ ≤ boseTrace L j (energy v L m) (1 / T) ^ (1 - ϑ) *
    fieldTrace v L T m j (fun X => u * boxCount L k N X) ^ ϑ at key
  rw [← fieldTrace_zero, ← hZ] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    funext X
    rw [Fin.sum_univ_two]
    change _ = (1 - ϑ) * energy v L m X + ϑ * (energy v L m X - u * boxCount L k N X)
    ring
  · calc _ ≤ Z ^ (1 - ϑ) * (Real.exp (G * A) * Z) ^ ϑ := by
          gcongr
          exact hG j hj N hN
      _ = Real.exp (ϑ * G * A) * Z := by
          rw [Real.mul_rpow (Real.exp_pos _).le hZ0.le, ← Real.exp_mul, mul_left_comm,
            ← Real.rpow_add hZ0, sub_add_cancel, Real.rpow_one]
          congr 2
          ring

/-- **The inside.** The price of the crowded boxes beats the fields and the insertion. -/
theorem inside_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L c' Λ u t b : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hc' : 0 ≤ c') (htu : 1 ≤ t * u) (hc : (Λ + b + 1) * u ≤ 2⁻¹ * c')
    {k s m n : ℕ} (hs : 0 < s)
    (hloc : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c' * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) {D : Set Plane} {N : Finset (Fin 2 → ZMod k)}
    (hD : ∀ x ∈ D, boxOf L k x ∈ N) (hWf : ∀ f : (Fin n → Plane) → ℝ, IsNice L f →
      ∫ X in cells (Fin n) L, W X * f X ^ 2 ≤
        4⁻¹ * formEnergy L (energy v L m) f + Λ * u * n * ∫ X in cells (Fin n) L, f X ^ 2)
    (q a : ℝ) (hq : q + a = b * u) :
    boseRegion L n D (fun X => energy v L m X - W X - q * n) t ≤
      ENNReal.ofReal (Real.exp (t * (2⁻¹ * c' * (N.card * s ^ 2)))) *
        (ENNReal.ofReal (Real.exp (-(t * a * n))) *
          (ENNReal.ofReal (Real.exp (-n)) * boseRegion L n D 0 (t / 2))) := by
  refine (boseRegion_le_mul (Real.exp_pos _).le fun f hf => peierlsTerm_le ht
    (formEnergy_region_ge (b := q * n) hv hL hc' hs hloc hW hD hf
      (hWf f (isNice_of_isTrial hf)))).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  gcongr
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le h1)
  have h3 := mul_le_mul_of_nonneg_right htu h1
  have h4 : t * n * (q + a) = t * n * (b * u) := by rw [hq]
  nlinarith

/-- **The ideal gas** in the neighbourhood of a set of boxes. -/
theorem ideal_le {C₂ L T ρ u : ℝ} (hC₂ : 0 < C₂)
    (h : ∀ (L t : ℝ) (D : Set Plane), 0 < L → 0 < t →
      MeasurableSet D → (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) → ∀ n : ℕ,
        ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 t ≤
          ENNReal.ofReal (Real.exp (C₂ * (volume (D ∩ cell L)).toReal * (1 / t + 1 / L ^ 2))))
    (hL : 0 < L) (hT : 0 < T) (hTu : T ≤ u) (huρ : u ≤ ρ) {k : ℕ} [NeZero k]
    (hLu : 1 ≤ (L / k) ^ 2 * u) {D : Set Plane} (hDm : MeasurableSet D)
    (hDp : ∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) {N : Finset (Fin 2 → ZMod k)}
    (hD : ∀ x ∈ D, boxOf L k x ∈ N) (n : ℕ) :
    ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 (1 / T / 2) ≤
      ENNReal.ofReal (Real.exp (3 * C₂ * (u / T * (ρ * N.card * (L / k) ^ 2)))) := by
  refine (h L (1 / T / 2) D hL (by positivity) hDm hDp n).trans ?_
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hk0 : (0 : ℝ) < k := by linarith
  have hu : 0 < u := hT.trans_le hTu
  have h1 : (volume (D ∩ cell L)).toReal ≤ N.card * (L / k) ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (measure_mono (inter_subset_inter_left _ hD)).trans (volume_boxes_le hL N)
  have h2 : 1 / (1 / T / 2) + 1 / L ^ 2 ≤ 3 * (u / T * ρ) := by
    have h3 : 1 / L ^ 2 ≤ u := by
      rw [div_le_iff₀ (by positivity)]
      refine hLu.trans ?_
      rw [mul_comm]
      gcongr
      exact div_le_self hL.le hk
    have h4 : 1 / (1 / T / 2) = 2 * T := by field_simp
    have h5 : u ≤ u / T * ρ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT]
      gcongr
      exact hTu.trans huρ
    rw [h4]
    linarith
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  calc _ ≤ C₂ * (N.card * (L / k) ^ 2) * (3 * (u / T * ρ)) := by gcongr
    _ = _ := by ring

/-- A smaller price for the crowded boxes. -/
theorem local_energy_mono {v : ℝ → ℝ≥0∞} {L c₁ c₂ : ℝ} (hL : 0 < L) {k m i : ℕ} (h0 : 0 ≤ c₁)
    (h : c₁ ≤ c₂) {f : (Fin i → Plane) → ℝ} (hf : IsNice L f)
    (hlocal : ∫ X in cells (Fin i) L, c₂ * crowded L k X * f X ^ 2 ≤
      ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2)) :
    ∫ X in cells (Fin i) L, c₁ * crowded L k X * f X ^ 2 ≤
      ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) := by
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun X => by positivity) ?_
    (ae_of_all _ fun X => ?_)) hlocal
  · simp_rw [mul_assoc]
    exact (hf.sq.integrableOn_mul hL (measurable_crowded L k i)
      fun X => crowded_le L k X).const_mul _
  · simp only
    gcongr

/-- One term of the sum over the number of particles inside. -/
theorem term_le {R R' : ℝ≥0∞} {P x E Q F : ℝ} (h1 : R ≤ ENNReal.ofReal (Real.exp P) *
    (ENNReal.ofReal (Real.exp (-x)) * R')) (h2 : F ≤ Real.exp x * Q) (hP : P ≤ E) :
    R * ENNReal.ofReal F ≤ ENNReal.ofReal (Real.exp E * Q) * R' := by
  refine (mul_le_mul' h1 (ENNReal.ofReal_le_ofReal h2)).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos x).le, ENNReal.ofReal_mul (Real.exp_pos E).le]
  have h6 : ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp x) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal (Real.exp P) *
        (ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp x)) * ENNReal.ofReal Q * R' := by
        ring
    _ ≤ _ := by
      rw [h6, mul_one]
      gcongr

/-- The outside with the particles of the inside put back. -/
theorem outside_insert_le {F Z' Z E C₁ u T ϑ : ℝ} {i : ℕ} (hT : 0 < T) (hu : 0 ≤ u) (hϑ1 : ϑ ≤ 1)
    (hZ : 0 ≤ Z) (h2 : F ≤ Real.exp E * Z') (h3 : Z' ≤ Real.exp (C₁ * u / T * i) * Z) :
    F ≤ Real.exp (1 / T * ((1 + C₁ - ϑ) * u) * i) * (Real.exp E * Z) := by
  refine h2.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) (Real.exp_pos _).le
  gcongr
  have h5 : 0 ≤ (1 - ϑ) * (1 / T * u) := mul_nonneg (by linarith) (by positivity)
  calc C₁ * u / T = 1 / T * ((1 + C₁ - ϑ) * u) - (1 - ϑ) * (1 / T * u) := by ring
    _ ≤ _ := by linarith

/-- The three factors together. -/
theorem combine_le {z E₁ E₂ E₃ E Z : ℝ} {S : ℝ≥0∞} (hZ : 0 ≤ Z)
    (h : ENNReal.ofReal z ≤ ENNReal.ofReal (Real.exp E₂ * (Real.exp E₁ * Z)) * S)
    (hS : S ≤ ENNReal.ofReal (Real.exp E₃)) (hE : E₂ + E₁ + E₃ ≤ E) : z ≤ Real.exp E * Z := by
  have h1 := h.trans (mul_le_mul' le_rfl hS)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine h1.trans ?_
  have h7 : Real.exp E₂ * (Real.exp E₁ * Z) * Real.exp E₃ = Real.exp (E₂ + E₁ + E₃) * Z := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [h7]
  gcongr

/-- The scales of one step. -/
theorem exists_step_scales {c a₀ Λ C₁ : ℝ} (hc : 0 < c) (ha₀ : 1 < a₀) :
    ∃ H ρ₁ : ℝ, 0 < H ∧ 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ a, 0 < a → 1 ≤ a ^ 2 * energyScale ρ →
      (0 ≤ energyScale ρ → (Λ + (1 + C₁) + 1) * energyScale ρ ≤ 2⁻¹ * (c * H * energyScale ρ)) ∧
      ∃ s : ℕ, 4 ≤ s ∧ (s : ℝ) ^ 2 ≤ 4 * H * ρ * a ^ 2 ∧ a₀ ≤ a / s ∧
        c * H * energyScale ρ ≤ c / ((a / s) ^ 2 * Real.log (a / s)) := by
  set H := max 1 (2 * (Λ + (1 + C₁) + 1) / c) with hH
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHc : 2 * (Λ + (1 + C₁) + 1) ≤ c * H := by
    have := le_max_right 1 (2 * (Λ + (1 + C₁) + 1) / c)
    rw [← hH, div_le_iff₀ hc] at this
    linarith
  obtain ⟨ρb, hρb, hfine⟩ := exists_fine_grid hc ha₀ hH1
  refine ⟨H, ρb, by linarith, hρb, fun ρ hρ hρ1 a ha hau =>
    ⟨fun hu => ?_, hfine ρ hρ hρ1 a ha hau⟩⟩
  have := mul_le_mul_of_nonneg_right hHc hu
  linarith

/-- One step, with all scales given. -/
theorem step_core {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ u c H C₁ C₂ Λ ϑ G z : ℝ} {m n k s : ℕ}
    (hL : 0 < L) (hT : 0 < T) (hTu : T ≤ u) (hk : 0 < k) (hc : 0 < c) (hH : 0 < H)
    (hϑ : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hs : 0 < s)
    (hs2 : (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 2)
    (hHu : (Λ + (1 + C₁) + 1) * u ≤ 2⁻¹ * (c * H * u))
    (hloc : ∀ (i : ℕ) (f : (Fin i → Plane) → ℝ), ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin i) L, c * H * u * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    (hins : ∀ i ≤ n, fieldTrace v L T m (n - i) 0 ≤
      Real.exp (C₁ * u / T * i) * fieldTrace v L T m n 0)
    {N : Finset (Fin 2 → ZMod k)} (hN : N.Nonempty) (hG : HasField v L T u ρ m k n G)
    {W : ∀ i, (Fin i → Plane) → ℝ} (hW : ∀ i, IsPotential L (W i))
    (hform : ∀ (i : ℕ) (f : (Fin i → Plane) → ℝ), IsNice L f →
      ∫ X in cells (Fin i) L, W i X * f X ^ 2 ≤ 4⁻¹ * formEnergy L (energy v L m) f +
        Λ * u * i * ∫ X in cells (Fin i) L, f X ^ 2)
    {D : Set Plane} (hD : ∀ x ∈ D, boxOf L k x ∈ N)
    (hideal : ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-i)) *
      boseRegion L i D 0 (1 / T / 2) ≤
        ENNReal.ofReal (Real.exp (3 * C₂ * (u / T * (ρ * N.card * (L / k) ^ 2)))))
    (hcol : ENNReal.ofReal z ≤ ∑ i ∈ Finset.range (n + 1),
      boseRegion L i D (fun X => energy v L m X - W i X - ϑ * u * i) (1 / T) *
        ENNReal.ofReal (boseTrace L (n - i)
          (fun X => energy v L m X - ϑ * u * boxCount L k N X) (1 / T))) :
    z ≤ Real.exp ((2 * c * H ^ 2 + 3 * C₂ + ϑ * G) * (u / T * (ρ * N.card * (L / k) ^ 2))) *
      fieldTrace v L T m n 0 := by
  have hu : 0 < u := hT.trans_le hTu
  have ht : 0 < 1 / T := by positivity
  have htu : 1 ≤ 1 / T * u := by rw [one_div_mul_eq_div, le_div_iff₀ hT, one_mul]; exact hTu
  have hc' : 0 ≤ c * H * u := by positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hZ : 0 < fieldTrace v L T m n 0 := fieldTrace_pos hv hL hT m n (isPotential_const L n 0)
  have hE2 : 1 / T * (2⁻¹ * (c * H * u) * (N.card * s ^ 2)) ≤
      2 * c * H ^ 2 * (u / T * (ρ * N.card * (L / k) ^ 2)) := by
    calc _ ≤ 1 / T * (2⁻¹ * (c * H * u) * (N.card * (4 * H * ρ * (L / k) ^ 2))) := by gcongr
      _ = _ := by ring
  have hout : ∀ i, boseTrace L (n - i)
      (fun X => energy v L m X - ϑ * u * boxCount L k N X) (1 / T) ≤
        Real.exp (ϑ * G * (u / T * (ρ * N.card * (L / k) ^ 2))) * fieldTrace v L T m (n - i) 0 :=
    fun i => outside_le hv hL hT hG (Nat.sub_le n i) hϑ hϑ1 hN
  generalize u / T * (ρ * N.card * (L / k) ^ 2) = A at hE2 hideal hout ⊢
  have hterm : ∀ i ∈ Finset.range (n + 1),
      boseRegion L i D (fun X => energy v L m X - W i X - ϑ * u * i) (1 / T) *
        ENNReal.ofReal (boseTrace L (n - i)
          (fun X => energy v L m X - ϑ * u * boxCount L k N X) (1 / T)) ≤
        ENNReal.ofReal (Real.exp (2 * c * H ^ 2 * A) *
          (Real.exp (ϑ * G * A) * fieldTrace v L T m n 0)) *
          (ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 (1 / T / 2)) := by
    intro i hi
    have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
    have h1 := inside_le hv (b := 1 + C₁) hL ht hc' htu hHu hs (hloc i) (hW i) hD (hform i)
      (ϑ * u) ((1 + C₁ - ϑ) * u) (by ring)
    exact term_le h1 (outside_insert_le hT hu.le hϑ1 hZ.le (hout i) (hins i hin)) hE2
  have hsum := hcol.trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum] at hsum
  exact combine_le hZ.le hsum hideal (le_of_eq (by ring))

/-- **One step.** The constant `C₀` is the size of the error field of the cutoff. -/
theorem exists_step {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Λ, 0 ≤ Λ →
    ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L ϑ G : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k))
        (W : ∀ i, (Fin i → Plane) → ℝ), L₁ ≤ L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 → 0 ≤ ϑ → ϑ ≤ 1 →
          C₀ ≤ ϑ * ((L / k) ^ 2 * energyScale ρ) → 1 ≤ (L / k) ^ 2 * energyScale ρ → B.Nonempty →
          0 ≤ G → HasField v L T (energyScale ρ) ρ m k n G → (∀ i, IsPotential L (W i)) →
          (∀ (i : ℕ) (e : Fin i → Fin n) (X : Fin n → Plane), Function.Injective e →
            (∀ a ∉ range e, boxOf L k (X a) ∉ B) → W n X ≤ W i (X ∘ e)) →
          (∀ (i : ℕ) (f : (Fin i → Plane) → ℝ), IsNice L f →
            ∫ X in cells (Fin i) L, W i X * f X ^ 2 ≤ 4⁻¹ * formEnergy L (energy v L m) f +
              Λ * energyScale ρ * i * ∫ X in cells (Fin i) L, f X ^ 2) →
          fieldTrace v L T m n (W n) ≤
            Real.exp ((C + 25 * ϑ * G) * (energyScale ρ / T * (ρ * B.card * (L / k) ^ 2))) *
              fieldTrace v L T m n 0 := by
  obtain ⟨C₀, hC₀, hcol⟩ := exists_colour_bound hv.measurable
  obtain ⟨C₁, ρa, hC₁, hρa, hins⟩ := exists_insertion_bound hv
  obtain ⟨c, a₀, hc, ha₀, hlocal⟩ := exists_local_energy hv
  obtain ⟨C₂, hC₂, hideal⟩ := exists_ideal_region_bound
  refine ⟨C₀, hC₀, fun Λ hΛ => ?_⟩
  obtain ⟨H, ρb, hH0, hρb, hfine⟩ := exists_step_scales (Λ := Λ) (C₁ := C₁) hc ha₀
  refine ⟨25 * (2 * c * H ^ 2 + 3 * C₂), min (Real.exp (-3)) (min ρa ρb), by positivity,
    by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, hTu, huρ⟩ := low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  have hT0 : 0 < T := hT.1
  obtain ⟨L₁, hL₁, hins⟩ := hins ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  refine ⟨L₁, hL₁, fun L ϑ G m n k _ B W hL hm hn hϑ hϑ1 hCϑ hLu hB hG0 hG hW hloc hform => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 0 < L / k := by positivity
  obtain ⟨hHu, s, hs4, hs, has, hcs⟩ := hfine ρ hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (L / k) ha hLu
  replace hHu := hHu hu.le
  have hks : L / (k * s : ℕ) = L / k / s := by push_cast; rw [div_div]
  have hc' : 0 ≤ c * H * energyScale ρ := by positivity
  have hloc' : ∀ (i : ℕ) (f : (Fin i → Plane) → ℝ), ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin i) L, c * H * energyScale ρ * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) :=
    fun i f hf hfp => local_energy_mono hL0 hc' (by rw [hks]; exact hcs) ⟨hf, hfp⟩
      (hlocal L (k * s) hL0 (by nlinarith [NeZero.pos k]) (by rwa [hks]) m i f hm hf hfp)
  have hnn : (n : ℝ) ≤ 8 * ρ * L ^ 2 := by nlinarith [mul_pos hρ (pow_pos hL0 2)]
  obtain ⟨D, hDm, hDp, hD, hcol⟩ := hcol L (ϑ * energyScale ρ) (1 / T) m n k B W hL0
    (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) hW hloc
  have hN25 : ((boxNear 2 B).card : ℝ) ≤ 25 * B.card := by
    have h1 := card_boxNear_le 2 B
    have h2 : (boxNear 2 B).card ≤ 25 * B.card := h1.trans (by omega)
    exact_mod_cast h2
  refine (step_core hv.measurable hL0 hT0 hTu (NeZero.pos k) hc hH0 hϑ hϑ1 (by omega) hs hHu
    hloc' (fun i hi => fieldTrace_sub_le (fun j hj => hins L m j hL hj) hnn hi)
    (hB.mono (subset_boxNear 2 B)) hG hW hform hD
    (ideal_le hC₂ hideal hL0 hT0 hTu huρ hLu hDm hDp hD (n + 1)) hcol).trans ?_
  have hZ : 0 < fieldTrace v L T m n 0 :=
    fieldTrace_pos hv.measurable hL0 hT0 m n (isPotential_const L n 0)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ.le
  calc _ ≤ (2 * c * H ^ 2 + 3 * C₂ + ϑ * G) *
        (energyScale ρ / T * (ρ * (25 * B.card) * (L / k) ^ 2)) := by gcongr
    _ = _ := by ring

end BoseGas2D.Gas.FieldBound
