-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionEnergy
public import BoseGas2D.Gas.GasLimitKernels

/-!
# Insertion: comparison of the partition functions

The partition functions of `n` and of `n + 1` particles are compared with the help of the trial
functions, for any cutoff that is one where the interaction does not vanish.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

/-! ### Product sums -/

theorem norm_le_of_mem_cell {L : ℝ} (hL : 0 < L) {x : Plane} (hx : x ∈ cell L) : ‖x‖ ≤ 2 * L := by
  have h0 := hx 0
  have h1 := hx 1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [Unfold.norm_sq_plane]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem exists_add_period_mem {L : ℝ} (hL : 0 < L) (x : Plane) : ∃ u, x + period L u ∈ cell L := by
  refine ⟨-fun i => ⌊x i / L⌋, ?_⟩
  rw [Unfold.period_neg, ← sub_eq_add_neg, Unfold.sub_period_mem_cell_iff hL]

theorem exists_bound_of_periodic {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : Continuous f)
    (hp : ∀ x u, f (x + period L u) = f x) : ∃ M, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) (2 * L)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨u, hu⟩ := exists_add_period_mem hL x
  rw [← hp x u]
  exact hM _ (mem_closedBall_zero_iff.2 (norm_le_of_mem_cell hL hu))

theorem isTame_of_periodic {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x u, f (x + period L u) = f x) : IsTame f := by
  have hp' : ∀ x u, fderiv ℝ f (x + period L u) = fderiv ℝ f x := fun x u => by
    rw [← fderiv_comp_add_right]
    congr 1
    funext y
    exact hp y u
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hL (f := fun x => ‖fderiv ℝ f x‖)
    (hf.continuous_fderiv one_ne_zero).norm fun x u => by rw [hp']
  refine ⟨⟨M.toNNReal, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable one_ne_zero)
    fun x => ?_⟩, exists_bound_of_periodic hL hf.continuous hp⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact ((le_abs_self _).trans (hM x)).trans (Real.le_coe_toNNReal M)

theorem isTame_of_productSum {L : ℝ} (hL : 0 < L) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (h : IsProductSum L f) : IsTame f ∧ Differentiable ℝ f := by
  obtain ⟨r, g, hg, hp, rfl⟩ := h
  have hg1 : ∀ l i, ContDiff ℝ 1 (g l i) := fun l i => (hg l i).of_le le_top
  refine ⟨isTame_sum _ fun l _ => isTame_prod _ fun i _ =>
    (isTame_of_periodic hL (hg1 l i) (hp l i)).comp ⟨1, LipschitzWith.eval i⟩, ?_⟩
  refine ContDiff.differentiable (n := 1) ?_ one_ne_zero
  refine ContDiff.sum fun l _ => contDiff_prod fun i _ => (hg1 l i).comp ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Plane) i).contDiff

/-! ### The interaction -/

theorem energy_periodic (v : ℝ → ℝ≥0∞) (L : ℝ) (m n : ℕ) :
    IsPeriodic L (energy v L m : (Fin n → Plane) → ℝ) := by
  intro X u
  unfold energy
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : X i + period L (u i) - (X j + period L (u j)) = X i - X j + period L (u i - u j) := by
    rw [Unfold.period_sub]; abel
  rw [h, Unfold.torusNorm_add_period]

theorem energy_comp (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Fin n → Plane) : energy v L m (X ∘ σ) = energy v L m X := by
  unfold energy
  congr 1
  rw [← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else
    (min (v (torusNorm L (X i - X j))) m).toReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else
    (min (v (torusNorm L (X (σ i) - X j))) m).toReal)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, σ.injective.eq_iff]

theorem torusNorm_neg (L : ℝ) (z : Plane) : torusNorm L (-z) = torusNorm L z := by
  unfold torusNorm
  rw [← (Equiv.neg _).iInf_comp (g := fun u => ‖z + period L u‖)]
  refine iInf_congr fun u => ?_
  rw [Equiv.neg_apply, Unfold.period_neg, ← norm_neg, neg_add, neg_neg]

/-- Where the hole does not vanish, the new particle does not interact. -/
theorem energy_cons_mul {L : ℝ} {k : Plane → ℝ} (hk : IsCut L k) {v : ℝ → ℝ≥0∞}
    (hkv : ∀ w, v (torusNorm L w) ≠ 0 → k w = 1) (m : ℕ) {n : ℕ} (X : Fin n → Plane) (z : Plane) :
    energy v L m (Fin.cons z X : Fin (n + 1) → Plane) *
        hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 =
      energy v L m X * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 := by
  by_cases h : ∃ i, k (z - X i) = 1
  · obtain ⟨i, hi⟩ := h
    rw [hole_eq_zero hk (Y := (Fin.cons z X : Fin (n + 1) → Plane)) (i := i) (by simpa using hi)]
    simp
  push Not at h
  have h1 : ∀ i, v (torusNorm L (z - X i)) = 0 := fun i => by
    by_contra hne
    exact h i (hkv _ hne)
  have h2 : ∀ i, v (torusNorm L (X i - z)) = 0 := fun i => by
    rw [← neg_sub, torusNorm_neg, h1]
  congr 1
  unfold energy
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h1]
  simp [Fin.sum_univ_succ, h2, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem isBdd_energy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m n : ℕ) :
    IsBdd (energy v L m : (Fin n → Plane) → ℝ) :=
  ⟨Limit.measurable_energy hv L m, Limit.exists_energy_le v L m⟩

/-! ### Convexity -/

/-- Jensen's inequality for the exponential function, with weights that may vanish. -/
theorem mul_exp_le_sum {α : Type*} [Fintype α] {w q : α → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hq : ∀ j, 0 ≤ q j) {t s : ℝ} (ht : 0 ≤ t) (h : ∑ j, q j ≤ (∑ j, w j) * s) :
    (∑ j, w j) * Real.exp (-t * s) ≤ ∑ j, w j * Real.exp (-t * (q j / w j)) := by
  have h1 : ∀ j, Real.exp (-t * s) * (w j + t * (w j * s - q j)) ≤
      w j * Real.exp (-t * (q j / w j)) := fun j => by
    rcases (hw j).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul, zero_add, zero_sub, mul_neg]
      have := mul_nonneg (Real.exp_pos (-t * s)).le (mul_nonneg ht (hq j))
      linarith
    · have h2 : Real.exp (-t * (q j / w j)) =
          Real.exp (-t * s) * Real.exp (t * s - t * (q j / w j)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.add_one_le_exp (t * s - t * (q j / w j))
      have h4 : w j + t * (w j * s - q j) = w j * (t * s - t * (q j / w j) + 1) := by
        field_simp
        ring
      rw [h2, h4, mul_left_comm (w j) (Real.exp (-t * s))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hw j)) (Real.exp_pos _).le
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => h1 j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := mul_nonneg ht (sub_nonneg.2 h)
  linarith

theorem boseTrace_nonneg (L : ℝ) {n : ℕ} {U : (Fin n → Plane) → ℝ} (hU : Measurable U)
    {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hU0 : ∀ X, 0 ≤ U X) {t : ℝ} (ht : 0 < t) :
    0 ≤ boseTrace L n U t := by
  unfold boseTrace symTrace
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => integral_nonneg fun X =>
    tsum_nonneg fun u => boundedKernel_nonneg hU hB hU0 ht _ _)

/-- **The comparison** for any cutoff. -/
theorem card_mul_boseTrace_le {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ≥0∞} (hv : Measurable v) (m n : ℕ)
    {k : Plane → ℝ} (hk : IsCut L k) (hkv : ∀ w, v (torusNorm L w) ≠ 0 → k w = 1) {α δ κ : ℝ}
    (hα : ∫ z in cell L, k z ≤ α) (hα2 : 2 * (n * α) ≤ L ^ 2 / 2)
    (hδ : ∫ z in cell L, gradP k z ≤ δ) {M : ℕ} (hM : 0 < M)
    (hκ : (2 * Real.pi / L) ^ 2 * (2 * (M : ℝ) ^ 2) ≤ κ) {t : ℝ} (ht : 0 < t) :
    2 * (M : ℝ) ^ 2 * boseTrace L n (energy v L m) t ≤
      2 * ((n + 1 : ℕ) : ℝ) * Real.exp (t * (κ + (L ^ 2 / 2)⁻¹ * (2 * (n * δ)))) *
        boseTrace L (n + 1) (energy v L m) t := by
  classical
  haveI : Fintype (fixZero n) := Fintype.ofFinite _
  set a := L ^ 2 / 2 with ha
  have ha0 : 0 < a := by positivity
  have hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X := fun X => by
    have := le_holeArea hL hk hα X
    linarith
  set η := κ + a⁻¹ * (2 * (n * δ)) with hη
  obtain ⟨hUm, B, hB⟩ := isBdd_energy hv L m n
  obtain ⟨hUm', B', hB'⟩ := isBdd_energy hv L m (n + 1)
  have hU0' : ∀ Y : Fin (n + 1) → Plane, 0 ≤ energy v L m Y := Limit.energy_nonneg v L m
  set Z' := boseTrace L (n + 1) (energy v L m) t with hZ'
  have hN : (0 : ℝ) < 2 * (M : ℝ) ^ 2 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  rw [← le_div_iff₀' hN]
  unfold boseTrace
  refine symTrace_le_of_forall_family hL ⊤ hUm hB (energy_periodic v L m n)
    (fun π _ X => energy_comp v L m π X) ht fun r φ hφp hφper hφinv hφo => ?_
  have hφt := fun l => (isTame_of_productSum hL (hφp l)).1
  have hφd := fun l => (isTame_of_productSum hL (hφp l)).2
  have hφ1 : ∀ l, ∫ X in cells (Fin n) L, φ l X ^ 2 = 1 := fun l => by
    simpa [sq] using hφo l l
  -- the lower bound for the larger system
  have h1 := sum_exp_energy_le_symTrace hL (fixZero n) hUm' hB' (energy_periodic v L m (n + 1))
    (fun π _ X => energy_comp v L m π X) ht
    (fun p : WaveIndex M × Fin r => trial L k (φ p.2) p.1)
    (fun p => (trial_tame hL hk ha0 hA (hφt p.2) p.1).1)
    (fun p => trial_periodic hL hk (hφper p.2) p.1)
    (fun p => trial_invariant (fun σ X => hφinv p.2 σ (Subgroup.mem_top σ) X) p.1)
    (by positivity : 0 ≤ a⁻¹ * L ^ 2) (integral_sum_trial_sq_le hL hk ha0 hA hφt hφo)
  have h2 : a⁻¹ * L ^ 2 = 2 := by rw [ha]; field_simp
  have h3 := symTrace_fixZero_le L hUm' hB' hU0' ht
  rw [h2] at h1
  have h4 : ∀ l, 2 * (M : ℝ) ^ 2 * Real.exp (-t * (formEnergy L (energy v L m) (φ l) + η)) ≤
      ∑ j : WaveIndex M, (∫ Y in cells (Fin (n + 1)) L, trial L k (φ l) j Y ^ 2) *
        Real.exp (-t * (formEnergy L (energy v L m) (trial L k (φ l) j) /
          ∫ Y in cells (Fin (n + 1)) L, trial L k (φ l) j Y ^ 2)) := by
    intro l
    have h5 := sum_integral_trial_sq (M := M) hL hk ha0 hA (hφt l)
    rw [hφ1 l, mul_one, card_waveIndex] at h5
    have h6 := sum_formEnergy_trial_le hL hk ha0 hA (hφt l) (hφd l) hκ hδ
      (isBdd_energy hv L m (n + 1)) (isBdd_energy hv L m n)
      fun X z => energy_cons_mul hk hkv m X z
    rw [hφ1 l, mul_one, card_waveIndex, ← hη] at h6
    have h7 := mul_exp_le_sum
      (w := fun j : WaveIndex M => ∫ Y in cells (Fin (n + 1)) L, trial L k (φ l) j Y ^ 2)
      (q := fun j : WaveIndex M => formEnergy L (energy v L m) (trial L k (φ l) j))
      (fun j => integral_nonneg fun Y => sq_nonneg _)
      (fun j => integral_nonneg fun Y =>
        add_nonneg (gradSq_nonneg _ _) (mul_nonneg (hU0' Y) (sq_nonneg _)))
      ht.le (s := formEnergy L (energy v L m) (φ l) + η) (by rw [h5]; exact h6)
    rw [h5] at h7
    exact h7
  have h8 : 2 * (M : ℝ) ^ 2 * Real.exp (-t * η) *
      ∑ l, Real.exp (-t * formEnergy L (energy v L m) (φ l)) ≤ 2 * (((n + 1 : ℕ) : ℝ) * Z') := by
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left h3 zero_le_two))
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => le_trans (le_of_eq ?_) (h4 l)
    have e : Real.exp (-t * (formEnergy L (energy v L m) (φ l) + η)) =
        Real.exp (-t * η) * Real.exp (-t * formEnergy L (energy v L m) (φ l)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, mul_assoc]
  rw [le_div_iff₀' hN]
  have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (t * η)).le
  have h10 : Real.exp (t * η) * Real.exp (-t * η) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  calc _ = Real.exp (t * η) * Real.exp (-t * η) * (2 * (M : ℝ) ^ 2 *
        ∑ l, Real.exp (-t * formEnergy L (energy v L m) (φ l))) := by rw [h10, one_mul]
    _ = Real.exp (t * η) * (2 * (M : ℝ) ^ 2 * Real.exp (-t * η) *
        ∑ l, Real.exp (-t * formEnergy L (energy v L m) (φ l))) := by ring
    _ ≤ _ := h9
    _ = _ := by ring

end BoseGas2D.Gas.Insertion
