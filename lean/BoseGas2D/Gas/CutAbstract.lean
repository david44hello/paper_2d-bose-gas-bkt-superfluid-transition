-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Kernels that are invariant under a group, and cuts

A countable group acts on a space `E` with measure `μ`. The integrals over `E` are, up to a constant
`c`, integrals over a part of `E` of the sums over the orbits. For kernels that are invariant under the
group we prove a lower bound for a second moment and a lower bound for a symmetrized kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.Cut

/-! ### The mean value minimizes the second moment -/

/-- The mean of `x` with the weights `p`. -/
def weightMean {G : Type*} (p : G → ℝ≥0∞) (x : G → ℝ) : ℝ :=
  (∑' g, p g * ENNReal.ofReal (x g)).toReal / (∑' g, p g).toReal -
    (∑' g, p g * ENNReal.ofReal (-x g)).toReal / (∑' g, p g).toReal

theorem weightMean_real {G : Type*} {a x : G → ℝ} (ha : ∀ g, 0 ≤ a g)
    (hax : Summable fun g => a g * x g) (hs : Summable a) :
    weightMean (fun g => ENNReal.ofReal (a g)) x = (∑' g, a g * x g) / ∑' g, a g := by
  have habs : Summable fun g => a g * |x g| :=
    hax.abs.congr fun g => by rw [abs_mul, abs_of_nonneg (ha g)]
  have hpart : ∀ y : G → ℝ, (∀ g, |y g| = |x g|) →
      (∑' g, ENNReal.ofReal (a g) * ENNReal.ofReal (y g)).toReal = ∑' g, a g * max (y g) 0 ∧
        Summable fun g => a g * max (y g) 0 := by
    intro y hy
    have h0 : ∀ g, 0 ≤ a g * max (y g) 0 := fun g => mul_nonneg (ha g) (le_max_right _ _)
    have hsum : Summable fun g => a g * max (y g) 0 :=
      Summable.of_nonneg_of_le h0 (fun g => mul_le_mul_of_nonneg_left
        (max_le ((le_abs_self _).trans (hy g).le) (abs_nonneg _)) (ha g)) habs
    refine ⟨?_, hsum⟩
    have h1 : ∀ g, ENNReal.ofReal (a g) * ENNReal.ofReal (y g) =
        ENNReal.ofReal (a g * max (y g) 0) := fun g => by
      rw [ENNReal.ofReal_mul (ha g), ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le']
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 hsum, ENNReal.toReal_ofReal (tsum_nonneg h0)]
  obtain ⟨h1, h1s⟩ := hpart x fun _ => rfl
  obtain ⟨h2, h2s⟩ := hpart (fun g => -x g) fun g => abs_neg _
  unfold weightMean
  rw [h1, h2, ← ENNReal.ofReal_tsum_of_nonneg ha hs, ENNReal.toReal_ofReal (tsum_nonneg ha),
    ← sub_div, ← h1s.tsum_sub h2s]
  congr 1
  refine tsum_congr fun g => ?_
  rw [← mul_sub]
  congr 1
  rcases le_total (x g) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- The second moment about the mean is the smallest one. -/
theorem tsum_sq_sub_weightMean_le {G : Type*} (p : G → ℝ≥0∞) (hp : ∑' g, p g ≠ ∞) (x : G → ℝ)
    (e : ℝ) :
    ∑' g, p g * ENNReal.ofReal ((x g - weightMean p x) ^ 2) ≤
      ∑' g, p g * ENNReal.ofReal ((x g + e) ^ 2) := by
  by_cases htop : ∑' g, p g * ENNReal.ofReal ((x g + e) ^ 2) = ∞
  · rw [htop]; exact le_top
  -- everything is real
  obtain ⟨a, ha, hpa⟩ : ∃ a : G → ℝ, (∀ g, 0 ≤ a g) ∧ p = fun g => ENNReal.ofReal (a g) :=
    ⟨fun g => (p g).toReal, fun g => ENNReal.toReal_nonneg, funext fun g =>
      (ENNReal.ofReal_toReal (ENNReal.ne_top_of_tsum_ne_top hp g)).symm⟩
  subst hpa
  have hreal : ∀ y : G → ℝ, (∀ g, 0 ≤ y g) → ∀ g,
      ENNReal.ofReal (a g) * ENNReal.ofReal (y g) = ENNReal.ofReal (a g * y g) := fun y _ g =>
    (ENNReal.ofReal_mul (ha g)).symm
  have hs : Summable a := (ENNReal.summable_toReal hp).congr fun g => ENNReal.toReal_ofReal (ha g)
  have hs2 : Summable fun g => a g * (x g + e) ^ 2 := by
    refine (ENNReal.summable_toReal htop).congr fun g => ?_
    rw [hreal _ (fun g => sq_nonneg (x g + e)) g,
      ENNReal.toReal_ofReal (mul_nonneg (ha g) (sq_nonneg _))]
  have hs1 : Summable fun g => a g * (x g + e) := by
    refine Summable.of_norm_bounded (hs2.add hs) fun g => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha g)]
    have h : |x g + e| ≤ (x g + e) ^ 2 + 1 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|x g + e| - 1), abs_nonneg (x g + e)]
    calc a g * |x g + e| ≤ a g * ((x g + e) ^ 2 + 1) := mul_le_mul_of_nonneg_left h (ha g)
      _ = _ := by ring
  have hax : Summable fun g => a g * x g := by
    refine (hs1.sub (hs.mul_right e)).congr fun g => ?_
    ring
  rw [weightMean_real ha hax hs]
  set S := ∑' g, a g with hS
  rcases (tsum_nonneg ha).eq_or_lt with h0 | h0
  · have hz : ∀ g, a g = 0 := fun g =>
      le_antisymm ((hs.le_tsum g fun k _ => ha k).trans h0.symm.le) (ha g)
    simp [hz]
  set z := (∑' g, a g * x g) / S with hz
  have hzS : ∑' g, a g * x g = z * S := by rw [hz, div_mul_cancel₀ _ h0.ne']
  have hsz : Summable fun g => a g * (x g - z) ^ 2 := by
    refine ((hs2.sub (hs1.mul_left (2 * (e + z)))).add (hs.mul_left ((e + z) ^ 2))).congr
      fun g => ?_
    ring
  have hkey : ∑' g, a g * (x g + e) ^ 2 = ∑' g, a g * (x g - z) ^ 2 + (e + z) ^ 2 * S := by
    have h1 : ∀ g, a g * (x g + e) ^ 2 = a g * (x g - z) ^ 2 +
        (2 * (e + z) * (a g * x g - z * a g) + (e + z) ^ 2 * a g) := fun g => by ring
    have h2 : Summable fun g => a g * x g - z * a g := hax.sub (hs.mul_left z)
    rw [tsum_congr h1, hsz.tsum_add ((h2.mul_left _).add (hs.mul_left _)),
      (h2.mul_left _).tsum_add (hs.mul_left _), tsum_mul_left, tsum_mul_left,
      hax.tsum_sub (hs.mul_left z), tsum_mul_left, hzS]
    ring
  rw [tsum_congr (hreal _ fun g => sq_nonneg (x g - z)),
    tsum_congr (hreal _ fun g => sq_nonneg (x g + e)),
    ← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (ha g) (sq_nonneg _)) hsz,
    ← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (ha g) (sq_nonneg _)) hs2, hkey]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h0.le))

/-! ### Two inequalities for square roots -/

theorem sqrt_mul_le_half_add (a b : ℝ≥0∞) : 2 * (a * b) ^ (1 / 2 : ℝ) ≤ a + b := by
  have h := ENNReal.young_inequality (a ^ (1 / 2 : ℝ)) (b ^ (1 / 2 : ℝ)) Real.HolderConjugate.two_two
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  rw [h2, h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  calc 2 * (a * b) ^ (1 / 2 : ℝ) ≤ 2 * (a / ENNReal.ofReal 2 + b / ENNReal.ofReal 2) := by gcongr
    _ = a + b := by
      rw [ENNReal.ofReal_ofNat, ← ENNReal.add_div, ENNReal.mul_div_cancel two_ne_zero
        ENNReal.ofNat_ne_top]

/-- The Cauchy-Schwarz inequality for sums of square roots. -/
theorem tsum_sqrt_mul_le {G : Type*} (a b : G → ℝ≥0∞) :
    ∑' g, (a g * b g) ^ (1 / 2 : ℝ) ≤ ((∑' g, a g) * ∑' g, b g) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun g => a g ^ (1 / 2 : ℝ)) (fun g => b g ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  refine h.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
  exact mul_le_mul' (ENNReal.sum_le_tsum s) (ENNReal.sum_le_tsum s)

/-! ### Invariant kernels -/

variable {G E : Type*} [Group G] [Countable G] [MeasurableSpace E]

/-- The integrals over `μ` are `c⁻¹` times the integrals over `ν` of the sums over the orbits. -/
structure IsFold (act : G → E → E) (μ ν : Measure E) (c : ℝ≥0∞) : Prop where
  mul : ∀ g k X, act (g * k) X = act g (act k X)
  measurable : ∀ g, Measurable (act g)
  fold : ∀ f : E → ℝ≥0∞, Measurable f → c * ∫⁻ y, f y ∂μ = ∫⁻ Y, ∑' g, f (act g Y) ∂ν
  ne_zero : c ≠ 0
  ne_top : c ≠ ∞

/-- A measurable kernel that is invariant under the group. -/
structure IsInvariantKernel (act : G → E → E) (K : E → E → ℝ≥0∞) : Prop where
  measurable : Measurable (Function.uncurry K)
  inv : ∀ g X Y, K (act g X) (act g Y) = K X Y

variable {act : G → E → E} {μ ν : Measure E} {c : ℝ≥0∞} {K M R : E → E → ℝ≥0∞}

omit [Countable G] in
theorem IsFold.act_one (hF : IsFold act μ ν c) (hK : ∀ X, act 1 X = X) (g : G) (X : E) :
    act g⁻¹ (act g X) = X := by
  rw [← hF.mul, inv_mul_cancel, hK]

omit [Countable G] in
/-- A sum over an orbit does not depend on the starting point. -/
theorem IsFold.tsum_act (hF : IsFold act μ ν c) (f : E → ℝ≥0∞) (k : G) (X : E) :
    ∑' g, f (act g (act k X)) = ∑' g, f (act g X) := by
  rw [← (Equiv.mulRight k).tsum_eq fun g => f (act g X)]
  exact tsum_congr fun g => by rw [Equiv.coe_mulRight, hF.mul]

omit [Countable G] in
/-- Invariance under the group in one argument after the sum over the orbit in the other. -/
theorem IsFold.tsum_left (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (k : G) (X Y : E)
    (φ : G → ℝ≥0∞) : ∑' g, K (act k X) (act g Y) * φ g = ∑' g, K X (act g Y) * φ (k * g) := by
  rw [← (Equiv.mulLeft k).tsum_eq fun g => K (act k X) (act g Y) * φ g]
  exact tsum_congr fun g => by rw [Equiv.coe_mulLeft, hF.mul, hK.inv]

omit [Countable G] in
theorem IsFold.tsum_left' (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (k : G) (X Y : E) :
    ∑' g, K (act k X) (act g Y) = ∑' g, K X (act g Y) := by
  simpa using hF.tsum_left hK k X Y fun _ => 1

omit [Group G] [Countable G] in
theorem IsInvariantKernel.measurable_right (hK : Measurable (Function.uncurry K)) (X : E) :
    Measurable (K X) := hK.comp measurable_prodMk_left

omit [Group G] [Countable G] in
theorem IsInvariantKernel.measurable_left (hK : Measurable (Function.uncurry K)) (Y : E) :
    Measurable fun X => K X Y := hK.comp measurable_prodMk_right

/-! ### The second moment -/

/-- The mean displacement from `A` to the orbit of `y`. -/
def orbitMean (act : G → E → E) (K : E → E → ℝ≥0∞) (ℓ : E → ℝ) (A y : E) : ℝ :=
  weightMean (fun g => K A (act g y)) fun g => ℓ (act g y) - ℓ A

omit [Countable G] in
theorem orbitMean_act (hF : IsFold act μ ν c) (ℓ : E → ℝ) (A y : E) (k : G) :
    orbitMean act K ℓ A (act k y) = orbitMean act K ℓ A y := by
  unfold orbitMean weightMean
  rw [hF.tsum_act (fun z => K A z) k y,
    hF.tsum_act (fun z => K A z * ENNReal.ofReal (ℓ z - ℓ A)) k y,
    hF.tsum_act (fun z => K A z * ENNReal.ofReal (-(ℓ z - ℓ A))) k y]

theorem measurable_orbitMean (hact : ∀ g, Measurable (act g)) (hK : Measurable (Function.uncurry K))
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) : Measurable (Function.uncurry (orbitMean act K ℓ)) := by
  have h1 : ∀ g, Measurable fun p : E × E => K p.1 (act g p.2) := fun g =>
    hK.comp (measurable_fst.prodMk ((hact g).comp measurable_snd))
  have h2 : ∀ g, Measurable fun p : E × E => ℓ (act g p.2) - ℓ p.1 := fun g =>
    (hℓ.comp ((hact g).comp measurable_snd)).sub (hℓ.comp measurable_fst)
  have h3 : Measurable fun p : E × E => ∑' g, K p.1 (act g p.2) := Measurable.ennreal_tsum h1
  have h4 : Measurable fun p : E × E => ∑' g, K p.1 (act g p.2) *
      ENNReal.ofReal (ℓ (act g p.2) - ℓ p.1) :=
    Measurable.ennreal_tsum fun g => (h1 g).mul (h2 g).ennreal_ofReal
  have h5 : Measurable fun p : E × E => ∑' g, K p.1 (act g p.2) *
      ENNReal.ofReal (-(ℓ (act g p.2) - ℓ p.1)) :=
    Measurable.ennreal_tsum fun g => (h1 g).mul (h2 g).neg.ennreal_ofReal
  exact (h4.ennreal_toReal.div h3.ennreal_toReal).sub (h5.ennreal_toReal.div h3.ennreal_toReal)

/-- **Variance.** The two arms are independent when the middle point is known up to the group. -/
theorem variance_le (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K) (hR : IsInvariantKernel act R)
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {ω : G → ℝ} (hω : ∀ g X, ℓ (act g X) = ℓ X + ω g)
    (hfin : ∀ A y, ∑' g, K A (act g y) ≠ ∞) (A : E) :
    ∫⁻ y, K A y * ENNReal.ofReal ((ℓ y - ℓ A - orbitMean act K ℓ A y) ^ 2) *
        ∑' g, R y (act g A) ∂μ ≤
      ∫⁻ y, K A y * ∑' g, R y (act g A) * ENNReal.ofReal (ω g ^ 2) ∂μ := by
  have hωmul : ∀ g k, ω (g * k) = ω g + ω k := fun g k => by
    have h1 := hω (g * k) A
    rw [hF.mul, hω, hω] at h1
    linarith
  have hKA := IsInvariantKernel.measurable_right hK.measurable A
  have hRg : ∀ g, Measurable fun y => R y (act g A) := fun g =>
    IsInvariantKernel.measurable_left hR.measurable _
  have hm : Measurable fun y => orbitMean act K ℓ A y :=
    (measurable_orbitMean hF.measurable hK.measurable hℓ).comp measurable_prodMk_left
  rw [← ENNReal.mul_le_mul_iff_right hF.ne_zero hF.ne_top, hF.fold _ ?_, hF.fold _ ?_]
  · refine lintegral_mono fun Y => ?_
    dsimp only
    set z := orbitMean act K ℓ A Y with hz
    calc ∑' h, K A (act h Y) *
          ENNReal.ofReal ((ℓ (act h Y) - ℓ A - orbitMean act K ℓ A (act h Y)) ^ 2) *
            ∑' g, R (act h Y) (act g A)
        = ∑' g, R Y (act g A) * ∑' h, K A (act h Y) *
            ENNReal.ofReal ((ℓ (act h Y) - ℓ A - z) ^ 2) := by
          simp_rw [orbitMean_act hF, hF.tsum_left' hR]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, mul_comm]
      _ ≤ ∑' g, R Y (act g A) * ∑' h, K A (act h Y) *
            ENNReal.ofReal ((ℓ (act h Y) - ℓ A + (ω g - ℓ Y + ℓ A)) ^ 2) := by
          refine ENNReal.tsum_le_tsum fun g => mul_le_mul_right ?_ _
          exact tsum_sq_sub_weightMean_le _ (hfin A Y) _ _
      _ = ∑' h, K A (act h Y) * ∑' g, R (act h Y) (act g A) * ENNReal.ofReal (ω g ^ 2) := by
          simp_rw [hF.tsum_left hR, ← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun h => tsum_congr fun g => ?_
          rw [hωmul, hω, mul_left_comm]
          congr 4
          ring
  · exact hKA.mul (Measurable.ennreal_tsum fun g => (hRg g).mul_const _)
  · exact (hKA.mul (((hℓ.sub_const _).sub hm).pow_const 2).ennreal_ofReal).mul
      (Measurable.ennreal_tsum hRg)

/-! ### The symmetrized kernel -/

/-- The sum of a function over an orbit. -/
def orbitSum (act : G → E → E) (D : E → ℝ≥0∞) (X : E) : ℝ≥0∞ := ∑' g, D (act g X)

/-- Three pieces of a path from `X` to the orbit of `X'`. -/
def cutSum (act : G → E → E) (μ : Measure E) (K M : E → E → ℝ≥0∞) (X X' : E) : ℝ≥0∞ :=
  ∑' g, ∫⁻ b, ∫⁻ a, K X b * M b a * K a (act g X') ∂μ ∂μ

variable [SigmaFinite μ] [SigmaFinite ν]

omit [Countable G] [SigmaFinite ν] in
theorem measurable_tsum_right [Countable G] (hact : ∀ g, Measurable (act g))
    (hK : Measurable (Function.uncurry K)) :
    Measurable fun p : E × E => ∑' g, K p.1 (act g p.2) :=
  Measurable.ennreal_tsum fun g =>
    hK.comp (measurable_fst.prodMk ((hact g).comp measurable_snd))

/-- Both cuts of the symmetrized kernel in the cell. -/
theorem cutSum_eq (hone : ∀ X, act 1 X = X) (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) (X X' : E) :
    c * (c * cutSum act μ K M X X') = ∫⁻ A, ∫⁻ B, (∑' g, M B (act g A)) *
      ((∑' k, K (act k X) B) * ∑' g, K A (act g X')) ∂ν ∂ν := by
  have hKm := hK.measurable
  have hMm := hM.measurable
  have hKX := IsInvariantKernel.measurable_right hKm X
  have hI : Measurable fun a => ∑' g, K a (act g X') :=
    Measurable.ennreal_tsum fun g => IsInvariantKernel.measurable_left hKm _
  have h2 : Measurable fun p : E × E => K X p.1 * M p.1 p.2 := (hKX.comp measurable_fst).mul hMm
  have h2' : Measurable fun p : E × E => K X p.2 * M p.2 p.1 :=
    h2.comp (measurable_snd.prodMk measurable_fst)
  have hJ : Measurable fun a => ∫⁻ b, K X b * M b a ∂μ := h2'.lintegral_prod_right'
  have h2b : ∀ a, Measurable fun b => K X b * M b a := fun a => h2'.comp measurable_prodMk_left
  have hKJ : ∀ g, Measurable fun a => K a (act g X') * ∫⁻ b, K X b * M b a ∂μ := fun g =>
    (IsInvariantKernel.measurable_left hKm _).mul hJ
  have hIJ : Measurable fun a => (∑' g, K a (act g X')) * ∫⁻ b, K X b * M b a ∂μ := hI.mul hJ
  have hP := measurable_tsum_right hF.measurable hMm
  -- the last cut
  have h1 : cutSum act μ K M X X' =
      ∫⁻ a, (∑' g, K a (act g X')) * ∫⁻ b, K X b * M b a ∂μ ∂μ := by
    unfold cutSum
    have h3 : ∀ g, ∫⁻ b, ∫⁻ a, K X b * M b a * K a (act g X') ∂μ ∂μ =
        ∫⁻ a, K a (act g X') * ∫⁻ b, K X b * M b a ∂μ ∂μ := by
      intro g
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun a => ?_
        rw [lintegral_mul_const _ (h2b a), mul_comm]
      · exact (h2.mul ((IsInvariantKernel.measurable_left hKm _).comp measurable_snd)).aemeasurable
    simp_rw [h3, ← ENNReal.tsum_mul_right]
    rw [lintegral_tsum fun g => (hKJ g).aemeasurable]
  have h4 : c * cutSum act μ K M X X' = ∫⁻ A, (∑' g, K A (act g X')) *
      ∫⁻ b, K X b * ∑' g, M b (act g A) ∂μ ∂ν := by
    rw [h1, hF.fold _ hIJ]
    refine lintegral_congr fun A => ?_
    simp_rw [hF.tsum_left' hK, ENNReal.tsum_mul_left]
    congr 1
    rw [← lintegral_tsum fun g => (h2b (act g A)).aemeasurable]
    simp_rw [ENNReal.tsum_mul_left]
  have hm5 : Measurable fun p : E × E => K X p.2 * ∑' g, M p.2 (act g p.1) :=
    (hKX.comp measurable_snd).mul (hP.comp (measurable_snd.prodMk measurable_fst))
  have hm6 : Measurable fun A => (∑' g, K A (act g X')) *
      ∫⁻ b, K X b * ∑' g, M b (act g A) ∂μ := hI.mul hm5.lintegral_prod_right'
  have hm7 : ∀ A, Measurable fun b => K X b * ∑' g, M b (act g A) := fun A =>
    hm5.comp measurable_prodMk_left
  rw [h4, ← lintegral_const_mul _ hm6]
  refine lintegral_congr fun A => ?_
  rw [mul_left_comm, hF.fold _ (hm7 A), ← lintegral_const_mul]
  · refine lintegral_congr fun B => ?_
    simp_rw [hF.tsum_left' hM, ENNReal.tsum_mul_right]
    have h6 : ∑' k, K X (act k B) = ∑' k, K (act k X) B := by
      rw [← (Equiv.inv G).tsum_eq fun k => K (act k X) B]
      refine tsum_congr fun k => ?_
      rw [Equiv.inv_apply, ← hK.inv k (act k⁻¹ X) B, ← hF.mul, mul_inv_cancel, hone]
    rw [h6]
    ring
  · exact Measurable.ennreal_tsum fun k => (hm7 A).comp (hF.measurable k)

/-- The product of the sums over both arms, sorted by the relative motion of the arms. -/
theorem tsum_mul_tsum_eq (hone : ∀ X, act 1 X = X) (hF : IsFold act μ ν c)
    (hK : IsInvariantKernel act K) (A B X : E) :
    (∑' k, K (act k X) B) * ∑' g, K A (act g X) =
      ∑' k, orbitSum act (fun y => K A y * K y (act k B)) X := by
  unfold orbitSum
  rw [ENNReal.tsum_comm, mul_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun g => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← ((Equiv.inv G).trans (Equiv.mulRight g)).tsum_eq fun k => K (act k X) B]
  refine tsum_congr fun k => ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  rw [hF.mul, ← hK.inv k (act k⁻¹ (act g X)) B, ← hF.mul k, mul_inv_cancel, hone]

theorem measurable_orbitSum_arms (hact : ∀ g, Measurable (act g))
    (hK : Measurable (Function.uncurry K)) (X : E) :
    Measurable fun p : E × E => orbitSum act (fun y => K p.1 y * K y p.2) X :=
  Measurable.ennreal_tsum fun _ =>
    ((IsInvariantKernel.measurable_left hK _).comp measurable_fst).mul
      ((IsInvariantKernel.measurable_right hK _).comp measurable_snd)

/-- **Overlap.** The symmetrized kernel between two points is at least the overlap of the densities
of the middle point. The number `δ` measures how far the kernel is from a symmetric one. -/
theorem overlap_le (hone : ∀ X, act 1 X = X) (hF : IsFold act μ ν c) (hK : IsInvariantKernel act K)
    (hM : IsInvariantKernel act M) {δ : ℝ≥0∞} (hδ : δ ≤ 1) {X X' : E}
    (hsym : δ * cutSum act μ K M X' X ≤ cutSum act μ K M X X') :
    δ * ∫⁻ A, ∫⁻ b, (∑' g, M b (act g A)) *
        (orbitSum act (fun y => K A y * K y b) X *
          orbitSum act (fun y => K A y * K y b) X') ^ (1 / 2 : ℝ) ∂μ ∂ν ≤
      c * cutSum act μ K M X X' := by
  set P : E → E → ℝ≥0∞ := fun B A => ∑' g, M B (act g A) with hPdef
  set O : E → E → ℝ≥0∞ := fun Z B => ∑' k, K (act k Z) B with hOdef
  set I : E → E → ℝ≥0∞ := fun A Z => ∑' g, K A (act g Z) with hIdef
  have hPm : Measurable fun p : E × E => P p.2 p.1 :=
    (measurable_tsum_right hF.measurable hM.measurable).comp (measurable_snd.prodMk measurable_fst)
  have hOm : ∀ Z, Measurable (O Z) := fun Z =>
    Measurable.ennreal_tsum fun k => IsInvariantKernel.measurable_right hK.measurable _
  have hIm : ∀ Z, Measurable fun A => I A Z := fun Z =>
    Measurable.ennreal_tsum fun k => IsInvariantKernel.measurable_left hK.measurable _
  have hPOI : ∀ Z Z', Measurable fun p : E × E => P p.2 p.1 * (O Z p.2 * I p.1 Z') := fun Z Z' =>
    hPm.mul (((hOm Z).comp measurable_snd).mul ((hIm Z').comp measurable_fst))
  have hD : Measurable fun p : E × E => P p.2 p.1 *
      (orbitSum act (fun y => K p.1 y * K y p.2) X *
        orbitSum act (fun y => K p.1 y * K y p.2) X') ^ (1 / 2 : ℝ) :=
    hPm.mul (((measurable_orbitSum_arms hF.measurable hK.measurable X).mul
      (measurable_orbitSum_arms hF.measurable hK.measurable X')).pow_const _)
  -- the integral over `b` as an integral over the cell
  have h1 : ∀ A, c * ∫⁻ b, P b A * (orbitSum act (fun y => K A y * K y b) X *
        orbitSum act (fun y => K A y * K y b) X') ^ (1 / 2 : ℝ) ∂μ ≤
      ∫⁻ B, P B A * ((O X B * I A X') * (O X' B * I A X)) ^ (1 / 2 : ℝ) ∂ν := by
    intro A
    have hDA : Measurable fun b => P b A * (orbitSum act (fun y => K A y * K y b) X *
        orbitSum act (fun y => K A y * K y b) X') ^ (1 / 2 : ℝ) := hD.comp measurable_prodMk_left
    rw [hF.fold _ hDA]
    refine lintegral_mono fun B => ?_
    dsimp only
    have h2 : ∀ k, P (act k B) A = P B A := fun k => hF.tsum_left' hM k B A
    simp_rw [h2, ENNReal.tsum_mul_left]
    refine mul_le_mul_right ((tsum_sqrt_mul_le _ _).trans_eq ?_) _
    rw [← tsum_mul_tsum_eq hone hF hK A B X, ← tsum_mul_tsum_eq hone hF hK A B X']
    congr 1
    simp only [hOdef, hIdef]
    ring
  -- the inequality of the means
  have h3 : ∀ s t : ℝ≥0∞, 2 * (δ * (s * t) ^ (1 / 2 : ℝ)) ≤ s + δ * t := by
    intro s t
    calc 2 * (δ * (s * t) ^ (1 / 2 : ℝ)) = δ * (2 * (s * t) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ δ * (s + t) := mul_le_mul_right (sqrt_mul_le_half_add s t) _
      _ = δ * s + δ * t := mul_add _ _ _
      _ ≤ s + δ * t := by gcongr; exact mul_le_of_le_one_left' hδ
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hF.ne_zero
  have h2c' : 2 * c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hF.ne_top
  rw [← ENNReal.mul_le_mul_iff_right h2c h2c']
  calc 2 * c * (δ * ∫⁻ A, ∫⁻ b, P b A * (orbitSum act (fun y => K A y * K y b) X *
          orbitSum act (fun y => K A y * K y b) X') ^ (1 / 2 : ℝ) ∂μ ∂ν)
      = 2 * δ * ∫⁻ A, c * ∫⁻ b, P b A * (orbitSum act (fun y => K A y * K y b) X *
          orbitSum act (fun y => K A y * K y b) X') ^ (1 / 2 : ℝ) ∂μ ∂ν := by
        rw [lintegral_const_mul _ hD.lintegral_prod_right']
        ring
    _ ≤ 2 * δ * ∫⁻ A, ∫⁻ B, P B A * ((O X B * I A X') * (O X' B * I A X)) ^ (1 / 2 : ℝ) ∂ν ∂ν :=
        mul_le_mul_right (lintegral_mono h1) _
    _ = ∫⁻ A, ∫⁻ B, 2 * δ * (P B A * ((O X B * I A X') * (O X' B * I A X)) ^ (1 / 2 : ℝ)) ∂ν ∂ν := by
        have hm : Measurable fun p : E × E => P p.2 p.1 *
            ((O X p.2 * I p.1 X') * (O X' p.2 * I p.1 X)) ^ (1 / 2 : ℝ) :=
          hPm.mul (((((hOm X).comp measurable_snd).mul ((hIm X').comp measurable_fst)).mul
            (((hOm X').comp measurable_snd).mul ((hIm X).comp measurable_fst))).pow_const _)
        rw [← lintegral_const_mul _ hm.lintegral_prod_right']
        exact lintegral_congr fun A =>
          (lintegral_const_mul _ (hm.comp measurable_prodMk_left)).symm
    _ ≤ ∫⁻ A, ∫⁻ B, (P B A * (O X B * I A X') + δ * (P B A * (O X' B * I A X))) ∂ν ∂ν := by
        refine lintegral_mono fun A => lintegral_mono fun B => ?_
        dsimp only
        calc _ = P B A * (2 * (δ * ((O X B * I A X') * (O X' B * I A X)) ^ (1 / 2 : ℝ))) := by ring
          _ ≤ P B A * (O X B * I A X' + δ * (O X' B * I A X)) := mul_le_mul_right (h3 _ _) _
          _ = _ := by ring
    _ = c * (c * cutSum act μ K M X X') + δ * (c * (c * cutSum act μ K M X' X)) := by
        rw [cutSum_eq hone hF hK hM, cutSum_eq hone hF hK hM,
          ← lintegral_const_mul _ (hPOI X' X).lintegral_prod_right',
          ← lintegral_add_left (hPOI X X').lintegral_prod_right']
        refine lintegral_congr fun A => ?_
        have h5 := lintegral_const_mul (μ := ν) δ ((hPOI X' X).comp (measurable_prodMk_left (x := A)))
        have h6 := lintegral_add_left (μ := ν) ((hPOI X X').comp (measurable_prodMk_left (x := A)))
          fun B => δ * (P B A * (O X' B * I A X))
        exact h6.trans (congrArg _ h5)
    _ = c * (c * cutSum act μ K M X X') + c * (c * (δ * cutSum act μ K M X' X)) := by ring
    _ ≤ c * (c * cutSum act μ K M X X') + c * (c * cutSum act μ K M X X') := by gcongr
    _ = 2 * c * (c * cutSum act μ K M X X') := by ring

end BoseGas2D.Gas.Cut
