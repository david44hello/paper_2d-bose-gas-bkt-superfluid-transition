-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsSum

/-!
# Symmetric kernels on the torus as operators

A kernel on the plane that is invariant under simultaneous lattice shifts acts on periodic
functions. The scalar product is the integral over the cell. The operators are symmetric, and the
expectation values of the powers of two satisfy a convexity inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι]

/-- Symmetric kernels with the invariances of the Hamiltonian. -/
structure Good (L : ℝ) (G : Subgroup (Equiv.Perm ι)) (c t : ℝ)
    (K : (ι → Plane) → (ι → Plane) → ℝ) : Prop where
  dom : Dominated c t K
  symm : ∀ X Y, K X Y = K Y X
  shift : ∀ X Y u, K (X + lat L u) (Y + lat L u) = K X Y
  perm : ∀ π ∈ G, ∀ X Y, K (X ∘ π) (Y ∘ π) = K X Y

/-- Bounded measurable functions on the torus. -/
structure Obs (L : ℝ) (f : (ι → Plane) → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ M, 0 ≤ M ∧ ∀ X, |f X| ≤ M
  periodic : ∀ X u, f (X + lat L u) = f X

/-- The action of a kernel on a function. -/
def act (K : (ι → Plane) → (ι → Plane) → ℝ) (f : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  ∫ Y, K X Y * f Y

variable {L c t : ℝ} {K : (ι → Plane) → (ι → Plane) → ℝ} {f g : (ι → Plane) → ℝ}
  {G : Subgroup (Equiv.Perm ι)}

theorem Good.comp_self (h : Good L G c t K) (ht : 0 < t) :
    Good L G (c * c) (t + t) (comp K K) where
  dom := h.dom.comp h.dom ht ht
  symm X Y := by
    unfold comp
    congr 1 with Q
    rw [h.symm X Q, h.symm Q Y, mul_comm]
  shift X Y u := by
    unfold comp
    rw [← integral_add_right_eq_self _ (lat L u)]
    simp_rw [h.shift]
  perm π hπ X Y := by
    unfold comp
    rw [← integral_comp_perm π]
    simp_rw [h.perm π hπ]

theorem integrable_dominated (h : Dominated c t K) (ht : 0 < t) (X : ι → Plane) :
    Integrable fun Y => K X Y :=
  ((integrable_freeKernel ht X).const_mul c).mono' (h.measurable_right X).aestronglyMeasurable
    (ae_of_all _ fun Y => h.le X Y)

theorem Obs.integrableOn (hf : Obs L f) : IntegrableOn f (cells ι L) := by
  obtain ⟨M, _, hM⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable M (ae_of_all _ hM)

omit [Fintype ι] in
theorem Obs.mul (hf : Obs L f) (hg : Obs L g) : Obs L fun X => f X * g X := by
  obtain ⟨M, hM0, hM⟩ := hf.bounded
  obtain ⟨M', hM0', hM'⟩ := hg.bounded
  refine ⟨hf.measurable.mul hg.measurable, ⟨M * M', by positivity, fun X => ?_⟩, fun X u => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hM X) (hM' X) (abs_nonneg _) hM0
  · rw [hf.periodic, hg.periodic]

omit [Fintype ι] in
theorem Obs.sq (hf : Obs L f) : Obs L fun X => f X ^ 2 := by
  simpa only [pow_two] using hf.mul hf

omit [Fintype ι] in
theorem Obs.const_mul (hf : Obs L f) (a : ℝ) : Obs L fun X => a * f X :=
  Obs.mul ⟨measurable_const, ⟨|a|, abs_nonneg a, fun _ => le_rfl⟩, fun _ _ => rfl⟩ hf

omit [Fintype ι] in
theorem Obs.sum {α : Type*} (s : Finset α) {ξ : α → (ι → Plane) → ℝ} (h : ∀ a, Obs L (ξ a)) :
    Obs L fun X => ∑ a ∈ s, ξ a X := by
  choose M hM0 hM using fun a => (h a).bounded
  refine ⟨Finset.measurable_sum _ fun a _ => (h a).measurable, ⟨∑ a ∈ s, M a,
    Finset.sum_nonneg fun a _ => hM0 a, fun X => ?_⟩, fun X u => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hM a X)
  · exact Finset.sum_congr rfl fun a _ => (h a).periodic X u

theorem integrable_act (h : Dominated c t K) (ht : 0 < t) (hf : Obs L f) (X : ι → Plane) :
    Integrable fun Y => K X Y * f Y := by
  obtain ⟨M, _, hM⟩ := hf.bounded
  exact (integrable_dominated h ht X).mul_bdd (c := M) hf.measurable.aestronglyMeasurable
    (ae_of_all _ hM)

theorem Good.obs_act (h : Good L G c t K) (ht : 0 < t) (hf : Obs L f) : Obs L (act K f) := by
  obtain ⟨M, hM0, hM⟩ := hf.bounded
  have hc := h.dom.nonneg ht
  refine ⟨?_, ⟨c * M, by positivity, fun X => ?_⟩, fun X u => ?_⟩
  · exact ((h.dom.measurable.mul (hf.measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right (ν := volume)).measurable
  · have h1 : c * M = ∫ Y, c * M * freeKernel t X Y := by
      rw [integral_const_mul, integral_freeKernel ht, mul_one]
    rw [h1]
    refine norm_integral_le_of_norm_le (f := fun Y => K X Y * f Y)
      ((integrable_freeKernel ht X).const_mul _) (ae_of_all _ fun Y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (c * freeKernel t X Y) * M :=
          mul_le_mul (h.dom.le X Y) (hM Y) (abs_nonneg _)
            (mul_nonneg hc (freeKernel_pos ht X Y).le)
      _ = _ := by ring
  · unfold act
    rw [← integral_add_right_eq_self _ (lat L u)]
    simp_rw [h.shift, hf.periodic]

/-- The action of a composition. -/
theorem act_comp (h : Dominated c t K) (ht : 0 < t) (hf : Obs L f) (X : ι → Plane) :
    act (comp K K) f X = act K (act K f) X := by
  obtain ⟨M, hM0, hM⟩ := hf.bounded
  have hc := h.nonneg ht
  unfold act comp
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap]
  · simp only [mul_assoc]
  have hm : Measurable (Function.uncurry fun Y Q : ι → Plane => K X Q * K Q Y * f Y) :=
    (((h.measurable_right X).comp measurable_snd).mul
      (h.measurable.comp measurable_swap)).mul (hf.measurable.comp measurable_fst)
  have hf1 : Integrable (Function.uncurry fun Q Y : ι → Plane =>
      freeKernel t X Q * freeKernel t Q Y) := by
    have hm1 : Measurable (Function.uncurry fun Q Y : ι → Plane =>
        freeKernel t X Q * freeKernel t Q Y) :=
      (((Dominated.free ht).measurable_right X).comp measurable_fst).mul (measurable_freeKernel t)
    refine (integrable_prod_iff hm1.aestronglyMeasurable).2 ⟨ae_of_all _ fun Q => ?_, ?_⟩
    · exact (integrable_freeKernel ht Q).const_mul (freeKernel t X Q)
    · refine (integrable_freeKernel ht X).congr (ae_of_all _ fun Q => ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs,
        abs_of_pos (freeKernel_pos ht _ _), integral_const_mul, integral_freeKernel ht, mul_one]
  refine ((hf1.swap.const_mul (c * c * M))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  obtain ⟨Y, Q⟩ := p
  simp only [Function.uncurry_apply_pair, Function.comp_apply, Prod.swap_prod_mk]
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ (c * c * (freeKernel t X Q * freeKernel t Q Y)) * M :=
        mul_le_mul (h.mul_le h ht X Q Y) (hM Y) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hc hc)
            (mul_nonneg (freeKernel_pos ht _ _).le (freeKernel_pos ht _ _).le))
    _ = _ := by ring

/-! ### The exchange of the two arguments -/

theorem integral_cell_plane (hL : 0 < L) {F : (ι → Plane) → (ι → Plane) → ℝ}
    (hF : Dominated c t F) (ht : 0 < t) :
    ∫ X in cells ι L, ∫ Y, F X Y =
      ∑' u, ∫ X in cells ι L, ∫ Y in cells ι L, F X (Y + lat L u) := by
  have hc := hF.nonneg ht
  have hmu : ∀ u : ι → Fin 2 → ℤ, Measurable (Function.uncurry fun X Y : ι → Plane =>
      F X (Y + lat L u)) := fun u =>
    hF.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  simp_rw [fun X => (hasSum_unfold hL (integrable_dominated hF ht X)).tsum_eq.symm]
  refine integral_tsum (fun u => ?_) (ne_top_of_le_ne_top (b := ENNReal.ofReal c *
    volume (cells ι L)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_cells_ne_top L)) ?_)
  · exact ((hmu u).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (cells ι L))).aestronglyMeasurable
  calc _ ≤ ∑' u, ∫⁻ X in cells ι L, ∫⁻ Y in cells ι L, ‖F X (Y + lat L u)‖ₑ :=
        ENNReal.tsum_le_tsum fun u => lintegral_mono fun X => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ X in cells ι L, ∑' u, ∫⁻ Y in cells ι L, ‖F X (Y + lat L u)‖ₑ :=
        (lintegral_tsum fun u =>
          ((hmu u).enorm.lintegral_prod_right (ν := volume.restrict (cells ι L))).aemeasurable).symm
    _ = ∫⁻ X in cells ι L, ∫⁻ Y, ‖F X Y‖ₑ := by
        simp_rw [fun X => (lintegral_unfold hL fun Y => ‖F X Y‖ₑ).symm]
    _ ≤ ∫⁻ X in cells ι L, ENNReal.ofReal c := by
        refine lintegral_mono fun X => ?_
        calc _ ≤ ∫⁻ Y, ENNReal.ofReal c * ENNReal.ofReal (freeKernel t X Y) := by
              refine lintegral_mono fun Y => ?_
              rw [← ENNReal.ofReal_mul hc, Real.enorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (hF.le X Y)
          _ = _ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_freeKernel ht, mul_one]
    _ = _ := by rw [setLIntegral_const]

theorem dominated_flip {F : (ι → Plane) → (ι → Plane) → ℝ} (hF : Dominated c t F) :
    Dominated c t fun X Y => F Y X :=
  ⟨hF.measurable.comp measurable_swap, fun X Y => freeKernel_symm t X Y ▸ hF.le Y X⟩

/-- For a function of two arguments that is invariant under simultaneous shifts, either argument can
be restricted to the cell. -/
theorem integral_exchange (hL : 0 < L) {F : (ι → Plane) → (ι → Plane) → ℝ}
    (hF : Dominated c t F) (ht : 0 < t)
    (hs : ∀ X Y u, F (X + lat L u) (Y + lat L u) = F X Y) :
    ∫ X in cells ι L, ∫ Y, F X Y = ∫ X in cells ι L, ∫ Y, F Y X := by
  have hc := hF.nonneg ht
  rw [integral_cell_plane hL hF ht, integral_cell_plane hL (dominated_flip hF) ht,
    ← (Equiv.neg (ι → Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Equiv.neg_apply, integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun X => integral_congr_ae (ae_of_all _ fun Y => ?_))
    simp only
    rw [← hs Y (X + lat L (-u)) u, lat_neg, neg_add_cancel_right]
  · refine Integrable.of_bound (C := c * ((4 * Real.pi * t)⁻¹) ^ Fintype.card ι) ?_ ?_
    · exact (hF.measurable.comp
        (measurable_fst.prodMk (measurable_snd.add_const _))).aestronglyMeasurable
    · exact ae_of_all _ fun p => (hF.le _ _).trans
        (mul_le_mul_of_nonneg_left (freeKernel_le_const ht _ _) hc)

/-- The kernel times functions of both arguments. -/
theorem dominated_mul_mul (h : Dominated c t K) (ht : 0 < t) (hf : Obs L f) (hg : Obs L g) :
    ∃ c', Dominated c' t fun X Y => f X * (K X Y * g Y) := by
  obtain ⟨M, hM0, hM⟩ := hf.bounded
  obtain ⟨M', hM0', hM'⟩ := hg.bounded
  have hc := h.nonneg ht
  refine ⟨M * (c * M'), (hf.measurable.comp measurable_fst).mul
    (h.measurable.mul (hg.measurable.comp measurable_snd)), fun X Y => ?_⟩
  have hp := (freeKernel_pos ht X Y).le
  rw [abs_mul, abs_mul]
  calc _ ≤ M * ((c * freeKernel t X Y) * M') :=
        mul_le_mul (hM X) (mul_le_mul (h.le X Y) (hM' Y) (abs_nonneg _) (by positivity))
          (by positivity) hM0
    _ = _ := by ring

/-- The operators are symmetric. -/
theorem Good.integral_act_comm (h : Good L G c t K) (hL : 0 < L) (ht : 0 < t) (hf : Obs L f)
    (hg : Obs L g) :
    ∫ X in cells ι L, f X * act K g X = ∫ X in cells ι L, act K f X * g X := by
  obtain ⟨c', hc'⟩ := dominated_mul_mul h.dom ht hf hg
  have := integral_exchange hL hc' ht fun X Y u => by
    rw [hf.periodic, hg.periodic, h.shift]
  simp_rw [integral_const_mul] at this
  unfold act
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  simp only
  rw [h.symm Y X]
  ring

/-! ### Cauchy-Schwarz and convexity -/

theorem sq_integral_mul_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g : S → ℝ}
    (hff : Integrable (fun x => f x ^ 2) μ) (hgg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have key : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (s * s) + (2 * ∫ x, f x * g x ∂μ) * s +
      ∫ x, g x ^ 2 ∂μ := fun s => by
    have h1 : ∫ x, (s * f x + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (s * s) +
        (2 * ∫ x, f x * g x ∂μ) * s + ∫ x, g x ^ 2 ∂μ := by
      have h2 : ∀ x, (s * f x + g x) ^ 2 = s * s * f x ^ 2 + 2 * s * (f x * g x) + g x ^ 2 :=
        fun x => by ring
      have i1 : Integrable (fun x => s * s * f x ^ 2 + 2 * s * (f x * g x)) μ :=
        (hff.const_mul _).add (hfg.const_mul _)
      simp_rw [h2]
      rw [integral_add i1 hgg, integral_add (hff.const_mul _) (hfg.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

theorem Obs.cauchy (hf : Obs L f) (hg : Obs L g) :
    (∫ X in cells ι L, f X * g X) ^ 2 ≤
      (∫ X in cells ι L, f X ^ 2) * ∫ X in cells ι L, g X ^ 2 :=
  sq_integral_mul_le hf.sq.integrableOn hg.sq.integrableOn (hf.mul hg).integrableOn

theorem Good.integral_act_comp (h : Good L G c t K) (hL : 0 < L) (ht : 0 < t) (hf : Obs L f) :
    ∫ X in cells ι L, f X * act (comp K K) f X = ∫ X in cells ι L, act K f X ^ 2 := by
  simp_rw [act_comp h.dom ht hf]
  rw [h.integral_act_comm hL ht hf (h.obs_act ht hf)]
  simp_rw [pow_two]

/-- The iterated squares of a kernel. -/
def sq (K : (ι → Plane) → (ι → Plane) → ℝ) : ℕ → (ι → Plane) → (ι → Plane) → ℝ
  | 0 => K
  | k + 1 => comp (sq K k) (sq K k)

theorem Good.sq (h : Good L G c t K) (ht : 0 < t) (k : ℕ) :
    ∃ c' t', 0 < t' ∧ Good L G c' t' (sq K k) := by
  induction k with
  | zero => exact ⟨c, t, ht, h⟩
  | succ k ih =>
    obtain ⟨c', t', ht', h'⟩ := ih
    exact ⟨_, _, add_pos ht' ht', h'.comp_self ht'⟩

/-- Convexity of the expectation values. -/
theorem Good.pow_le (h : Good L G c t K) (hL : 0 < L) (ht : 0 < t) (hf : Obs L f)
    (hN : 0 < ∫ X in cells ι L, f X ^ 2) (k : ℕ) :
    ((∫ X in cells ι L, f X * act K f X) / ∫ X in cells ι L, f X ^ 2) ^ 2 ^ (k + 1) ≤
      (∫ X in cells ι L, f X * act (Peierls.sq K (k + 1)) f X) / ∫ X in cells ι L, f X ^ 2 := by
  set N := ∫ X in cells ι L, f X ^ 2
  have step : ∀ k, ((∫ X in cells ι L, f X * act (Peierls.sq K k) f X) / N) ^ 2 ≤
      (∫ X in cells ι L, f X * act (Peierls.sq K (k + 1)) f X) / N := fun k => by
    obtain ⟨c', t', ht', h'⟩ := h.sq ht k
    have h1 := hf.cauchy (h'.obs_act ht' hf)
    rw [← h'.integral_act_comp hL ht' hf] at h1
    rw [div_pow, div_le_div_iff₀ (by positivity) hN]
    calc _ ≤ (N * ∫ X in cells ι L, f X * act (comp (Peierls.sq K k) (Peierls.sq K k)) f X) * N :=
          mul_le_mul_of_nonneg_right h1 hN.le
      _ = _ := by rw [Peierls.sq]; ring
  induction k with
  | zero => simpa [Peierls.sq] using step 0
  | succ k ih =>
    rw [pow_succ 2 (k + 1), pow_mul]
    refine le_trans ?_ (step (k + 1))
    have h0 : 0 ≤ ((∫ X in cells ι L, f X * act K f X) / N) ^ 2 ^ (k + 1) := by
      rw [pow_succ, pow_mul]
      positivity
    exact pow_le_pow_left₀ h0 ih 2

end BoseGas2D.Gas.Peierls
