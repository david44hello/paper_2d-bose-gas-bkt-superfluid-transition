-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsKernel

/-!
# The Bessel bound for the square of a kernel

For functions with the Bessel bound `b` and the symmetry `G` the sum of the expectation values of
the square of a kernel is at most `b` times its trace over the functions with the symmetry `G`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι] {L c t : ℝ} {K : (ι → Plane) → (ι → Plane) → ℝ}

/-- The kernel summed over the lattice translates of the second argument. -/
def per (L : ℝ) (K : (ι → Plane) → (ι → Plane) → ℝ) (X Y : ι → Plane) : ℝ :=
  ∑' u, K X (Y + lat L u)

/-- The trace over the functions with the symmetry `G`. -/
def tr (L : ℝ) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    (K : (ι → Plane) → (ι → Plane) → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ π : G, ∫ X in cells ι L, per L K X (X ∘ (π : Equiv.Perm ι))

theorem summable_per (hK : Dominated c t K) (hL : 0 < L) (ht : 0 < t) (X Y : ι → Plane) :
    Summable fun u => K X (Y + lat L u) := by
  obtain ⟨M, _, hM⟩ := exists_lattice_bound (ι := ι) hL ht
  exact ((hM X Y).1.mul_left c).of_norm_bounded fun u => hK.le X _

theorem exists_per_bound (hL : 0 < L) (ht : 0 < t) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ {c : ℝ} {K : (ι → Plane) → (ι → Plane) → ℝ}, Dominated c t K →
      ∀ X Y, |per L K X Y| ≤ c * M := by
  obtain ⟨M, hM0, hM⟩ := exists_lattice_bound (ι := ι) hL ht
  refine ⟨M, hM0, fun {c K} hK X Y => ?_⟩
  have h := tsum_of_norm_bounded (f := fun u => K X (Y + lat L u)) ((hM X Y).1.mul_left c).hasSum
    fun u => hK.le X (Y + lat L u)
  rw [tsum_mul_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hM X Y).2 (hK.nonneg ht))

theorem measurable_per (hK : Dominated c t K) (hL : 0 < L) (ht : 0 < t) :
    Measurable (Function.uncurry (per L K)) :=
  measurable_tsum_real (F := fun u (p : (ι → Plane) × (ι → Plane)) => K p.1 (p.2 + lat L u))
    (fun _ => hK.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
    fun p => summable_per hK hL ht p.1 p.2

omit [Fintype ι] in
theorem measurable_comp_perm (π : Equiv.Perm ι) : Measurable fun X : ι → Plane => X ∘ π :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (π i)

theorem integrableOn_per_diag (hK : Dominated c t K) (hL : 0 < L) (ht : 0 < t)
    (π : Equiv.Perm ι) : IntegrableOn (fun X => per L K X (X ∘ π)) (cells ι L) := by
  obtain ⟨M, _, hM⟩ := exists_per_bound (ι := ι) hL ht
  exact Integrable.of_bound ((measurable_per hK hL ht).comp
    (measurable_id.prodMk (measurable_comp_perm π))).aestronglyMeasurable (c * M)
    (ae_of_all _ fun X => hM hK X _)

omit [Fintype ι] in
theorem per_add (K : (ι → Plane) → (ι → Plane) → ℝ) (X Y : ι → Plane) (v : ι → Fin 2 → ℤ) :
    per L K X (Y + lat L v) = per L K X Y := by
  unfold per
  rw [← (Equiv.addLeft v).tsum_eq fun u => K X (Y + lat L u)]
  refine tsum_congr fun u => ?_
  rw [Equiv.coe_addLeft, lat_add, add_assoc]

/-- The permutation of the lattice vectors. -/
def permU (π : Equiv.Perm ι) : (ι → Fin 2 → ℤ) ≃ (ι → Fin 2 → ℤ) :=
  Equiv.arrowCongr π.symm (Equiv.refl _)

omit [Fintype ι] in
theorem permU_apply (π : Equiv.Perm ι) (u : ι → Fin 2 → ℤ) : permU π u = u ∘ π := by
  funext i
  simp [permU]

omit [Fintype ι] in
theorem add_lat_comp (X : ι → Plane) (u : ι → Fin 2 → ℤ) (π : Equiv.Perm ι) :
    (X + lat L u) ∘ π = X ∘ π + lat L (permU π u) := by
  rw [permU_apply]; rfl

omit [Fintype ι] in
/-- The sum over the translates before and after a permutation. -/
theorem per_comp_perm (K : (ι → Plane) → (ι → Plane) → ℝ) (X Y : ι → Plane) (π : Equiv.Perm ι) :
    per L K X (Y ∘ π) = ∑' u, K X ((Y + lat L u) ∘ π) := by
  unfold per
  rw [← (permU π).tsum_eq]
  exact tsum_congr fun u => by rw [add_lat_comp]

variable {G : Subgroup (Equiv.Perm ι)} [Fintype G]

/-- The kernel averaged over the group, on the torus. -/
def avg (L : ℝ) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    (K : (ι → Plane) → (ι → Plane) → ℝ) (X Y : ι → Plane) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ π : G, per L K X (Y ∘ (π : Equiv.Perm ι))

theorem obs_avg (hK : Dominated c t K) (hL : 0 < L) (ht : 0 < t) (X : ι → Plane) :
    Obs L (avg L G K X) := by
  refine (Obs.sum Finset.univ fun π : G => ?_).const_mul _
  obtain ⟨M, hM0, hM⟩ := exists_per_bound (ι := ι) hL ht
  have hc := hK.nonneg ht
  refine ⟨(measurable_per hK hL ht).comp (measurable_const.prodMk (measurable_comp_perm _)),
    ⟨c * M, by positivity, fun Y => hM hK X _⟩, fun Y u => ?_⟩
  rw [add_lat_comp, per_add]

omit [Fintype ι] in
theorem avg_comp_perm (X Y : ι → Plane) {σ : Equiv.Perm ι} (hσ : σ ∈ G) :
    avg L G K X (Y ∘ σ) = avg L G K X Y := by
  unfold avg
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft (⟨σ, hσ⟩ : G))
    fun π : G => per L K X (Y ∘ (π : Equiv.Perm ι))]
  rfl

omit [Fintype ι] in
theorem card_inv_mul_sum_const (a : ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ _π : G, a = a := by
  have : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- On functions with the symmetry `G` the averaged kernel acts like the kernel itself. -/
theorem integral_avg_mul (hK : Dominated c t K) (hL : 0 < L) (ht : 0 < t) {ψ : (ι → Plane) → ℝ}
    (hψ : Obs L ψ) (hψG : ∀ π ∈ G, ∀ X, ψ (X ∘ π) = ψ X) (X : ι → Plane) :
    ∫ Y in cells ι L, avg L G K X Y * ψ Y = act K ψ X := by
  have hterm : ∀ π : G, ∫ Y in cells ι L, per L K X (Y ∘ (π : Equiv.Perm ι)) * ψ Y =
      act K ψ X := fun π => by
    have hF := integrable_act hK ht hψ X
    have h1 := integral_tsum_unfold hL (integrable_comp_perm (π : Equiv.Perm ι) hF)
    rw [integral_comp_perm (π : Equiv.Perm ι) fun Y => K X Y * ψ Y] at h1
    unfold act
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun Y => ?_)
    simp only
    rw [per_comp_perm, ← tsum_mul_right]
    refine tsum_congr fun u => ?_
    rw [hψG _ π.2, hψ.periodic]
  have hobs : ∀ π : G, Obs L fun Y => per L K X (Y ∘ (π : Equiv.Perm ι)) := fun π => by
    obtain ⟨M, hM0, hM⟩ := exists_per_bound (ι := ι) hL ht
    have hc := hK.nonneg ht
    refine ⟨(measurable_per hK hL ht).comp (measurable_const.prodMk (measurable_comp_perm _)),
      ⟨c * M, by positivity, fun Y => hM hK X _⟩, fun Y u => ?_⟩
    rw [add_lat_comp, per_add]
  unfold avg
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ fun π _ => ((hobs π).mul hψ).integrableOn]
  simp_rw [hterm]
  exact card_inv_mul_sum_const _

omit [Fintype G] in
/-- The kernel applied to its own translates. -/
theorem Good.integral_mul_per (h : Good L G c t K) (hL : 0 < L) (ht : 0 < t) (X : ι → Plane)
    {π : Equiv.Perm ι} (hπ : π ∈ G) :
    ∫ Y, K X Y * per L K X (Y ∘ π) = per L (comp K K) X (X ∘ (π⁻¹ : Equiv.Perm ι)) := by
  have hc := h.dom.nonneg ht
  set Z : (ι → Fin 2 → ℤ) → ι → Plane := fun u => (X + lat L (-u)) ∘ (π⁻¹ : Equiv.Perm ι)
  have hZ : ∀ u Y, K X (Y ∘ π + lat L u) = K Y (Z u) := fun u Y => by
    have h1 : Z u ∘ π = X + lat L (-u) := by
      funext i
      simp [Z]
    rw [h.symm Y, ← h.perm π hπ (Z u) Y, h1, ← h.shift (X + lat L (-u)) (Y ∘ π) u, lat_neg,
      neg_add_cancel_right]
  have hsum : Summable fun u => freeKernel (t + t) X (Z u) := by
    obtain ⟨M, _, hM⟩ := exists_lattice_bound (ι := ι) hL (add_pos ht ht)
    have h1 := (hM X (X ∘ (π⁻¹ : Equiv.Perm ι))).1
    refine (((Equiv.neg _).trans (permU π⁻¹)).summable_iff.2 h1).congr fun u => ?_
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Z]
    rw [add_lat_comp]
  have hint : ∀ u, Integrable fun Y => K X Y * K Y (Z u) := fun u =>
    h.dom.integrable h.dom ht ht X (Z u)
  have key := hasSum_integral_of_summable_integral_norm hint (by
    refine (hsum.mul_left (c * c)).of_nonneg_of_le
      (fun u => integral_nonneg fun Y => norm_nonneg _) fun u => ?_
    rw [← integral_freeKernel_mul ht ht, ← integral_const_mul]
    exact integral_mono (hint u).norm ((integrable_freeKernel_mul ht ht X (Z u)).const_mul _)
      fun Y => h.dom.mul_le h.dom ht X Y (Z u))
  unfold per
  simp_rw [← tsum_mul_left, hZ]
  rw [← key.tsum_eq, ← ((Equiv.neg _).trans (permU π⁻¹)).tsum_eq
    fun u => comp K K X (X ∘ (π⁻¹ : Equiv.Perm ι) + lat L u)]
  refine tsum_congr fun u => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply]
  rw [← add_lat_comp]
  rfl

/-- The square integral of the averaged kernel. -/
theorem Good.integral_avg_sq (h : Good L G c t K) (hL : 0 < L) (ht : 0 < t) (X : ι → Plane) :
    ∫ Y in cells ι L, avg L G K X Y ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ π : G, per L (comp K K) X (X ∘ (π : Equiv.Perm ι)) := by
  simp_rw [pow_two]
  rw [integral_avg_mul h.dom hL ht (obs_avg h.dom hL ht X) fun π hπ Y => avg_comp_perm X Y hπ]
  have hi : ∀ π : G, Integrable fun Y => K X Y * per L K X (Y ∘ (π : Equiv.Perm ι)) := fun π => by
    obtain ⟨M, _, hM⟩ := exists_per_bound (ι := ι) hL ht
    exact (integrable_dominated h.dom ht X).mul_bdd (c := c * M)
      ((measurable_per h.dom hL ht).comp
        (measurable_const.prodMk (measurable_comp_perm _))).aestronglyMeasurable
      (ae_of_all _ fun Y => hM h.dom X _)
  unfold act avg
  simp_rw [mul_left_comm _ (Fintype.card G : ℝ)⁻¹, Finset.mul_sum]
  rw [integral_finsetSum _ fun π _ => (hi π).const_mul _]
  simp_rw [integral_const_mul]
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Equiv.inv_apply, h.integral_mul_per hL ht X (π⁻¹).2, InvMemClass.coe_inv, inv_inv]

/-! ### The Bessel bound -/

omit [Fintype G] in
/-- The dual form of the Bessel bound. -/
theorem bessel_dual {α : Type*} [Fintype α] {ξ : α → (ι → Plane) → ℝ} (hξ : ∀ a, Obs L (ξ a))
    {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2)
    {g : (ι → Plane) → ℝ} (hg : Obs L g) :
    ∑ a, (∫ X in cells ι L, g X * ξ a X) ^ 2 ≤ b * ∫ X in cells ι L, g X ^ 2 := by
  set d : α → ℝ := fun a => ∫ X in cells ι L, g X * ξ a X
  have hg0 : 0 ≤ ∫ X in cells ι L, g X ^ 2 := integral_nonneg fun X => sq_nonneg _
  have hψ : Obs L fun X => ∑ a, d a * ξ a X := Obs.sum _ fun a => (hξ a).const_mul (d a)
  have h1 : ∫ X in cells ι L, g X * ∑ a, d a * ξ a X = ∑ a, d a ^ 2 := by
    simp_rw [Finset.mul_sum, mul_left_comm (g _)]
    rw [integral_finsetSum _ fun a _ => ((hg.mul (hξ a)).const_mul (d a)).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, pow_two]
  have h2 := hg.cauchy hψ
  rw [h1] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (hb d) hg0)
  rcases (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (d a)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 : (∑ a, d a ^ 2) * ∑ a, d a ^ 2 ≤
        (b * ∫ X in cells ι L, g X ^ 2) * ∑ a, d a ^ 2 := by
      calc _ = (∑ a, d a ^ 2) ^ 2 := (pow_two _).symm
        _ ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 h0

/-- **The Bessel bound for the square of a kernel.** -/
theorem Good.sum_le_tr (h : Good L G c t K) (hL : 0 < L) (ht : 0 < t) {α : Type*} [Fintype α]
    {ξ : α → (ι → Plane) → ℝ} (hξ : ∀ a, Obs L (ξ a))
    (hξG : ∀ a, ∀ π ∈ G, ∀ X, ξ a (X ∘ π) = ξ a X) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2) :
    ∑ a, ∫ X in cells ι L, ξ a X * act (comp K K) (ξ a) X ≤ b * tr L G (comp K K) := by
  have hdiag := fun π : G => integrableOn_per_diag (h.dom.comp h.dom ht ht) hL (add_pos ht ht)
    (π : Equiv.Perm ι)
  simp_rw [fun a => h.integral_act_comp hL ht (hξ a)]
  rw [← integral_finsetSum _ fun a _ => (h.obs_act ht (hξ a)).sq.integrableOn, tr,
    ← integral_finsetSum _ fun π _ => hdiag π, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun a _ => (h.obs_act ht (hξ a)).sq.integrableOn)
    (((integrable_finsetSum _ fun π _ => hdiag π).const_mul _).const_mul _) fun X => ?_
  simp only
  rw [← h.integral_avg_sq hL ht X]
  refine le_trans (le_of_eq ?_) (bessel_dual hξ hb0 hb (obs_avg h.dom hL ht X))
  exact Finset.sum_congr rfl fun a _ => by rw [integral_avg_mul h.dom hL ht (hξ a) (hξG a)]

end BoseGas2D.Gas.Peierls
