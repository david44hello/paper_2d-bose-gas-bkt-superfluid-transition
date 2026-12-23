-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopChainTools

/-!
# The winding of the loop through one marked point
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.LoopChain

variable {S : Type*} [MeasurableSpace S] {W : Type*} (ν : Measure S) (Mu : W → S → S → ℝ≥0∞)
  (b : W → ℝ) (E : S → S → ℝ)

open Classical in
/-- The winding of the loop through the marked point `a`. -/
def loopWind {ι : Type} [Fintype ι] (a : ι) (π : Equiv.Perm ι) (u : ι → W) : ℝ :=
  ∑ l, if π.SameCycle a l then b (u l) else 0

/-- The links with labels, with the squared winding of the marked loop. -/
def windLinks {ι : Type} [Fintype ι] (a : ι) (π : Equiv.Perm ι) (w : ι → S) : ℝ≥0∞ :=
  ∑' u : ι → W, (∏ i, Mu (u i) (w i) (w (π i))) * ENNReal.ofReal (loopWind b a π u ^ 2)

/-- The weight of one permutation with the squared winding of the marked loop. -/
def windWeight (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι) (π : Equiv.Perm ι) : ℝ≥0∞ :=
  ∫⁻ w : ι → S, windLinks Mu b a π w * boltz E w ∂Measure.pi fun _ => ν

variable {ν Mu b E}

/-- By Cauchy-Schwarz the total winding is controlled by the windings of the loops. -/
theorem sq_total_le {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (u : ι → W) :
    (∑ i, b (u i)) ^ 2 ≤ Fintype.card ι * ∑ i, loopWind b i π u ^ 2 := by
  classical
  have h := sq_sum_le_class (fun i j => π.SameCycle i j)
    ⟨fun i => Equiv.Perm.SameCycle.refl _ i, fun h => h.symm, fun h h' => h.trans h'⟩
    fun i => b (u i)
  refine h.trans (le_of_eq ?_)
  unfold loopWind
  congr!

theorem measurable_windLinks [Countable W] (hM : ∀ u, Measurable (Function.uncurry (Mu u)))
    {ι : Type} [Fintype ι] (a : ι) (π : Equiv.Perm ι) :
    Measurable (windLinks Mu b a π : (ι → S) → ℝ≥0∞) := by
  unfold windLinks
  refine Measurable.tsum fun u => Measurable.mul_const ?_ _
  exact Finset.measurable_prod _ fun i _ => measurable_link (hM (u i)) i (π i)

theorem loopWind_relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : ι)
    (π : Equiv.Perm ι) (u : ι → W) :
    loopWind b (e a) (e.permCongr π) (fun j => u (e.symm j)) = loopWind b a π u := by
  classical
  unfold loopWind
  rw [← e.sum_comp]
  simp only [sameCycle_permCongr, Equiv.symm_apply_apply]

omit [MeasurableSpace S] in
theorem windLinks_relabel{ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : ι)
    (π : Equiv.Perm ι) (w : ι → S) :
    windLinks Mu b (e a) (e.permCongr π) (fun j => w (e.symm j)) = windLinks Mu b a π w := by
  unfold windLinks
  rw [← (Equiv.arrowCongr e (Equiv.refl W)).tsum_eq]
  refine tsum_congr fun u => ?_
  have hu : (Equiv.arrowCongr e (Equiv.refl W)) u = fun j => u (e.symm j) := rfl
  rw [hu, loopWind_relabel, ← e.prod_comp]
  simp only [permCongr_apply_apply, Equiv.symm_apply_apply]

theorem windWeight_relabel [SigmaFinite ν] (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (a : ι) (π : Equiv.Perm ι) :
    windWeight ν Mu b E κ (e a) (e.permCongr π) = windWeight ν Mu b E ι a π := by
  unfold windWeight
  rw [lintegral_relabel (fun _ => ν) e]
  refine lintegral_congr fun w => ?_
  rw [boltz_relabel, windLinks_relabel]

/-- Every point contributes the same as the marked point `0`. -/
theorem sum_windWeight_eq [SigmaFinite ν] (n : ℕ) (i : Fin (n + 1)) :
    ∑ π, windWeight ν Mu b E (Fin (n + 1)) i π = ∑ π, windWeight ν Mu b E (Fin (n + 1)) 0 π := by
  rw [← (Equiv.swap 0 i).permCongr.sum_comp]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := windWeight_relabel (ν := ν) (Mu := Mu) (b := b) (E := E) _ _ (Equiv.swap 0 i) 0 π
  rwa [Equiv.swap_apply_left] at h

theorem loopWind_sumCongr (k m : ℕ) (σ : Equiv.Perm (Fin m)) (u : Fin (k + 1) ⊕ Fin m → W) :
    loopWind b (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ) u =
      ∑ i, b (u (Sum.inl i)) := by
  classical
  unfold loopWind
  rw [Fintype.sum_sum_type]
  simp only [sameCycle_inl_inl, sameCycle_finRotate, not_sameCycle_inl_inr, ite_true, ite_false,
    Finset.sum_const_zero, add_zero]

omit [MeasurableSpace S] in
/-- The labels of the marked loop and of the other points are summed separately. -/
theorem windLinks_sumCongr (k m : ℕ) (σ : Equiv.Perm (Fin m)) (w : Fin (k + 1) ⊕ Fin m → S) :
    windLinks Mu b (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ) w =
      (∑' u : Fin (k + 1) → W, (∏ i, Mu (u i) (w (Sum.inl i)) (w (Sum.inl (finRotate (k + 1) i)))) *
        ENNReal.ofReal ((∑ i, b (u i)) ^ 2)) *
      links (fun x y => ∑' v, Mu v x y) σ fun j => w (Sum.inr j) := by
  rw [links, prod_tsum_fin, ← tsum_sum_mul]
  unfold windLinks
  refine tsum_congr fun u => ?_
  rw [loopWind_sumCongr, Fintype.prod_sum_type]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  ring

/-- Without the interaction of the marked loop, the loop factors out. -/
theorem windWeight_le [Countable W] [SigmaFinite ν]
    (hM : ∀ u, Measurable (Function.uncurry (Mu u))) (hE : Measurable (Function.uncurry E))
    (hE0 : ∀ w w', 0 ≤ E w w') (k m : ℕ) (σ : Equiv.Perm (Fin m)) :
    windWeight ν Mu b E (Fin (k + 1) ⊕ Fin m) (Sum.inl 0)
        (Equiv.sumCongr (finRotate (k + 1)) σ) ≤
      loopSecond ν Mu b (k + 1) *
        ∫⁻ w, links (fun x y => ∑' v, Mu v x y) σ w * boltz E w ∂(Measure.pi fun _ => ν) := by
  have hM' : Measurable (Function.uncurry fun x y => ∑' v, Mu v x y) :=
    Measurable.tsum hM
  have hf : Measurable fun w : Fin (k + 1) → S => ∑' u : Fin (k + 1) → W,
      (∏ i, Mu (u i) (w i) (w (finRotate (k + 1) i))) *
        ENNReal.ofReal ((∑ i, b (u i)) ^ 2) :=
    Measurable.tsum fun u => Measurable.mul_const
      (Finset.measurable_prod _ fun i _ => measurable_link (hM (u i)) i _) _
  have h := lintegral_sum_mul (fun _ : Fin (k + 1) ⊕ Fin m => ν) hf
    ((measurable_links hM' σ).mul (measurable_boltz hE))
  refine le_trans (lintegral_mono fun w => ?_) h.le
  rw [windLinks_sumCongr, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (boltz_le_inr hE0 w) _) _

omit [MeasurableSpace S] in
/-- The integrand of the total winding is bounded by the sum over the marked points. -/
theorem total_le_sum_windLinks {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (w : ι → S) :
    ∑' u : ι → W, (∏ i, Mu (u i) (w i) (w (π i))) * ENNReal.ofReal ((∑ i, b (u i)) ^ 2) ≤
      Fintype.card ι * ∑ i, windLinks Mu b i π w := by
  unfold windLinks
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine (ENNReal.ofReal_le_ofReal (sq_total_le π u)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

end BoseGas2D.Gas.LoopChain
