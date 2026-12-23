-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsChain
public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.GridLaw

/-!
# Paths that are tested during a part of the time

The weights between two times before and after the test are at most one, so the path between these times
may be replaced by a free one.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

/-- Free steps in the plane. -/
def heatS (h : ℝ) (_ : ℕ) (q q' : Plane) : ℝ≥0∞ := ENNReal.ofReal (heat h (q' - q))

/-- Free steps on the torus. -/
def pheatS (L h : ℝ) (_ : ℕ) (q q' : Plane) : ℝ≥0∞ := pheat L h (q' - q)

theorem measurable_heatS (h : ℝ) (k : ℕ) : Measurable (Function.uncurry (heatS h k)) := by
  unfold heatS Function.uncurry
  fun_prop

theorem measurable_pheatS (L h : ℝ) (k : ℕ) : Measurable (Function.uncurry (pheatS L h k)) := by
  unfold pheatS Function.uncurry
  exact (measurable_pheat L h).comp (measurable_snd.sub measurable_fst)

theorem lastP_eq {Y : Type*} (x : Y) {R : ℕ} (Q : Fin R → Y) (R' : ℕ) (hR : R' + 1 = R) :
    lastP x Q = Q ⟨R', by omega⟩ := by
  subst hR
  unfold lastP
  rw [← Fin.succ_last, Fin.cons_succ]
  rfl

/-- The integral over the tested part of the path, with a free time `σ₁` before it. -/
def core (h σ₁ : ℝ) (r₀ : ℕ) (f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞) (S : Plane → ℝ≥0∞) (q : Plane) :
    ℝ≥0∞ :=
  ∫⁻ w : Fin (r₀ + 1) → Plane, ENNReal.ofReal (heat σ₁ (w 0 - q)) *
    ((∏ k : Fin r₀, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀)))

section Core

variable {h : ℝ} {r₀ : ℕ} {f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞} {S : Plane → ℝ≥0∞}

theorem measurable_coreRest (h : ℝ) (hf : Measurable f) (hS : Measurable S) :
    Measurable fun w : Fin (r₀ + 1) → Plane =>
      (∏ k : Fin r₀, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀)) :=
  ((Finset.measurable_fun_prod _ fun k _ => by fun_prop).mul hf).mul
    (hS.comp (measurable_pi_apply _))

theorem measurable_core (h σ₁ : ℝ) (hf : Measurable f) (hS : Measurable S) :
    Measurable (core h σ₁ r₀ f S) := by
  refine Measurable.lintegral_prod_right' (f := fun p : Plane × (Fin (r₀ + 1) → Plane) =>
    ENNReal.ofReal (heat σ₁ (p.2 0 - p.1)) * ((∏ k : Fin r₀,
      ENNReal.ofReal (heat h (p.2 k.succ - p.2 k.castSucc))) * f p.2 * S (p.2 (Fin.last r₀)))) ?_
  exact Measurable.mul (by fun_prop) ((measurable_coreRest h hf hS).comp measurable_snd)

/-- Free steps before the test. -/
theorem back_core_le (hh : 0 < h) (hf : Measurable f) (hS : Measurable S) {Φ : ℕ → Plane → ℝ≥0∞}
    (hΦ1 : ∀ k x, Φ k x ≤ 1) (t k : ℕ) (q : Plane) :
    back volume (heatS h) Φ (core h h r₀ f S) t k q ≤ core h ((t + 1) * h) r₀ f S q := by
  induction t generalizing k q with
  | zero => simp [back]
  | succ t ih =>
    have ht : 0 < ((t : ℝ) + 1) * h := by positivity
    have hR := measurable_coreRest h hf hS
    calc back volume (heatS h) Φ (core h h r₀ f S) (t + 1) k q
        ≤ ∫⁻ q', ENNReal.ofReal (heat h (q' - q)) * core h ((t + 1) * h) r₀ f S q' := by
          refine lintegral_mono fun q' => mul_le_mul_right ?_ _
          calc _ ≤ 1 * _ := mul_le_mul' (hΦ1 _ _) (ih _ _)
            _ = _ := one_mul _
      _ = ∫⁻ q', ∫⁻ w : Fin (r₀ + 1) → Plane, ENNReal.ofReal (heat h (q' - q)) *
            (ENNReal.ofReal (heat ((t + 1) * h) (w 0 - q')) * ((∏ k : Fin r₀,
              ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀)))) := by
          refine lintegral_congr fun q' => ?_
          have hm : Measurable fun w : Fin (r₀ + 1) → Plane =>
              ENNReal.ofReal (heat ((t + 1) * h) (w 0 - q')) * ((∏ k : Fin r₀,
                ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀))) :=
            Measurable.mul (by fun_prop) hR
          rw [core, lintegral_const_mul _ hm]
      _ = ∫⁻ w : Fin (r₀ + 1) → Plane, ∫⁻ q', ENNReal.ofReal (heat h (q' - q)) *
            (ENNReal.ofReal (heat ((t + 1) * h) (w 0 - q')) * ((∏ k : Fin r₀,
              ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀)))) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (hR.comp measurable_snd))
      _ = _ := by
          refine lintegral_congr fun w => ?_
          simp_rw [← mul_assoc]
          have hm : Measurable fun q' : Plane => ENNReal.ofReal (heat h (q' - q)) *
              ENNReal.ofReal (heat ((t + 1) * h) (w 0 - q')) := by fun_prop
          simp_rw [mul_assoc (_ * _)]
          rw [lintegral_mul_const _ hm, Unfold.lintegral_heat_mul_heat hh ht,
            show h + ((t : ℝ) + 1) * h = (((t + 1 : ℕ) : ℝ) + 1) * h by push_cast; ring]
          ring

/-- Free steps after the test. -/
theorem back_le_free (hh : 0 < h) {Φ : ℕ → Plane → ℝ≥0∞} (hΦ : ∀ k, Measurable (Φ k))
    (hΦ1 : ∀ k x, Φ k x ≤ 1) {Θ : Plane → ℝ≥0∞} (hΘ : Measurable Θ) (t k : ℕ) (z : Plane) :
    back volume (heatS h) Φ Θ (t + 1) k z ≤
      ∫⁻ x', ENNReal.ofReal (heat ((t + 1) * h) (x' - z)) * (Φ (k + t + 1) x' * Θ x') := by
  induction t generalizing k z with
  | zero => simp [back, heatS]
  | succ t ih =>
    have ht : 0 < ((t : ℝ) + 1) * h := by positivity
    have hF : Measurable fun x' => Φ (k + (t + 1) + 1) x' * Θ x' := (hΦ _).mul hΘ
    calc back volume (heatS h) Φ Θ (t + 1 + 1) k z
        ≤ ∫⁻ q', ENNReal.ofReal (heat h (q' - z)) * ∫⁻ x',
            ENNReal.ofReal (heat ((t + 1) * h) (x' - q')) * (Φ (k + (t + 1) + 1) x' * Θ x') := by
          refine lintegral_mono fun q' => mul_le_mul_right ?_ _
          calc _ ≤ 1 * _ := mul_le_mul' (hΦ1 _ _) (ih (k + 1) q')
            _ = _ := by rw [one_mul, show k + 1 + t + 1 = k + (t + 1) + 1 by ring]
      _ = ∫⁻ q', ∫⁻ x', ENNReal.ofReal (heat h (q' - z)) *
            (ENNReal.ofReal (heat ((t + 1) * h) (x' - q')) * (Φ (k + (t + 1) + 1) x' * Θ x')) := by
          refine lintegral_congr fun q' => ?_
          have hm : Measurable fun x' : Plane => ENNReal.ofReal (heat ((t + 1) * h) (x' - q')) *
              (Φ (k + (t + 1) + 1) x' * Θ x') := Measurable.mul (by fun_prop) hF
          rw [lintegral_const_mul _ hm]
      _ = ∫⁻ x', ∫⁻ q', ENNReal.ofReal (heat h (q' - z)) *
            (ENNReal.ofReal (heat ((t + 1) * h) (x' - q')) * (Φ (k + (t + 1) + 1) x' * Θ x')) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (hF.comp measurable_snd))
      _ = _ := by
          refine lintegral_congr fun x' => ?_
          have hm : Measurable fun q' : Plane => ENNReal.ofReal (heat h (q' - z)) *
              ENNReal.ofReal (heat ((t + 1) * h) (x' - q')) := by fun_prop
          simp_rw [← mul_assoc]
          simp_rw [mul_assoc (_ * _)]
          rw [lintegral_mul_const _ hm, Unfold.lintegral_heat_mul_heat hh ht,
            show h + ((t : ℝ) + 1) * h = (((t + 1 : ℕ) : ℝ) + 1) * h by push_cast; ring]
          ring

/-- The tested part and the free time after it are the integral over bridges. -/
theorem core_le_bridge (h σ₁ σ₂ : ℝ) (hf : Measurable f) {F : Plane → ℝ≥0∞} (hF : Measurable F)
    (hSF : ∀ z, S z ≤ ∫⁻ x', ENNReal.ofReal (heat σ₂ (x' - z)) * F x') (q : Plane) :
    core h σ₁ r₀ f S q ≤ ∫⁻ x', bridgeIntegral h σ₁ σ₂ r₀ f q x' * F x' := by
  have hP : Measurable fun w : Fin (r₀ + 1) → Plane =>
      ∏ k : Fin r₀, ENNReal.ofReal (heat h (w k.succ - w k.castSucc)) :=
    Finset.measurable_fun_prod _ fun k _ => by fun_prop
  have hint : Measurable fun p : (Fin (r₀ + 1) → Plane) × Plane =>
      ENNReal.ofReal (heat σ₁ (p.1 0 - q)) *
        (∏ k : Fin r₀, ENNReal.ofReal (heat h (p.1 k.succ - p.1 k.castSucc))) *
          ENNReal.ofReal (heat σ₂ (p.2 - p.1 (Fin.last r₀))) * f p.1 * F p.2 := by
    refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_) ?_
    · fun_prop
    · exact hP.comp measurable_fst
    · fun_prop
    · exact hf.comp measurable_fst
    · exact hF.comp measurable_snd
  calc core h σ₁ r₀ f S q
      ≤ ∫⁻ w : Fin (r₀ + 1) → Plane, ∫⁻ x', ENNReal.ofReal (heat σ₁ (w 0 - q)) *
        (∏ k : Fin r₀, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
          ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r₀))) * f w * F x' := by
        refine lintegral_mono fun w => ?_
        have hm : Measurable fun x' : Plane =>
            ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r₀))) * F x' := Measurable.mul (by fun_prop) hF
        calc _ ≤ ENNReal.ofReal (heat σ₁ (w 0 - q)) * ((∏ k : Fin r₀,
              ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w *
                ∫⁻ x', ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r₀))) * F x') :=
              mul_le_mul_right (mul_le_mul_right (hSF _) _) _
          _ = _ := by
              rw [← mul_assoc, ← lintegral_const_mul _ hm]
              exact lintegral_congr fun x' => by ring
    _ = _ := by
        rw [lintegral_lintegral_swap hint.aemeasurable]
        refine lintegral_congr fun x' => ?_
        have hm : Measurable fun w : Fin (r₀ + 1) → Plane => ENNReal.ofReal (heat σ₁ (w 0 - q)) *
            (∏ k : Fin r₀, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
              ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r₀))) * f w := by
          refine Measurable.mul (Measurable.mul (Measurable.mul ?_ hP) ?_) hf <;> fun_prop
        rw [bridgeIntegral, lintegral_mul_const _ hm]

theorem pathW_mul_le (h : ℝ) {Φ : ℕ → Plane → ℝ≥0∞} (hΦ1 : ∀ k x, Φ k x ≤ 1) (k : ℕ) (q : Plane)
    (w : Fin (r₀ + 1) → Plane) : pathW (heatS h) Φ k q w * f w * S (lastP q w) ≤
      ENNReal.ofReal (heat h (w 0 - q)) * ((∏ k : Fin r₀,
        ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀))) := by
  have h1 : lastP q w = w (Fin.last r₀) := by
    unfold lastP
    rw [← Fin.succ_last, Fin.cons_succ]
  have h2 : pathW (heatS h) Φ k q w ≤ ENNReal.ofReal (heat h (w 0 - q)) *
      ∏ k : Fin r₀, ENNReal.ofReal (heat h (w k.succ - w k.castSucc)) := by
    calc pathW (heatS h) Φ k q w ≤ ∏ i : Fin (r₀ + 1), ENNReal.ofReal
          (heat h (w i - (Fin.cons q w : Fin (r₀ + 1 + 1) → Plane) i.castSucc)) := by
          refine Finset.prod_le_prod fun i _ => ?_
          calc _ ≤ _ * 1 := mul_le_mul_right (hΦ1 _ _) _
            _ = _ := mul_one _
      _ = _ := by
          rw [Fin.prod_univ_succ]
          congr 1
  rw [h1]
  calc _ ≤ ENNReal.ofReal (heat h (w 0 - q)) * (∏ k : Fin r₀,
        ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w * S (w (Fin.last r₀)) := by gcongr
    _ = _ := by ring

/-- **A tested path.** The test concerns the times `m + 1, …, m + 1 + r₀`. The path is free between the
times `a` and `m + 1 + r₀ + t + 1`. -/
theorem lintegral_tested_le (hh : 0 < h) (hf : Measurable f) {Φ : ℕ → Plane → ℝ≥0∞}
    (hΦ : ∀ k, Measurable (Φ k)) (hΦ1 : ∀ k x, Φ k x ≤ 1) {ψ : Plane → ℝ≥0∞} (hψ : Measurable ψ)
    {m a t m₃ j : ℕ} (hj : j = m + (r₀ + 1 + (t + 1 + m₃))) (ha : a ≤ m) (x : Plane) :
    ∫⁻ Q : Fin j → Plane, pathW (heatS h) Φ 0 x Q * f (fun i => Q ⟨m + i, by omega⟩) *
        ψ (lastP x Q) ≤
      back volume (heatS h) Φ (fun q => ∫⁻ x', bridgeIntegral h (((m - a : ℕ) + 1) * h)
        ((t + 1) * h) r₀ f q x' * (Φ (m + (r₀ + 1) + t + 1) x' *
          back volume (heatS h) Φ ψ m₃ (m + (r₀ + 1) + t + 1) x')) a 0 x := by
  have hg := measurable_heatS h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨m + (r₀ + 1 + (t + m₃)), by omega⟩
  set R := r₀ + 1 + (t + 1 + m₃) with hR
  set T := back volume (heatS h) Φ ψ m₃ (m + (r₀ + 1) + t + 1) with hT
  have hTm : Measurable T := measurable_back hg hΦ hψ _ _
  set S := back volume (heatS h) Φ ψ (t + 1 + m₃) (m + (r₀ + 1)) with hS
  have hSm : Measurable S := measurable_back hg hΦ hψ _ _
  have hfR : Measurable fun Q : Fin R → Plane => f fun i => Q ⟨i, by omega⟩ :=
    hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  let F : (Fin R → Plane) → ℝ≥0∞ := fun Q =>
    f (fun i => Q ⟨i, by omega⟩) * ψ (Q ⟨r₀ + 1 + t + m₃, by omega⟩)
  have hF : Measurable F := hfR.mul (hψ.comp (measurable_pi_apply _))
  -- the integral over the steps before the test
  have h1 : ∫⁻ Q : Fin (j' + 1) → Plane, pathW (heatS h) Φ 0 x Q *
        f (fun i => Q ⟨m + i, by omega⟩) * ψ (lastP x Q) =
      back volume (heatS h) Φ (fun q => ∫⁻ Q : Fin R → Plane, pathW (heatS h) Φ (0 + m) q Q * F Q) m 0
        x := by
    have h2 := lintegral_prefix (ν := (volume : Measure Plane)) hg hΦ hF m hj 0 x
    refine Eq.trans (lintegral_congr fun Q => ?_) h2
    rw [mul_assoc]
    congr 2
    unfold lastP
    rw [← Fin.succ_last, Fin.cons_succ]
    congr 1
    refine congrArg Q (Fin.ext ?_)
    simp only [Fin.val_last]
    omega
  -- the integral over the steps after the test
  have h3 : ∀ q, ∫⁻ Q : Fin R → Plane, pathW (heatS h) Φ (0 + m) q Q * F Q ≤ core h h r₀ f S q := by
    intro q
    have h4 := lintegral_suffix (ν := (volume : Measure Plane)) hg hΦ hf (t + 1 + m₃) hR (0 + m) q hψ
    have h5 : ∫⁻ Q : Fin R → Plane, pathW (heatS h) Φ (0 + m) q Q * F Q =
        ∫⁻ Q : Fin R → Plane, pathW (heatS h) Φ (0 + m) q Q * f (fun i => Q ⟨i, by omega⟩) *
          ψ (lastP q Q) := by
      refine lintegral_congr fun Q => ?_
      rw [mul_assoc]
      congr 2
      rw [lastP_eq q Q (r₀ + 1 + t + m₃) (by omega)]
    rw [h5]
    refine h4.trans_le (lintegral_mono fun w => ?_)
    rw [zero_add]
    exact pathW_mul_le h hΦ1 m q w
  -- the steps between the change and the test
  have h7 : ∀ q, back volume (heatS h) Φ (core h h r₀ f S) (m - a) (0 + a) q ≤
      ∫⁻ x', bridgeIntegral h (((m - a : ℕ) + 1) * h) ((t + 1) * h) r₀ f q x' *
        (Φ (m + (r₀ + 1) + t + 1) x' * T x') := by
    intro q
    refine (back_core_le hh hf hSm hΦ1 (m - a) (0 + a) q).trans ?_
    refine core_le_bridge h _ _ hf ((hΦ _).mul hTm) (fun z => ?_) q
    rw [hS, back_add]
    exact back_le_free hh hΦ hΦ1 hTm t _ z
  rw [h1]
  refine (back_mono h3 m 0 x).trans ?_
  have h8 : m = a + (m - a) := by omega
  calc back volume (heatS h) Φ (core h h r₀ f S) m 0 x
      = back volume (heatS h) Φ (core h h r₀ f S) (a + (m - a)) 0 x := by rw [← h8]
    _ = back volume (heatS h) Φ (back volume (heatS h) Φ (core h h r₀ f S) (m - a) (0 + a)) a 0 x := by
        rw [back_add]
    _ ≤ _ := back_mono h7 a 0 x

end Core

/-! ### Folding -/

theorem periodic_back {L h : ℝ} {Φ : ℕ → Plane → ℝ≥0∞} {ψ : Plane → ℝ≥0∞} (hψ : Periodic L ψ)
    (ν : Measure Plane) (m k : ℕ) : Periodic L (back ν (pheatS L h) Φ ψ m k) := by
  cases m with
  | zero => exact hψ
  | succ m =>
    intro u x
    refine lintegral_congr fun η => ?_
    have h1 : pheatS L h k (x + period L u) η = pheatS L h k x η := by
      unfold pheatS
      exact periodic_pheat_sub L h η u x
    rw [h1]

/-- Chains in the plane, applied to periodic functions, are chains on the torus. -/
theorem back_fold {L h : ℝ} (hL : 0 < L) {Φ : ℕ → Plane → ℝ≥0∞} (hΦ : ∀ k, Measurable (Φ k))
    (hΦp : ∀ k, Periodic L (Φ k)) {ψ : Plane → ℝ≥0∞} (hψ : Measurable ψ) (hψp : Periodic L ψ)
    (m k : ℕ) (x : Plane) : back volume (heatS h) Φ ψ m k x =
      back (volume.restrict (cell L)) (pheatS L h) Φ ψ m k x := by
  induction m generalizing k x with
  | zero => rfl
  | succ m ih =>
    change ∫⁻ η, ENNReal.ofReal (heat h (η - x)) * (Φ (k + 1) η * back volume (heatS h) Φ ψ m
      (k + 1) η) = ∫⁻ η in cell L, pheat L h (η - x) * (Φ (k + 1) η * back
        (volume.restrict (cell L)) (pheatS L h) Φ ψ m (k + 1) η)
    simp_rw [ih]
    refine (lintegral_cell_pheat_mul hL h x ((hΦ _).mul
      (measurable_back (measurable_pheatS L h) hΦ hψ m _)) fun u y => ?_).symm
    simp only [Pi.mul_apply]
    rw [hΦp (k + 1) u y, periodic_back hψp _ m (k + 1) u y]

end BoseGas2D.Gas.RareArms
