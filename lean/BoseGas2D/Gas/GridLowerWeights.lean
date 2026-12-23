-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
import BoseGas2D.Gas.UnfoldGrid
import BoseGas2D.Gas.GasLimitPartition

/-!
# The weights after the integration over the anchors

Weights that are given for all anchors are integrated over the anchors, together with the weight of the
rest of the period. This turns bounds at given anchors into bounds for the partition function, the
winding and the one-particle density matrix.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.GridLower

/-- The integral over the anchors with the weight of the rest of the period. -/
def restMean (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j r : ℕ) {n : ℕ}
    (w : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b, restWeight v L T m j r b A * w A b

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {m j r n : ℕ}

/-! ### Measurability -/

theorem measurable_arms_comp (hv : Measurable v) (L h : ℝ) (m l : ℕ) {γ : Type*}
    [MeasurableSpace γ] {f g : γ → Fin n → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => ENNReal.ofReal (gridKernel (energy v L m) h l (f c) (g c)) :=
  ((measurable_gridKernel (Unfold.measurable_energy hv L m) h l).comp (hf.prodMk hg)).ennreal_ofReal

theorem measurable_cutDensity (hv : Measurable v) (L h : ℝ) (m l : ℕ) {γ : Type*}
    [MeasurableSpace γ] {A b y : γ → Fin n → Plane} (hA : Measurable A) (hb : Measurable b)
    (hy : Measurable y) : Measurable fun c => cutDensity v L h m l (A c) (b c) (y c) :=
  (measurable_arms_comp hv L h m l hA hy).mul (measurable_arms_comp hv L h m l hy hb)

theorem measurable_restWeight (hv : Measurable v) (L T : ℝ) (m j r : ℕ) {γ : Type*}
    [MeasurableSpace γ] {b A : γ → Fin n → Plane} (hb : Measurable b) (hA : Measurable A) :
    Measurable fun c => restWeight v L T m j r (b c) (A c) := by
  unfold restWeight armsKernel
  exact Finset.measurable_fun_sum _ fun π _ => Measurable.ennreal_tsum fun u =>
    measurable_arms_comp hv L _ m _ hb (by fun_prop)

theorem measurable_unlabelled (hv : Measurable v) (L h : ℝ) (m l : ℕ) {γ : Type*}
    [MeasurableSpace γ] {A b Y : γ → Fin n → Plane} (hA : Measurable A) (hb : Measurable b)
    (hY : Measurable Y) :
    Measurable fun c => unlabelled L (cutDensity v L h m l (A c) (b c)) (Y c) := by
  unfold unlabelled
  exact Finset.measurable_fun_sum _ fun σ _ => Measurable.ennreal_tsum fun u =>
    measurable_cutDensity hv L h m l hA hb (by fun_prop)

/-! ### Rules -/

theorem restMean_mono {w w' : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞} (h : ∀ A b, w A b ≤ w' A b) :
    restMean v L T m j r w ≤ restMean v L T m j r w' :=
  lintegral_mono fun A => lintegral_mono fun b => mul_le_mul_right (h A b) _

theorem measurable_integrand (hv : Measurable v) {w : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) :
    Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      restWeight v L T m j r p.2 p.1 * w p.1 p.2 :=
  (measurable_restWeight hv L T m j r measurable_snd measurable_fst).mul hw

theorem restMean_sum (hv : Measurable v) {ι : Type*} (S : Finset ι)
    {w : ι → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞} (hw : ∀ i, Measurable (Function.uncurry (w i))) :
    restMean v L T m j r (fun A b => ∑ i ∈ S, w i A b) = ∑ i ∈ S, restMean v L T m j r (w i) := by
  have h1 : ∀ i ∈ S, Measurable fun A => ∫⁻ b, restWeight v L T m j r b A * w i A b := fun i _ =>
    (measurable_integrand hv (hw i)).lintegral_prod_right'
  have h2 : ∀ A, ∀ i ∈ S, Measurable fun b => restWeight v L T m j r b A * w i A b := fun A i _ =>
    (measurable_restWeight hv L T m j r measurable_id measurable_const).mul
      ((hw i).comp (measurable_const.prodMk measurable_id))
  have h3 : ∀ A, ∫⁻ b, restWeight v L T m j r b A * ∑ i ∈ S, w i A b =
      ∑ i ∈ S, ∫⁻ b, restWeight v L T m j r b A * w i A b := fun A => by
    rw [← lintegral_finsetSum S (h2 A)]
    exact lintegral_congr fun b => Finset.mul_sum _ _ _
  unfold restMean
  simp_rw [h3]
  exact lintegral_finsetSum S h1

theorem restMean_mul_const {w : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    restMean v L T m j r (fun A b => w A b * c) = restMean v L T m j r w * c := by
  unfold restMean
  rw [← lintegral_mul_const' _ _ hc]
  refine lintegral_congr fun A => ?_
  rw [← lintegral_mul_const' _ _ hc]
  exact lintegral_congr fun b => (mul_assoc _ _ _).symm

/-- The last variable of three is integrated first or last. -/
theorem lintegral_last_first {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SFinite μ] [SFinite ν]
    [SFinite ρ] {P : α → β → ℝ≥0∞} {f : α → β → γ → ℝ≥0∞} (hP : Measurable (Function.uncurry P))
    (hf : Measurable fun p : (α × β) × γ => f p.1.1 p.1.2 p.2) :
    ∫⁻ a, ∫⁻ b, P a b * ∫⁻ c, f a b c ∂ρ ∂ν ∂μ = ∫⁻ c, ∫⁻ a, ∫⁻ b, P a b * f a b c ∂ν ∂μ ∂ρ := by
  have h1 : ∀ a b, Measurable fun c => f a b c := fun a b =>
    hf.comp (measurable_prodMk_left (x := (a, b)))
  have h2 : Measurable fun p : (α × β) × γ => P p.1.1 p.1.2 * f p.1.1 p.1.2 p.2 :=
    (hP.comp measurable_fst).mul hf
  have h3 : ∀ a, ∫⁻ b, ∫⁻ c, P a b * f a b c ∂ρ ∂ν = ∫⁻ c, ∫⁻ b, P a b * f a b c ∂ν ∂ρ := by
    intro a
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact h2.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h4 : Measurable fun p : (α × γ) × β => P p.1.1 p.2 * f p.1.1 p.2 p.1.2 :=
    h2.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  simp_rw [← lintegral_const_mul _ (h1 _ _), h3]
  exact lintegral_lintegral_swap h4.lintegral_prod_right'.aemeasurable

/-- An integral over one more variable is taken first or last. -/
theorem restMean_lintegral (hv : Measurable v) {μ : Measure Plane} [SFinite μ]
    {G : Plane → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hG : Measurable fun p : ((Fin n → Plane) × (Fin n → Plane)) × Plane => G p.2 p.1.1 p.1.2) :
    restMean v L T m j r (fun A b => ∫⁻ a, G a A b ∂μ) = ∫⁻ a, restMean v L T m j r (G a) ∂μ := by
  have hP : Measurable (Function.uncurry fun A b : Fin n → Plane => restWeight v L T m j r b A) :=
    measurable_restWeight hv L T m j r measurable_snd measurable_fst
  exact lintegral_last_first (P := fun A b : Fin n → Plane => restWeight v L T m j r b A)
    (f := fun A b a => G a A b) hP hG

/-! ### The partition function -/

theorem gridPart_ne_top (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n ≠ ∞ := by
  have := Limit.isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  have h := Limit.sum_tsum_lintegral (fun π => Limit.isFrame_closed hL n π)
    (Limit.isDominated_gridKernel hv L ht m j) hL ht Limit.isWeight_one fun _ => zero_le_one
  have h2 := Limit.lintegral_closed_eq hv hL hh m j n fun _ => 1
  rw [ENNReal.ofReal_one] at h
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (n ! : ℝ≥0∞) * gridPart v L T m j n =
      ∫⁻ w : Legs n j, legsWeight v L T m w ∂Measure.pi fun _ => planeLegs L j := by
    unfold gridPart part
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
    rfl
  rw [h3]
  unfold legsWeight
  simp_rw [Limit.links_tsum_eq]
  rw [h2, h]
  exact ENNReal.ofReal_ne_top

variable {j' : ℕ}

/-- The total weight. -/
theorem sum_restMean (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    {ι : Type*} (S : Finset ι) {w : ι → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (h : ∀ A b, ∑ i ∈ S, w i A b = ∫⁻ y, cutDensity v L (1 / T / (j + 1)) m j' A b y) :
    ∑ i ∈ S, restMean v L T m j (j' + 1) (w i) = (n ! : ℝ≥0∞) * gridPart v L T m j n := by
  rw [← restMean_sum hv.measurable S hw, gridPart_eq_cut hv hL hT m n j (j' + 1) (by omega) hj]
  simp_rw [h]
  rfl

/-- The weight of a part of the sets in terms of a mean value over the paths. -/
theorem sum_restMean_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    {ι : Type*} (S : Finset ι) {w : ι → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i)))
    {Φ : (Fin n → Fin (j' + 1) → Plane) → (Fin n → Fin (j' + 1) → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hΦ : Measurable fun x : (Fin n → Fin (j' + 1) → Plane) × (Fin n → Fin (j' + 1) → Plane) ×
      (Fin n → Plane) => Φ x.1 x.2.1 x.2.2)
    (h : ∀ A b, ∑ i ∈ S, w i A b ≤
      armsMean v L (1 / T / (j + 1)) m j' A b fun P Q => Φ P Q b) {q : ℝ≥0∞}
    (hq : gridMean v L T m (fun w : Legs n j =>
      Φ (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ q) :
    ∑ i ∈ S, restMean v L T m j (j' + 1) (w i) ≤ q * ((n ! : ℝ≥0∞) * gridPart v L T m j n) := by
  rw [← restMean_sum hv.measurable S hw, mul_comm q]
  refine (restMean_mono h).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hq _)
  exact (gridMean_eq_arms hv hL hT m n j j' hj Φ hΦ).symm

/-! ### The winding -/

theorem sum_restMean_le_gridSecond (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hj : 2 * (j' + 1) ≤ j) {ι : Type*} (S : Finset ι)
    {w : ι → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞} (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (c : ι → ℝ)
    (h : ∀ A b (g : (Fin n → Plane) → ℝ), Measurable g → (∀ y (σ : Equiv.Perm (Fin n))
      (u : Fin n → Fin 2 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) →
        ∑ i ∈ S, w i A b * ENNReal.ofReal (c i) ≤
          ∫⁻ y, cutDensity v L (1 / T / (j + 1)) m j' A b y *
            ENNReal.ofReal ((∑ i, (y i 0 - A i 0) / L - g y) ^ 2)) :
    ∑ i ∈ S, restMean v L T m j (j' + 1) (w i) * ENNReal.ofReal (c i) ≤
      (n ! : ℝ≥0∞) * gridSecond v L T m j n := by
  obtain ⟨g, hg, hinv, hle⟩ := exists_gridSecond_ge hv hL hT m n j (j' + 1) (by omega) hj
  refine le_trans ?_ hle
  simp_rw [← restMean_mul_const (w := w _) ENNReal.ofReal_ne_top]
  rw [← restMean_sum hv.measurable S fun i => (hw i).mul_const _]
  exact restMean_mono fun A b => h A b (g A) (hg.comp measurable_prodMk_left) (hinv A)

/-! ### Two points -/

theorem sum_restMean_le_gridOpen (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T)
    (hj : 2 * (j' + 1) ≤ j) (hfine : 1 / T / (j + 1) * (n + 1) ^ 2 * m ≤ 1 / 2)
    {ι : Type*} (S : Finset ι)
    {w : ι → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (c : ι → ℝ) (D : Set Plane) (z : Plane)
    {κ : ℝ≥0∞} (hκ : κ ≠ ⊤)
    (h : ∀ A b, κ * ((n ! : ℝ≥0∞) * ∑ i ∈ S, w i A b * ENNReal.ofReal (c i)) ≤
      ∫⁻ a in D, ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
        (unlabelled L (cutDensity v L (1 / T / (j + 1)) m j' A b)
            (Fin.cons a Y : Fin (n + 1) → Plane) *
          unlabelled L (cutDensity v L (1 / T / (j + 1)) m j' A b)
            (Fin.cons (a + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)) :
    κ * ((n ! : ℝ≥0∞) * ∑ i ∈ S, restMean v L T m j (j' + 1) (w i) * ENNReal.ofReal (c i)) ≤
      volume D * (2 * ((n ! : ℝ≥0∞) * (n + 1)! * gridOpen v L T m j n 0 z)) := by
  have hvm := hv.measurable
  let G : Plane → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞ := fun a A b =>
    ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
      (unlabelled L (cutDensity v L (1 / T / (j + 1)) m j' A b)
          (Fin.cons a Y : Fin (n + 1) → Plane) *
        unlabelled L (cutDensity v L (1 / T / (j + 1)) m j' A b)
          (Fin.cons (a + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)
  have hG : Measurable fun p : ((Fin (n + 1) → Plane) × (Fin (n + 1) → Plane)) × Plane =>
      G p.2 p.1.1 p.1.2 := by
    have h1 : Measurable fun q : (((Fin (n + 1) → Plane) × (Fin (n + 1) → Plane)) × Plane) ×
        (Fin n → Plane) =>
        (unlabelled L (cutDensity v L (1 / T / (j + 1)) m j' q.1.1.1 q.1.1.2)
            (Fin.cons q.1.2 q.2 : Fin (n + 1) → Plane) *
          unlabelled L (cutDensity v L (1 / T / (j + 1)) m j' q.1.1.1 q.1.1.2)
            (Fin.cons (q.1.2 + z) q.2 : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ) := by
      refine Measurable.pow_const (Measurable.mul ?_ ?_) _
      · exact measurable_unlabelled hvm L _ m j' (by fun_prop) (by fun_prop)
          (Unfold.measurable_cons (by fun_prop) measurable_snd)
      · exact measurable_unlabelled hvm L _ m j' (by fun_prop) (by fun_prop)
          (Unfold.measurable_cons (by fun_prop) measurable_snd)
    exact h1.lintegral_prod_right'
  -- the overlap for one position
  have hone : ∀ a, restMean v L T m j (j' + 1) (G a) ≤
      2 * ((n ! : ℝ≥0∞) * (n + 1)! * gridOpen v L T m j n 0 z) := by
    intro a
    have h1 := overlap_le_gridOpen hv hL hT m n j (j' + 1) (by omega) hj a (a + z)
    rw [gridOpen_translate hv hL hT m n j a z] at h1
    have h2 : (2 : ℝ≥0∞)⁻¹ ≤
        ENNReal.ofReal (Real.exp (-(1 / T / (j + 1) * (n + 1) ^ 2 * m))) := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [Real.add_one_le_exp (-(1 / T / ((j : ℝ) + 1) * (n + 1) ^ 2 * m))]
    have h3 := (mul_le_mul_left h2 (restMean v L T m j (j' + 1) (G a))).trans h1
    calc restMean v L T m j (j' + 1) (G a) = 2 * (2⁻¹ * restMean v L T m j (j' + 1) (G a)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right h3 2
  have hsum : κ * ((n ! : ℝ≥0∞) * ∑ i ∈ S, restMean v L T m j (j' + 1) (w i) * ENNReal.ofReal (c i)) =
      restMean v L T m j (j' + 1) fun A b =>
        κ * ((n ! : ℝ≥0∞) * ∑ i ∈ S, w i A b * ENNReal.ofReal (c i)) := by
    have h1 : ∀ A b, κ * ((n ! : ℝ≥0∞) * ∑ i ∈ S, w i A b * ENNReal.ofReal (c i)) =
        (∑ i ∈ S, w i A b * ENNReal.ofReal (c i)) * (κ * n !) := fun A b => by ring
    simp_rw [h1]
    rw [restMean_mul_const (w := fun A b => ∑ i ∈ S, w i A b * ENNReal.ofReal (c i))
      (ENNReal.mul_ne_top hκ (ENNReal.natCast_ne_top _)),
      restMean_sum hvm S fun i => (hw i).mul_const _]
    simp_rw [restMean_mul_const (w := w _) ENNReal.ofReal_ne_top]
    ring
  calc _ ≤ restMean v L T m j (j' + 1) fun A b => ∫⁻ a in D, G a A b := by
        rw [hsum]
        exact restMean_mono h
    _ = ∫⁻ a in D, restMean v L T m j (j' + 1) (G a) := restMean_lintegral hvm hG
    _ ≤ ∫⁻ _ in D, 2 * ((n ! : ℝ≥0∞) * (n + 1)! * gridOpen v L T m j n 0 z) := lintegral_mono hone
    _ = _ := by rw [setLIntegral_const, mul_comm]

end BoseGas2D.Gas.GridLower
