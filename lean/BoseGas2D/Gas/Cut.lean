-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
public import BoseGas2D.Gas.Unfold
import BoseGas2D.Gas.UnfoldGrid
import BoseGas2D.Gas.GasLimitPartition
import BoseGas2D.Gas.CutKernel
import BoseGas2D.Gas.CutPath

/-!
# The paths near a cut of the period

The period begins at the anchors `A`. After `r` time steps the particles are at the middle points `y`,
after `2 r` steps at the second anchors `b`, and the rest of the period leads back to the anchors, up
to a permutation and shifts by lattice vectors. For given first anchors and given middle points without
labels, the displacement of the first arms is independent of the rest of the period, which is summed
over all permutations and shifts. This bounds the winding and the
one-particle density matrix from below.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- The interacting kernel for `r ≥ 1` time steps of the grid with `j + 1` steps in a period. -/
def armsKernel (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j r : ℕ) {n : ℕ} (X Y : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (gridKernel (energy v L m) (1 / T / (j + 1)) (r - 1) X Y)

/-- The density of the middle points at given anchors. -/
def middleDensity (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j r : ℕ) {n : ℕ} (A b y : Fin n → Plane) : ℝ≥0∞ :=
  armsKernel v L T m j r A y * armsKernel v L T m j r y b

/-- The weight of the rest of the period, from `b` back to the anchors `A`. -/
def restWeight (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j r : ℕ) {n : ℕ} (b A : Fin n → Plane) : ℝ≥0∞ :=
  ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
    armsKernel v L T m j (j + 1 - 2 * r) b fun i => A (π i) + period L (u i)

/-- The density of the middle points on the torus, without their labels. -/
def unlabelled (L : ℝ) {n : ℕ} (D : (Fin n → Plane) → ℝ≥0∞) (Y : Fin n → Plane) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ, D fun i => Y (σ i) + period L (u i)

/-! ### The weights as sums over moves -/

section Weights

open Cut

private theorem restWeight_eq (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j r : ℕ) {n : ℕ} (b A : Fin n → Plane) :
    restWeight v L T m j r b A =
      ∑' g : Move n, armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) :=
  (tsum_move fun g => armsKernel v L T m j (j + 1 - 2 * r) b (move L g A)).symm

private theorem unlabelled_eq (L : ℝ) {n : ℕ} (D : (Fin n → Plane) → ℝ≥0∞) (Y : Fin n → Plane) :
    unlabelled L D Y = orbitSum (move L) D Y :=
  (tsum_move fun g => D (move L g Y)).symm

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n : ℕ}

private theorem step_pos (hT : 0 < T) (j : ℕ) : 0 < 1 / T / ((j : ℝ) + 1) := by positivity

private theorem isInvariant_arms (hv : Measurable v) (L : ℝ) (hT : 0 < T) (m j k : ℕ) :
    IsInvariantKernel (move (n := n) L) (armsKernel v L T m j k) :=
  isInvariant_gridKernel hv L (step_pos hT j) m (k - 1) n

private theorem measurable_arms (hv : Measurable v) (L : ℝ) (hT : 0 < T) (m j k : ℕ) :
    Measurable (Function.uncurry (armsKernel (n := n) v L T m j k)) :=
  (isInvariant_arms hv L hT m j k).measurable

private theorem measurable_arms_comp (hv : Measurable v) (L : ℝ) (hT : 0 < T) (m j k : ℕ)
    {γ : Type*} [MeasurableSpace γ] {f g : γ → Fin n → Plane} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun c => armsKernel v L T m j k (f c) (g c) :=
  (measurable_arms hv L hT m j k).comp (hf.prodMk hg)

private theorem arms_comp (hv : Measurable v) (L : ℝ) (hT : 0 < T) (m j : ℕ) {k l s : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hs : s = k + l) (X Z : Fin n → Plane) :
    armsKernel v L T m j s X Z =
      ∫⁻ Y, armsKernel v L T m j k X Y * armsKernel v L T m j l Y Z := by
  have h := gridKernel_comp (Unfold.measurable_energy hv L m) (Unfold.energy_nonneg v L m)
    (step_pos hT j) (l - 1) (k - 1) X Z
  rw [show k - 1 + (l - 1) + 1 = s - 1 by omega] at h
  exact h

private theorem measurable_restWeight (hv : Measurable v) (hT : 0 < T) (m j r : ℕ) :
    Measurable fun p : (Fin n → Plane) × (Fin n → Plane) => restWeight v L T m j r p.1 p.2 := by
  simp_rw [restWeight_eq]
  exact measurable_tsum_right (measurable_move L) (measurable_arms hv L hT m j _)

private theorem measurable_middleDensity (hv : Measurable v) (L : ℝ) (hT : 0 < T) (m j r : ℕ)
    (A : Fin n → Plane) : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      middleDensity v L T m j r A p.1 p.2 := by
  have h1 : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) => armsKernel v L T m j r A p.2 :=
    measurable_arms_comp hv L hT m j r measurable_const measurable_snd
  have h2 : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      armsKernel v L T m j r p.2 p.1 :=
    measurable_arms_comp hv L hT m j r measurable_snd measurable_fst
  exact h1.mul h2

/-- The last variable of three is integrated first or last. -/
private theorem lintegral_last_first {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite ρ] {P : α → β → ℝ≥0∞} {f : α → β → γ → ℝ≥0∞}
    (hP : Measurable (Function.uncurry P))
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

/-! ### The law of the paths -/

private theorem lintegral_legsWeight (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n j : ℕ) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n =
      ∫⁻ w : Legs n j, legsWeight v L T m w ∂Measure.pi fun _ => planeLegs L j := by
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold gridPart part
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
  rfl

private theorem legsWeight_eq (v : ℝ → ℝ≥0∞) (L T : ℝ) (m : ℕ) {j : ℕ} (w : Legs n j) :
    legsWeight v L T m w = ∑' g : Move n,
      (∏ i, liftKernel L (1 / T / (j + 1)) (g.shift i) (w i) (w (g.perm i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m) w)) := by
  rw [ENNReal.tsum_mul_right, tsum_move, legsWeight]
  simp_rw [Limit.links_tsum_eq, mul_one]

private theorem gridPart_ne_top (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n ≠ ∞ := by
  have := Limit.isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := Limit.sum_tsum_lintegral (fun π => Limit.isFrame_closed hL n π)
    (Limit.isDominated_gridKernel hv L ht m j) hL ht Limit.isWeight_one fun _ => zero_le_one
  have h2 := Limit.lintegral_closed_eq hv hL (step_pos hT j) m j n fun _ => 1
  rw [ENNReal.ofReal_one] at h
  rw [lintegral_legsWeight]
  unfold legsWeight
  simp_rw [Limit.links_tsum_eq]
  rw [h2, h]
  exact ENNReal.ofReal_ne_top

/-- The integral of a function of the positions at the times `0`, `r` and `2 r` for given links. -/
private theorem lintegral_cut_inner (hv : Measurable v) (hT : 0 < T) (m j r : ℕ)
    {D : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞} (hD : Measurable (Function.uncurry D))
    (A : Fin n → Plane) :
    ∑' g : Move n, ∫⁻ y, armsKernel v L T m j r A y * ∫⁻ b, armsKernel v L T m j r y b *
        (armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) * D y b) =
      ∫⁻ b, restWeight v L T m j r b A * ∫⁻ y, middleDensity v L T m j r A b y * D y b := by
  have hK : ∀ y : Fin n → Plane, Measurable fun b => armsKernel v L T m j r y b := fun y =>
    measurable_arms_comp hv L hT m j r measurable_const measurable_id
  have hR : ∀ g : Move n, Measurable fun b =>
      armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) := fun g =>
    measurable_arms_comp hv L hT m j _ measurable_id measurable_const
  have hin : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      middleDensity v L T m j r A p.1 p.2 * D p.2 p.1 :=
    (measurable_middleDensity hv L hT m j r A).mul
      (hD.comp (measurable_snd.prodMk measurable_fst))
  have hin1 : ∀ b, Measurable fun y => middleDensity v L T m j r A b y * D y b := fun b =>
    hin.comp measurable_prodMk_left
  have hinI : Measurable fun b => ∫⁻ y, middleDensity v L T m j r A b y * D y b :=
    hin.lintegral_prod_right'
  have h1 : ∀ g : Move n, ∫⁻ y, armsKernel v L T m j r A y * ∫⁻ b, armsKernel v L T m j r y b *
        (armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) * D y b) =
      ∫⁻ b, armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) *
        ∫⁻ y, middleDensity v L T m j r A b y * D y b := by
    intro g
    have h2 : ∀ y, Measurable fun b => armsKernel v L T m j r y b *
        (armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) * D y b) := fun y =>
      (hK y).mul ((hR g).mul (hD.comp measurable_prodMk_left))
    simp_rw [← lintegral_const_mul _ (h2 _)]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun b => ?_
      rw [← lintegral_const_mul _ (hin1 b)]
      refine lintegral_congr fun y => ?_
      rw [middleDensity]
      ring
    · exact (((hK A).comp measurable_fst).mul ((measurable_arms hv L hT m j r).mul
        (((hR g).comp measurable_snd).mul hD))).aemeasurable
  simp_rw [h1, restWeight_eq, ← ENNReal.tsum_mul_right]
  exact (lintegral_tsum fun g => ((hR g).mul hinI).aemeasurable).symm

private theorem lintegral_legsWeight_mul (hv : Measurable v) (hT : 0 < T) (m j r : ℕ) (hr : 1 ≤ r)
    (hrj : 2 * r ≤ j) {F : (Fin n → Plane) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hF : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) × (Fin n → Plane) =>
      F p.1 p.2.1 p.2.2) :
    ∫⁻ w : Legs n j, legsWeight v L T m w * F (fun i => w i 0) (fun i => w i ⟨r, by omega⟩)
        (fun i => w i ⟨2 * r, by omega⟩) ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b,
        restWeight v L T m j r b A * ∫⁻ y, middleDensity v L T m j r A b y * F A y b := by
  have hU := Unfold.measurable_energy (ι := Fin n) hv L m
  have hh := step_pos hT j
  have hΦ : Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      F (fun i => w i 0) (fun i => w i ⟨r, by omega⟩) fun i => w i ⟨2 * r, by omega⟩ := by
    have h1 : Measurable fun w : Fin n → Fin (j + 1) → Plane =>
        ((fun i => w i 0, fun i => w i ⟨r, by omega⟩, fun i => w i ⟨2 * r, by omega⟩) :
          (Fin n → Plane) × (Fin n → Plane) × (Fin n → Plane)) := by fun_prop
    exact hF.comp h1
  have hterm : ∀ g : Move n, Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      (∏ i, liftKernel L (1 / T / (j + 1)) (g.shift i) (w i) (w (g.perm i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m) w)) *
          F (fun i => w i 0) (fun i => w i ⟨r, by omega⟩) fun i => w i ⟨2 * r, by omega⟩ := fun g =>
    (Unfold.measurable_gasWeight hv L _ m j n g.perm g.shift).mul hΦ
  simp_rw [legsWeight_eq, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun g => (hterm g).aemeasurable]
  simp_rw [lintegral_legs_eq hv m j n _ _ hΦ]
  have hmA : ∀ g : Move n, Measurable fun A : Fin n → Plane =>
      ∫⁻ y, armsKernel v L T m j r A y * ∫⁻ b, armsKernel v L T m j r y b *
        (armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) * F A y b) := by
    intro g
    have h3 : Measurable fun p : ((Fin n → Plane) × (Fin n → Plane)) × (Fin n → Plane) =>
        armsKernel v L T m j r p.1.2 p.2 *
          (armsKernel v L T m j (j + 1 - 2 * r) p.2 (move L g p.1.1) * F p.1.1 p.1.2 p.2) := by
      refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
      · exact measurable_arms_comp hv L hT m j r (measurable_snd.comp measurable_fst) measurable_snd
      · exact measurable_arms_comp hv L hT m j _ measurable_snd
          ((measurable_move L g).comp (measurable_fst.comp measurable_fst))
      · exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h4 : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
        armsKernel v L T m j r p.1 p.2 * ∫⁻ b, armsKernel v L T m j r p.2 b *
          (armsKernel v L T m j (j + 1 - 2 * r) b (move L g p.1) * F p.1 p.2 b) :=
      (measurable_arms hv L hT m j r).mul h3.lintegral_prod_right'
    exact h4.lintegral_prod_right'
  have hcut : ∀ (g : Move n) (A : Fin n → Plane),
      pathInt (energy v L m) (1 / T / (j + 1)) j A (fun i => A (g.perm i) + period L (g.shift i))
        (fun w => F (fun i => w i 0) (fun i => w i ⟨r, by omega⟩) fun i => w i ⟨2 * r, by omega⟩) =
      ∫⁻ y, armsKernel v L T m j r A y * ∫⁻ b, armsKernel v L T m j r y b *
        (armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) * F A y b) := by
    intro g A
    rw [pathInt_cut hU (Unfold.energy_nonneg v L m) hh j r hr hrj A _ hF]
    unfold armsKernel
    rw [show j + 1 - 2 * r - 1 = j - 2 * r by omega]
    rfl
  simp_rw [hcut]
  rw [← lintegral_tsum fun g => (hmA g).aemeasurable]
  refine lintegral_congr fun A => ?_
  have hD : Measurable (Function.uncurry fun y b => F A y b) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_cut_inner hv hT m j r hD A

end Weights

/-- The partition function in terms of the cut. -/
theorem gridPart_eq_cut {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j r : ℕ) (hr : 1 ≤ r) (hrj : 2 * r ≤ j) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n = ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b,
      restWeight v L T m j r b A * ∫⁻ y, middleDensity v L T m j r A b y := by
  have h := lintegral_legsWeight_mul (n := n) (L := L) hv.measurable hT m j r hr hrj
    (F := fun _ _ _ => 1) measurable_const
  simp only [mul_one] at h
  rw [lintegral_legsWeight, h]

/-- A mean value of a function of the anchors and the middle points in terms of the cut. -/
theorem gridMean_eq_cut {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j r : ℕ) (hr : 1 ≤ r) (hrj : 2 * r ≤ j)
    (F : (Fin n → Plane) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞)
    (hF : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) × (Fin n → Plane) => F p.1 p.2.1 p.2.2) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n * gridMean v L T m (fun w : Legs n j =>
        F (fun i => w i 0) (fun i => w i ⟨r, by omega⟩) fun i => w i ⟨2 * r, by omega⟩) =
      ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b,
        restWeight v L T m j r b A * ∫⁻ y, middleDensity v L T m j r A b y * F A y b := by
  rw [← lintegral_legsWeight_mul hv.measurable hT m j r hr hrj hF, gridMean, ← mul_assoc]
  by_cases h0 : (n ! : ℝ≥0∞) * gridPart v L T m j n = 0
  · rw [h0, zero_mul, zero_mul]
    have hm : Measurable fun w : Legs n j => legsWeight v L T m w := by
      simp_rw [legsWeight_eq]
      exact Measurable.ennreal_tsum fun g =>
        Unfold.measurable_gasWeight hv.measurable L _ m j n g.perm g.shift
    rw [lintegral_legsWeight, lintegral_eq_zero_iff hm] at h0
    symm
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [h0] with w hw
    have hw' : legsWeight v L T m w = 0 := hw
    rw [hw', zero_mul]
    rfl
  · rw [ENNReal.mul_inv_cancel h0 (gridPart_ne_top hv.measurable hL hT m j n), one_mul]

section Second

open Cut

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n : ℕ}

/-- The horizontal winding of a move. -/
private def winding (g : Move n) : ℝ := ∑ i, (g.shift i 0 : ℝ)

/-- The sum of the horizontal coordinates, in units of the period. -/
private def level (L : ℝ) (X : Fin n → Plane) : ℝ := ∑ i, X i 0 / L

private theorem measurable_level (L : ℝ) : Measurable (level (n := n) L) := by
  unfold level
  fun_prop

private theorem level_move (hL : 0 < L) (g : Move n) (X : Fin n → Plane) :
    level L (move L g X) = level L X + winding g := by
  unfold level winding
  have h1 : ∀ i, move L g X i 0 / L = X (g.perm i) 0 / L + (g.shift i 0 : ℝ) := fun i => by
    rw [move, PiLp.add_apply, Unfold.period_apply, add_div, mul_div_cancel_left₀ _ hL.ne']
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Equiv.sum_comp g.perm fun i => X i 0 / L]

/-- The rest of the period after the first arms. -/
private theorem lintegral_rest (hv : Measurable v) (hT : 0 < T) (m j r : ℕ) (hr : 1 ≤ r)
    (hrj : 2 * r ≤ j) {D : (Fin n → Plane) → ℝ≥0∞} (hD : Measurable D) (A : Fin n → Plane) :
    ∫⁻ b, restWeight v L T m j r b A * ∫⁻ y, middleDensity v L T m j r A b y * D y =
      ∫⁻ y, armsKernel v L T m j r A y * D y *
        ∑' g : Move n, armsKernel v L T m j (j + 1 - r) y (move L g A) := by
  have hK : ∀ y : Fin n → Plane, Measurable fun b => armsKernel v L T m j r y b := fun y =>
    measurable_arms_comp hv L hT m j r measurable_const measurable_id
  have hP : Measurable fun b => restWeight v L T m j r b A :=
    (measurable_restWeight hv hT m j r).comp measurable_prodMk_right
  have hmid := measurable_middleDensity hv L hT m j r A
  have hin : ∀ b, Measurable fun y => middleDensity v L T m j r A b y * D y := fun b =>
    (hmid.comp measurable_prodMk_left).mul hD
  have hKg : ∀ (y : Fin n → Plane) (g : Move n), Measurable fun b => armsKernel v L T m j r y b *
      armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) := fun y g =>
    (hK y).mul (measurable_arms_comp hv L hT m j _ measurable_id measurable_const)
  have h1 : ∀ y, ∑' g : Move n, armsKernel v L T m j (j + 1 - r) y (move L g A) =
      ∫⁻ b, armsKernel v L T m j r y b * restWeight v L T m j r b A := by
    intro y
    simp_rw [restWeight_eq, ← ENNReal.tsum_mul_left]
    rw [lintegral_tsum fun g => (hKg y g).aemeasurable]
    exact tsum_congr fun g => arms_comp hv L hT m j hr (by omega) (by omega) y _
  have h2 : ∀ y, Measurable fun b => armsKernel v L T m j r y b * restWeight v L T m j r b A :=
    fun y => (hK y).mul hP
  simp_rw [h1, ← lintegral_const_mul _ (hin _), ← lintegral_const_mul _ (h2 _)]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y => lintegral_congr fun b => ?_
    rw [middleDensity]
    ring
  · exact ((hP.comp measurable_fst).mul (hmid.mul (hD.comp measurable_snd))).aemeasurable

/-- The second moment of the winding in terms of the first arms. -/
private theorem gridSecond_eq_arms (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j r : ℕ)
    (hr : 1 ≤ r) (hrj : 2 * r ≤ j) :
    (n ! : ℝ≥0∞) * gridSecond v L T m j n =
      ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ y, armsKernel v L T m j r A y *
        ∑' g : Move n, armsKernel v L T m j (j + 1 - r) y (move L g A) *
          ENNReal.ofReal (winding g ^ 2) := by
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hKA : ∀ A, Measurable fun y => armsKernel (n := n) v L T m j r A y := fun A =>
    measurable_arms_comp hv L hT m j r measurable_const measurable_id
  have hR : ∀ Z, Measurable fun y => armsKernel (n := n) v L T m j (j + 1 - r) y Z := fun Z =>
    measurable_arms_comp hv L hT m j _ measurable_id measurable_const
  have hall : ∀ g : Move n, Measurable fun A =>
      armsKernel v L T m j (j + 1) A (move L g A) := fun g =>
    measurable_arms_comp hv L hT m j _ measurable_id (measurable_move L g)
  have h1 := Limit.lintegral_closed_eq hv hL (step_pos hT j) m j n
    fun u => ENNReal.ofReal ((∑ i, (u i 0 : ℝ)) ^ 2)
  rw [gridSecond, ← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul, h1]
  calc _ = ∑' g : Move n, (∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L},
          armsKernel v L T m j (j + 1) A (move L g A)) * ENNReal.ofReal (winding g ^ 2) := by
        rw [tsum_move]
        rfl
    _ = ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∑' g : Move n,
          armsKernel v L T m j (j + 1) A (move L g A) * ENNReal.ofReal (winding g ^ 2) := by
        rw [lintegral_tsum fun g => ((hall g).mul_const _).aemeasurable]
        exact tsum_congr fun g => (lintegral_mul_const _ (hall g)).symm
    _ = _ := by
        refine lintegral_congr fun A => ?_
        have h2 : ∀ g : Move n, Measurable fun y => armsKernel v L T m j r A y *
            (armsKernel v L T m j (j + 1 - r) y (move L g A) * ENNReal.ofReal (winding g ^ 2)) :=
          fun g => (hKA A).mul ((hR _).mul_const _)
        simp_rw [← ENNReal.tsum_mul_left]
        rw [lintegral_tsum fun g => (h2 g).aemeasurable]
        refine tsum_congr fun g => ?_
        have h3 : Measurable fun y => armsKernel v L T m j r A y *
            armsKernel v L T m j (j + 1 - r) y (move L g A) := (hKA A).mul (hR _)
        rw [arms_comp hv L hT m j hr (show 1 ≤ j + 1 - r by omega) (by omega) A (move L g A),
          ← lintegral_mul_const _ h3]
        simp_rw [mul_assoc]

end Second

/-- **Variance.** The second moment of the winding is at least the mean square distance of the
displacement of the first arms from a function `g` of the anchors and the unlabelled middle points. -/
theorem exists_gridSecond_ge {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j r : ℕ) (hr : 1 ≤ r) (hrj : 2 * r ≤ j) :
    ∃ g : (Fin n → Plane) → (Fin n → Plane) → ℝ, Measurable (Function.uncurry g) ∧
      (∀ A y (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
        g A (fun i => y (σ i) + period L (u i)) = g A y) ∧
      (∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b, restWeight v L T m j r b A *
        ∫⁻ y, middleDensity v L T m j r A b y *
          ENNReal.ofReal ((∑ i, (y i 0 - A i 0) / L - g A y) ^ 2)) ≤
        (n ! : ℝ≥0∞) * gridSecond v L T m j n := by
  open Cut in
  have hvm := hv.measurable
  have hF := isFold_move hL n
  have hK := isInvariant_arms (n := n) hvm L hT m j r
  have hR := isInvariant_arms (n := n) hvm L hT m j (j + 1 - r)
  have hg := measurable_orbitMean hF.measurable hK.measurable (measurable_level L)
  refine ⟨orbitMean (move L) (armsKernel v L T m j r) (level L), hg,
    fun A y σ u => orbitMean_act hF (level L) A y ⟨σ, u⟩, ?_⟩
  rw [gridSecond_eq_arms hvm hL hT m j r hr hrj]
  refine lintegral_mono fun A => ?_
  have hsum : ∀ y : Fin n → Plane, ∑ i, (y i 0 - A i 0) / L = level L y - level L A := fun y => by
    simp_rw [level, sub_div, Finset.sum_sub_distrib]
  simp_rw [hsum]
  have hD : Measurable fun y => ENNReal.ofReal ((level L y - level L A -
      orbitMean (move L) (armsKernel v L T m j r) (level L) A y) ^ 2) :=
    ((((measurable_level L).sub_const _).sub (hg.comp measurable_prodMk_left)).pow_const
      2).ennreal_ofReal
  rw [lintegral_rest hvm hT m j r hr hrj hD A]
  exact variance_le hF hK hR (measurable_level L) (level_move hL)
    (fun A y => tsum_gridKernel_ne_top hvm hL (step_pos hT j) m (r - 1) A y) A

section Open

open Cut

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n : ℕ}

/-- The symmetrized kernel of a period, cut at the times `r` and `j + 1 - r`. -/
private theorem cutSum_arms (hv : Measurable v) (hT : 0 < T) (m j r : ℕ) (hr : 1 ≤ r)
    (hrj : 2 * r ≤ j) (X X' : Fin n → Plane) :
    cutSum (move L) volume (armsKernel v L T m j r) (armsKernel v L T m j (j + 1 - 2 * r)) X X' =
      ∑' g : Move n, armsKernel v L T m j (j + 1) X (move L g X') := by
  refine tsum_congr fun g => ?_
  rw [arms_comp hv L hT m j hr (show 1 ≤ j + 1 - r by omega) (by omega) X (move L g X')]
  refine lintegral_congr fun b => ?_
  have h1 : Measurable fun a => armsKernel v L T m j (j + 1 - 2 * r) b a *
      armsKernel v L T m j r a (move L g X') :=
    (measurable_arms_comp hv L hT m j _ measurable_const measurable_id).mul
      (measurable_arms_comp hv L hT m j r measurable_id measurable_const)
  rw [arms_comp hv L hT m j (show 1 ≤ j + 1 - 2 * r by omega) hr (by omega) b (move L g X'),
    ← lintegral_const_mul _ h1]
  simp_rw [mul_assoc]

/-- The symmetrized kernel is almost symmetric. -/
private theorem tsum_arms_swap_le (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j k : ℕ)
    (X X' : Fin n → Plane) :
    ENNReal.ofReal (Real.exp (-(1 / T / (j + 1) * (n : ℝ) ^ 2 * m))) *
        ∑' g : Move n, armsKernel v L T m j k X' (move L g X) ≤
      ∑' g : Move n, armsKernel v L T m j k X (move L g X') := by
  have hF := isFold_move hL n
  have hK := isInvariant_arms (n := n) hv L hT m j k
  rw [← ENNReal.tsum_mul_left, ← (Equiv.inv (Move n)).tsum_eq
    fun g => armsKernel v L T m j k X (move L g X')]
  refine ENNReal.tsum_le_tsum fun g => ?_
  refine (gridKernel_swap_le hv L (step_pos hT j) m (k - 1) (move L g X) X').trans_eq ?_
  change armsKernel v L T m j k (move L g X) X' = _
  rw [Equiv.inv_apply, ← hK.inv g X, ← move_mul, mul_inv_cancel, move_one]

private theorem gridOpen_eq_cutSum (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j r : ℕ)
    (hr : 1 ≤ r) (hrj : 2 * r ≤ j) (x x' : Plane) :
    (n ! : ℝ≥0∞) * gridOpen v L T m j n x x' =
      ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
        cutSum (move L) volume (armsKernel v L T m j r) (armsKernel v L T m j (j + 1 - 2 * r))
          (Fin.cons x Y : Fin (n + 1) → Plane) (Fin.cons x' Y : Fin (n + 1) → Plane) := by
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 := Limit.lintegral_open_eq hv hL (step_pos hT j) m j n x x'
  rw [gridOpen, ← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul, h1]
  simp_rw [cutSum_arms hv hT m j r hr hrj, mul_one]
  have hm : ∀ g : Move (n + 1), Measurable fun Y : Fin n → Plane =>
      armsKernel v L T m j (j + 1) (Fin.cons x Y : Fin (n + 1) → Plane)
        (move L g (Fin.cons x' Y : Fin (n + 1) → Plane)) := fun g =>
    measurable_arms_comp hv L hT m j _ (Limit.measurable_cons n x)
      ((measurable_move L g).comp (Limit.measurable_cons n x'))
  rw [lintegral_tsum fun g => (hm g).aemeasurable, tsum_move]
  rfl

end Open

/-- **Two points.** The one-particle density matrix between `x` and `x'` is at least the overlap of
the unlabelled densities of the middle points with a point at `x` and with a point at `x'`. -/
theorem overlap_le_gridOpen {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j r : ℕ) (hr : 1 ≤ r) (hrj : 2 * r ≤ j) (x x' : Plane) :
    ENNReal.ofReal (Real.exp (-(1 / T / (j + 1) * (n + 1) ^ 2 * m))) *
        (∫⁻ A in {A : Fin (n + 1) → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b,
          restWeight v L T m j r b A * ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
            (unlabelled L (middleDensity v L T m j r A b) (Fin.cons x Y : Fin (n + 1) → Plane) *
              unlabelled L (middleDensity v L T m j r A b)
                (Fin.cons x' Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)) ≤
      (n ! : ℝ≥0∞) * (n + 1)! * gridOpen v L T m j n x x' := by
  open Cut in
  have hvm := hv.measurable
  have hF := isFold_move hL (n + 1)
  have hK := isInvariant_arms (n := n + 1) hvm L hT m j r
  have hM := isInvariant_arms (n := n + 1) hvm L hT m j (j + 1 - 2 * r)
  set δ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(1 / T / (j + 1) * (n + 1) ^ 2 * m))) with hδdef
  have hδ : δ ≤ 1 := by
    rw [hδdef, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    have := step_pos hT j
    positivity
  set C : Set (Fin n → Plane) := {Y | ∀ i, Y i ∈ cell L}
  set C' : Set (Fin (n + 1) → Plane) := {A | ∀ i, A i ∈ cell L}
  let S : (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → Plane → (Fin n → Plane) → ℝ≥0∞ :=
    fun A b z Y => orbitSum (move L) (fun y => armsKernel v L T m j r A y *
      armsKernel v L T m j r y b) (Fin.cons z Y : Fin (n + 1) → Plane)
  have hS : ∀ z, Measurable fun p : ((Fin (n + 1) → Plane) × (Fin (n + 1) → Plane)) ×
      (Fin n → Plane) => S p.1.1 p.1.2 z p.2 := by
    intro z
    refine Measurable.ennreal_tsum fun g => ?_
    have h1 : Measurable fun p : ((Fin (n + 1) → Plane) × (Fin (n + 1) → Plane)) ×
        (Fin n → Plane) => move L g (Fin.cons z p.2 : Fin (n + 1) → Plane) :=
      ((measurable_move L g).comp (Limit.measurable_cons n z)).comp measurable_snd
    exact (measurable_arms_comp hvm L hT m j r (measurable_fst.comp measurable_fst) h1).mul
      (measurable_arms_comp hvm L hT m j r h1 (measurable_snd.comp measurable_fst))
  have hSS : Measurable fun p : ((Fin (n + 1) → Plane) × (Fin (n + 1) → Plane)) ×
      (Fin n → Plane) => (S p.1.1 p.1.2 x p.2 * S p.1.1 p.1.2 x' p.2) ^ (1 / 2 : ℝ) :=
    ((hS x).mul (hS x')).pow_const _
  have hP : Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) =>
      restWeight v L T m j r p.2 p.1 :=
    (measurable_restWeight hvm hT m j r).comp (measurable_snd.prodMk measurable_fst)
  -- the bound for given positions of the other particles
  have hpoint : ∀ Y : Fin n → Plane, δ * ∫⁻ A in C', ∫⁻ b, restWeight v L T m j r b A *
        (S A b x Y * S A b x' Y) ^ (1 / 2 : ℝ) ≤
      ((n + 1)! : ℝ≥0∞) * cutSum (move L) volume (armsKernel v L T m j r)
        (armsKernel v L T m j (j + 1 - 2 * r)) (Fin.cons x Y : Fin (n + 1) → Plane)
          (Fin.cons x' Y : Fin (n + 1) → Plane) := by
    intro Y
    simp_rw [restWeight_eq]
    refine overlap_le (move_one L) hF hK hM hδ ?_
    rw [cutSum_arms hvm hT m j r hr hrj, cutSum_arms hvm hT m j r hr hrj]
    have h2 := tsum_arms_swap_le hvm hL hT m j (j + 1) (Fin.cons x Y : Fin (n + 1) → Plane)
      (Fin.cons x' Y : Fin (n + 1) → Plane)
    rw [Nat.cast_add_one] at h2
    exact h2
  -- the positions of the other particles are integrated last
  have hswap : ∫⁻ A in C', ∫⁻ b, restWeight v L T m j r b A *
        ∫⁻ Y in C, (S A b x Y * S A b x' Y) ^ (1 / 2 : ℝ) =
      ∫⁻ Y in C, ∫⁻ A in C', ∫⁻ b, restWeight v L T m j r b A *
        (S A b x Y * S A b x' Y) ^ (1 / 2 : ℝ) :=
    lintegral_last_first (P := fun A b => restWeight v L T m j r b A)
      (f := fun A b Y => (S A b x Y * S A b x' Y) ^ (1 / 2 : ℝ)) hP hSS
  have hun : ∀ A b z (Y : Fin n → Plane), unlabelled L (middleDensity v L T m j r A b)
      (Fin.cons z Y : Fin (n + 1) → Plane) = S A b z Y := fun A b z Y => unlabelled_eq L _ _
  have hright : (n ! : ℝ≥0∞) * (n + 1)! * gridOpen v L T m j n x x' =
      ((n + 1)! : ℝ≥0∞) * ((n ! : ℝ≥0∞) * gridOpen v L T m j n x x') := by ring
  simp_rw [hun]
  rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hright,
    gridOpen_eq_cutSum hvm hL hT m j r hr hrj, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono hpoint

end BoseGas2D.Gas
