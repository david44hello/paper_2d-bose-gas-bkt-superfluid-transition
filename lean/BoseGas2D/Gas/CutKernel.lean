-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.CutAbstract
public import BoseGas2D.Gas.Unfold
import BoseGas2D.Gas.UnfoldGrid

/-!
# The kernels on the time grid under permutations and lattice shifts

The permutations of the particles and the shifts of every particle by a lattice vector form a group.
The kernels on the time grid are invariant under this group, they have the semigroup property, and
they are symmetric up to a factor from the potential of one step.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Cut

open Unfold

/-! ### The group -/

/-- A permutation of the particles together with a lattice vector for every particle. -/
@[ext] structure Move (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  shift : Fin n → Fin 2 → ℤ

variable {n : ℕ}

/-- A move as a pair. -/
def moveEquiv (n : ℕ) : Move n ≃ Equiv.Perm (Fin n) × (Fin n → Fin 2 → ℤ) where
  toFun g := (g.perm, g.shift)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Countable (Move n) := (moveEquiv n).injective.countable

instance : Mul (Move n) := ⟨fun g k => ⟨k.perm * g.perm, fun i => k.shift (g.perm i) + g.shift i⟩⟩

instance : One (Move n) := ⟨⟨1, 0⟩⟩

instance : Inv (Move n) := ⟨fun g => ⟨g.perm⁻¹, fun i => -g.shift (g.perm⁻¹ i)⟩⟩

theorem mul_perm (g k : Move n) : (g * k).perm = k.perm * g.perm := rfl

theorem mul_shift (g k : Move n) (i : Fin n) :
    (g * k).shift i = k.shift (g.perm i) + g.shift i := rfl

theorem one_perm : (1 : Move n).perm = 1 := rfl

theorem one_shift : (1 : Move n).shift = 0 := rfl

theorem inv_perm (g : Move n) : g⁻¹.perm = g.perm⁻¹ := rfl

theorem inv_shift (g : Move n) (i : Fin n) : g⁻¹.shift i = -g.shift (g.perm⁻¹ i) := rfl

instance : Group (Move n) := Group.ofLeftAxioms
  (fun a b d => by
    ext1
    · simp only [mul_perm, mul_assoc]
    · funext i
      simp only [mul_shift, mul_perm, Equiv.Perm.mul_apply, add_assoc])
  (fun a => by
    ext1
    · simp only [mul_perm, one_perm, mul_one]
    · funext i
      simp only [mul_shift, one_perm, one_shift, Equiv.Perm.one_apply, Pi.zero_apply, add_zero])
  (fun a => by
    ext1
    · simp only [mul_perm, inv_perm, one_perm, mul_inv_cancel]
    · funext i
      simp only [mul_shift, inv_shift, inv_perm, one_shift, Pi.zero_apply, add_neg_cancel])

/-- The action on the configurations. -/
def move (L : ℝ) (g : Move n) (X : Fin n → Plane) : Fin n → Plane :=
  fun i => X (g.perm i) + period L (g.shift i)

theorem move_one (L : ℝ) (X : Fin n → Plane) : move L 1 X = X := by
  funext i
  simp only [move, one_perm, one_shift, Equiv.Perm.one_apply, Pi.zero_apply, period_zero, add_zero]

theorem move_mul (L : ℝ) (g k : Move n) (X : Fin n → Plane) :
    move L (g * k) X = move L g (move L k X) := by
  funext i
  simp only [move, mul_perm, mul_shift, Equiv.Perm.mul_apply, period_add, add_assoc]

theorem measurable_move (L : ℝ) (g : Move n) : Measurable (move L g) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply (g.perm i)).add_const _

theorem tsum_move (f : Move n → ℝ≥0∞) :
    ∑' g, f g = ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ, f ⟨π, u⟩ := by
  rw [← (moveEquiv n).symm.tsum_eq f, ENNReal.tsum_prod', tsum_fintype]
  rfl

theorem measurePreserving_perm (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun X : Fin n → Plane => fun i => X (σ i)) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Plane) σ.symm
  convert! h using 1
  funext X i
  have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Plane) σ.symm X (σ i)
  rw [Equiv.symm_apply_apply] at h1
  exact h1.symm

theorem measurePreserving_move (L : ℝ) (g : Move n) :
    MeasurePreserving (move L g) volume volume :=
  (measurePreserving_add_right (volume : Measure (Fin n → Plane))
    fun i => period L (g.shift i)).comp (measurePreserving_perm g.perm)

/-! ### Folding -/

/-- The configurations in the plane are the shifted configurations in the cell. -/
theorem lintegral_space_eq {L : ℝ} (hL : 0 < L) (f : (Fin n → Plane) → ℝ≥0∞) :
    ∫⁻ X, f X = ∑' u : Fin n → Fin 2 → ℤ, ∫⁻ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
      f fun i => X i + period L (u i) := by
  set C : Set (Fin n → Plane) := {X | ∀ i, X i ∈ cell L} with hC
  have hCm : MeasurableSet C := by
    simp only [hC, ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_cell L).preimage (measurable_pi_apply i)
  let sh : (Fin n → Fin 2 → ℤ) → Fin n → Plane := fun u i => period L (u i)
  have hiff : ∀ (X : Fin n → Plane) u, X - sh u ∈ C ↔ (fun i k => ⌊X i k / L⌋) = u := by
    intro X u
    rw [funext_iff]
    exact forall_congr' fun i => sub_period_mem_cell_iff hL (X i) (u i)
  have hm : ∀ u, MeasurableSet ((fun X => X - sh u) ⁻¹' C) := fun u =>
    hCm.preimage (measurable_id.sub_const _)
  have hd : Pairwise (Function.onFun Disjoint fun u => (fun X => X - sh u) ⁻¹' C) := by
    intro u u' huu
    refine Set.disjoint_left.2 fun X hx hx' => huu ?_
    rw [mem_preimage, hiff] at hx hx'
    exact hx.symm.trans hx'
  have hU : ⋃ u, (fun X => X - sh u) ⁻¹' C = univ := by
    refine eq_univ_of_forall fun X => mem_iUnion.2 ⟨fun i k => ⌊X i k / L⌋, ?_⟩
    rw [mem_preimage, hiff]
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun u => ?_
  have h := (measurePreserving_sub_right (volume : Measure (Fin n → Plane))
    (sh u)).setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight (sh u)).measurableEmbedding
      (fun X => f (X + sh u)) C
  simp only [sub_add_cancel] at h
  exact h

/-- The cell covers the plane once for every permutation. -/
theorem isFold_move {L : ℝ} (hL : 0 < L) (n : ℕ) :
    IsFold (move (n := n) L) volume
      (volume.restrict {X : Fin n → Plane | ∀ i, X i ∈ cell L}) (n ! : ℝ≥0∞) where
  mul := move_mul L
  measurable := measurable_move L
  ne_zero := by exact_mod_cast n.factorial_ne_zero
  ne_top := ENNReal.natCast_ne_top _
  fold f hf := by
    have hfm : ∀ g, Measurable fun Y => f (move L g Y) := fun g => hf.comp (measurable_move L g)
    rw [lintegral_tsum fun g => (hfm g).aemeasurable, tsum_move]
    have h1 : ∀ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
        ∫⁻ Y in {X : Fin n → Plane | ∀ i, X i ∈ cell L}, f (move L ⟨π, u⟩ Y) = ∫⁻ y, f y := by
      intro π
      have h2 := (measurePreserving_perm π).lintegral_comp hf
      rw [← h2, lintegral_space_eq hL, ← (Equiv.arrowCongr π.symm (Equiv.refl _)).tsum_eq]
      refine tsum_congr fun u => lintegral_congr fun Y => ?_
      rfl
    rw [Finset.sum_congr rfl fun π _ => h1 π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### The kernels -/

section General

variable {ι : Type*} [Fintype ι] {U : (ι → Plane) → ℝ} {h : ℝ}

theorem measurable_ofReal_gridKernel (hU : Measurable U) (h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry fun X Y : ι → Plane => ENNReal.ofReal (gridKernel U h j X Y)) :=
  (measurable_gridKernel hU h j).ennreal_ofReal

/-- One step. -/
theorem ofReal_gridKernel_zero (hh : 0 < h) (X Y : ι → Plane) :
    ENNReal.ofReal (gridKernel U h 0 X Y) =
      ENNReal.ofReal (Real.exp (-h * U X)) * ENNReal.ofReal (freeKernel h X Y) := by
  rw [gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem ofReal_gridKernel_succ' (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h)
    (j : ℕ) (X Y : ι → Plane) :
    ENNReal.ofReal (gridKernel U h (j + 1) X Y) =
      ∫⁻ Q, ENNReal.ofReal (gridKernel U h 0 X Q) * ENNReal.ofReal (gridKernel U h j Q Y) := by
  rw [ofReal_gridKernel_succ hU hU0 hh, ← lintegral_const_mul']
  · simp_rw [ofReal_gridKernel_zero hh, mul_assoc]
  · exact ENNReal.ofReal_ne_top

/-- **The semigroup property.** -/
theorem gridKernel_comp (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (l : ℕ) :
    ∀ (i : ℕ) (X Z : ι → Plane), ENNReal.ofReal (gridKernel U h (i + l + 1) X Z) =
      ∫⁻ Y, ENNReal.ofReal (gridKernel U h i X Y) * ENNReal.ofReal (gridKernel U h l Y Z)
  | 0, X, Z => by rw [zero_add, ofReal_gridKernel_succ' hU hU0 hh]
  | i + 1, X, Z => by
    have hm := measurable_ofReal_gridKernel hU h
    have hmX : ∀ k X, Measurable fun Q => ENNReal.ofReal (gridKernel U h k X Q) := fun k X =>
      IsInvariantKernel.measurable_right (hm k) X
    have hmZ : ∀ k Z, Measurable fun Q => ENNReal.ofReal (gridKernel U h k Q Z) := fun k Z =>
      IsInvariantKernel.measurable_left (hm k) Z
    have h1 : ∀ Q, Measurable fun Y =>
        ENNReal.ofReal (gridKernel U h i Q Y) * ENNReal.ofReal (gridKernel U h l Y Z) := fun Q =>
      (hmX i Q).mul (hmZ l Z)
    rw [show i + 1 + l + 1 = i + l + 1 + 1 by omega, ofReal_gridKernel_succ' hU hU0 hh]
    simp_rw [gridKernel_comp hU hU0 hh l i, ofReal_gridKernel_succ' hU hU0 hh i]
    simp_rw [← lintegral_const_mul _ (h1 _)]
    have h2 : ∀ Y, Measurable fun Q =>
        ENNReal.ofReal (gridKernel U h 0 X Q) * ENNReal.ofReal (gridKernel U h i Q Y) := fun Y =>
      (hmX 0 X).mul (hmZ i Y)
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun Y => ?_
      rw [← lintegral_mul_const _ (h2 Y)]
      simp_rw [mul_assoc]
    · exact (((hmX 0 X).comp measurable_fst).mul
        ((hm i).mul ((hmZ l Z).comp measurable_snd))).aemeasurable

/-- **Time reversal.** The kernel is symmetric up to the potential at the end points. -/
theorem gridKernel_reverse (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) :
    ∀ (j : ℕ) (X Y : ι → Plane),
      ENNReal.ofReal (Real.exp (-h * U Y)) * ENNReal.ofReal (gridKernel U h j X Y) =
        ENNReal.ofReal (Real.exp (-h * U X)) * ENNReal.ofReal (gridKernel U h j Y X)
  | 0, X, Y => by
    have hs : freeKernel h X Y = freeKernel h Y X :=
      Finset.prod_congr rfl fun i _ => heat_sub_comm h _ _
    rw [ofReal_gridKernel_zero hh, ofReal_gridKernel_zero hh, hs, mul_left_comm]
  | j + 1, X, Y => by
    have h1 := gridKernel_comp hU hU0 hh 0 j Y X
    rw [add_zero] at h1
    rw [ofReal_gridKernel_succ' hU hU0 hh, h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Q => ?_
    rw [mul_left_comm, gridKernel_reverse hU hU0 hh j Q Y, ← mul_assoc, mul_comm
      (ENNReal.ofReal (gridKernel U h 0 X Q)), gridKernel_reverse hU hU0 hh 0 X Q]
    ring

end General

/-! ### Invariance -/

theorem freeKernel_move (L h : ℝ) (g : Move n) (X Y : Fin n → Plane) :
    freeKernel h (move L g X) (move L g Y) = freeKernel h X Y := by
  unfold freeKernel move
  simp_rw [add_sub_add_right_eq_sub]
  exact Equiv.prod_comp g.perm fun i => heat h (Y i - X i)

theorem energy_move (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (g : Move n) (X : Fin n → Plane) :
    energy v L m (move L g X) = energy v L m X := by
  unfold energy move
  have h1 : ∀ i i', torusNorm L (X (g.perm i) + period L (g.shift i) -
      (X (g.perm i') + period L (g.shift i'))) = torusNorm L (X (g.perm i) - X (g.perm i')) := by
    intro i i'
    rw [← torusNorm_add_period L (X (g.perm i) - X (g.perm i')) (g.shift i - g.shift i'), period_sub]
    congr 1
    abel
  simp_rw [h1]
  have h2 : ∀ pot : Fin n → Fin n → ℝ,
      ∑ i, ∑ i', pot (g.perm i) (g.perm i') = ∑ i, ∑ i', pot i i' := fun pot => by
    rw [← Equiv.sum_comp g.perm fun i => ∑ i', pot i i']
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp g.perm (pot (g.perm i))
  refine congrArg (2⁻¹ * ·) (Eq.trans ?_ (h2 fun i i' =>
    if i = i' then 0 else (min (v (torusNorm L (X i - X i'))) m).toReal))
  simp only [g.perm.injective.eq_iff]

theorem gridKernel_move {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ)
    (g : Move n) : ∀ (j : ℕ) (X Y : Fin n → Plane),
      ENNReal.ofReal (gridKernel (energy v L m) h j (move L g X) (move L g Y)) =
        ENNReal.ofReal (gridKernel (energy v L m) h j X Y)
  | 0, X, Y => by rw [gridKernel, gridKernel, freeKernel_move, energy_move]
  | j + 1, X, Y => by
    have hU := measurable_energy (ι := Fin n) hv L m
    have hm := measurable_ofReal_gridKernel hU h
    have h1 : Measurable fun Q => ENNReal.ofReal (gridKernel (energy v L m) h 0 (move L g X) Q) *
        ENNReal.ofReal (gridKernel (energy v L m) h j Q (move L g Y)) :=
      (IsInvariantKernel.measurable_right (hm 0) _).mul (IsInvariantKernel.measurable_left (hm j) _)
    rw [ofReal_gridKernel_succ' hU (energy_nonneg v L m) hh,
      ofReal_gridKernel_succ' hU (energy_nonneg v L m) hh,
      ← (measurePreserving_move L g).lintegral_comp h1]
    exact lintegral_congr fun Q => by
      rw [gridKernel_move hv L hh m g 0 X Q, gridKernel_move hv L hh m g j Q Y]

theorem isInvariant_gridKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 < h)
    (m j n : ℕ) : IsInvariantKernel (move (n := n) L)
      fun X Y => ENNReal.ofReal (gridKernel (energy v L m) h j X Y) where
  measurable := measurable_ofReal_gridKernel (measurable_energy hv L m) h j
  inv g X Y := gridKernel_move hv L hh m g j X Y

/-! ### Bounds -/

/-- The sum over all moves of the end point is finite. -/
theorem tsum_gridKernel_ne_top {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hL : 0 < L)
    (hh : 0 < h) (m j : ℕ) (X Y : Fin n → Plane) :
    ∑' g : Move n, ENNReal.ofReal (gridKernel (energy v L m) h j X (move L g Y)) ≠ ∞ := by
  have ht : 0 < ((j : ℝ) + 1) * h := by positivity
  rw [tsum_move]
  refine ENNReal.sum_ne_top.2 fun π _ => ?_
  refine ne_top_of_le_ne_top (b := ∏ i, ENNReal.ofReal
    (periodicHeat L (((j : ℝ) + 1) * h) (Y (π i) - X i)))
    (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top) ?_
  simp_rw [ofReal_periodicHeat hL ht]
  rw [prod_tsum fun i u => ENNReal.ofReal
    (heat (((j : ℝ) + 1) * h) (Y (π i) - X i + period L u))]
  refine ENNReal.tsum_le_tsum fun u => ?_
  refine (ENNReal.ofReal_le_ofReal (gridKernel_bounds (measurable_energy hv L m)
    (energy_nonneg v L m) hh j X _).2).trans_eq ?_
  rw [ofReal_freeKernel ht]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [move, add_sub_right_comm]

theorem energy_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : Fin n → Plane) :
    energy v L m X ≤ (n : ℝ) ^ 2 * m := by
  have h1 : ∀ i i' : Fin n, (if i = i' then 0 else
      (min (v (torusNorm L (X i - X i'))) m).toReal) ≤ (m : ℝ) := by
    intro i i'
    split_ifs
    · positivity
    · simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top m)
        (min_le_right (v (torusNorm L (X i - X i'))) (m : ℝ≥0∞))
  have h2 : ∑ i, ∑ i', (if i = i' then 0 else
      (min (v (torusNorm L (X i - X i'))) m).toReal) ≤ (n : ℝ) ^ 2 * m := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i').trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 : 0 ≤ (n : ℝ) ^ 2 * m := by positivity
  unfold energy
  linarith

/-- The kernel is almost symmetric. -/
theorem gridKernel_swap_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 < h)
    (m j : ℕ) (X Y : Fin n → Plane) :
    ENNReal.ofReal (Real.exp (-(h * (n : ℝ) ^ 2 * m))) *
        ENNReal.ofReal (gridKernel (energy v L m) h j Y X) ≤
      ENNReal.ofReal (gridKernel (energy v L m) h j X Y) := by
  have h1 : ENNReal.ofReal (Real.exp (-(h * (n : ℝ) ^ 2 * m))) ≤
      ENNReal.ofReal (Real.exp (-h * energy v L m X)) := by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (energy_le v L m X) hh.le
    linarith
  have h2 : ENNReal.ofReal (Real.exp (-h * energy v L m Y)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg hh.le (energy_nonneg v L m Y)
    linarith
  calc _ ≤ ENNReal.ofReal (Real.exp (-h * energy v L m X)) *
        ENNReal.ofReal (gridKernel (energy v L m) h j Y X) := mul_le_mul_left h1 _
    _ = ENNReal.ofReal (Real.exp (-h * energy v L m Y)) *
        ENNReal.ofReal (gridKernel (energy v L m) h j X Y) :=
      (gridKernel_reverse (measurable_energy hv L m) (energy_nonneg v L m) hh j X Y).symm
    _ ≤ _ := mul_le_of_le_one_left' h2

end BoseGas2D.Gas.Cut
