-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Currents

/-!
# Weighted coins on the edges of the grid

The coins on the edges have a weight that depends on the erased edges only. Then the variance of the
transport at a known divergence, and the overlap of the laws of the divergence, are at least those of
fair coins with the smaller set of edges.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

/-! ### Cauchy-Schwarz for sums -/

theorem sum_sqrt_mul_le {α : Type*} (A : Finset α) (f g : α → ℝ≥0∞) :
    ∑ i ∈ A, (f i * g i) ^ (1 / 2 : ℝ) ≤ ((∑ i ∈ A, f i) * ∑ i ∈ A, g i) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.inner_le_Lp_mul_Lq A (fun i => f i ^ (1 / 2 : ℝ)) (fun i => g i ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e] at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

theorem tsum_sqrt_mul_le {α : Type*} (f g : α → ℝ≥0∞) :
    ∑' i, (f i * g i) ^ (1 / 2 : ℝ) ≤ ((∑' i, f i) * ∑' i, g i) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun A => (sum_sqrt_mul_le A f g).trans ?_
  gcongr <;> exact ENNReal.sum_le_tsum A

/-! ### Exchange of the coins on the erased edges -/

variable {N M : ℕ}

/-- The coins of `c` on the erased edges and of `c'` on the others. -/
def glue (m : Mask N) (c c' : Coins N M) : Coins N M := fun e => if m e then c e else c' e

theorem glue_glue (m : Mask N) (c c' : Coins N M) : glue m (glue m c c') (glue m c' c) = c := by
  funext e; unfold glue; split_ifs <;> rfl

variable [NeZero N]

theorem sum_glue (m : Mask N) (F : Coins N M → ℝ≥0∞) :
    ∑ c, ∑ c', F (glue m c c') = Fintype.card (Coins N M) * ∑ c, F c := by
  have hi : Function.Involutive fun q : Coins N M × Coins N M => (glue m q.1 q.2, glue m q.2 q.1) :=
    fun q => Prod.ext (glue_glue m _ _) (glue_glue m _ _)
  rw [← Fintype.sum_prod_type' (f := fun c c' => F (glue m c c'))]
  have h := Equiv.sum_comp hi.toPerm fun q : Coins N M × Coins N M => F q.1
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [Fintype.sum_prod_type_right]
    simp

theorem divergence_add (X Y : Edge N → ℤ) : divergence (X + Y) = divergence X + divergence Y := by
  funext x
  simp only [divergence, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem transport_add (X Y : Edge N → ℤ) :
    currentTransport (X + Y) = currentTransport X + currentTransport Y := by
  simp only [currentTransport, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast; ring

/-- The part of the current on the edges that are erased by `m` and not by `m₀`. -/
def restCurrent (m₀ m : Mask N) (c : Coins N M) (e : Edge N) : ℤ :=
  if m e then current m₀ c e else 0

omit [NeZero N] in
theorem current_glue {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true) (c c' : Coins N M) :
    current m₀ (glue m c c') = current m c' + restCurrent m₀ m c := by
  funext e
  have := hm e
  simp only [Pi.add_apply, restCurrent, current, glue]
  by_cases h : m e = true <;> by_cases h₀ : m₀ e = true <;> simp_all

/-! ### The variance -/

theorem sum_sq_sub_mean_le {α : Type*} (A : Finset α) (f : α → ℝ) (t : ℝ) :
    ∑ l ∈ A, (f l - (∑ l' ∈ A, f l') / A.card) ^ 2 ≤ ∑ l ∈ A, (f l - t) ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hc : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  set a := (∑ l' ∈ A, f l') / A.card with ha
  have h1 : ∑ l ∈ A, f l = A.card * a := by rw [ha]; field_simp
  have h2 : ∑ l ∈ A, (f l - t) ^ 2 = ∑ l ∈ A, (f l - a) ^ 2 + A.card * (a - t) ^ 2 := by
    have : ∀ l, (f l - t) ^ 2 = (f l - a) ^ 2 + (2 * (a - t) * f l + (t ^ 2 - a ^ 2)) := fun l => by
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h2]
  have := mul_nonneg hc.le (sq_nonneg (a - t))
  linarith

theorem sum_sector (m : Mask N) (F : Coins N M → ℝ) :
    ∑ l, F l = ∑ d ∈ Finset.univ.image fun l : Coins N M => divergence (current m l),
      ∑ l : Coins N M with divergence (current m l) = d, F l :=
  (Finset.sum_fiberwise_of_maps_to (fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)) F).symm

theorem condVariance_mul_le (m : Mask N) (q : (Vertex N → ℤ) → ℝ) :
    Fintype.card (Coins N M) * condVariance M m ≤
      ∑ l : Coins N M, (currentTransport (current m l) - q (divergence (current m l))) ^ 2 := by
  have ht : (0 : ℝ) < Fintype.card (Coins N M) := Currents.total_pos
  rw [Currents.condVariance_eq, Currents.total, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul,
    sum_sector m, sum_sector m]
  refine Finset.sum_le_sum fun d _ => ?_
  have h := sum_sq_sub_mean_le (Finset.univ.filter fun l : Coins N M => divergence (current m l) = d)
    (fun l => currentTransport (current m l)) (q d)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Currents.sectorMean]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2]

/-- The weight does not depend on the coins of the edges that are not erased. -/
def IsLocal (m : Mask N) (w : Coins N M → ℝ≥0∞) : Prop :=
  ∀ c c' : Coins N M, (∀ e, m e = true → c e = c' e) → w c = w c'

omit [NeZero N] in
theorem IsLocal.glue {m : Mask N} {w : Coins N M → ℝ≥0∞} (h : IsLocal m w) (c c' : Coins N M) :
    w (glue m c c') = w c :=
  h _ _ fun e he => by simp [Choice.glue, he]

theorem card_coins_ne_zero : (Fintype.card (Coins N M) : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The variance with a weight that depends on the erased edges only. -/
theorem IsLocal.condVariance_le {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true)
    {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w) (q : (Vertex N → ℤ) → ℝ) :
    (∑ c, w c) * ENNReal.ofReal (condVariance M m) ≤ ∑ c, w c * ENNReal.ofReal
      ((currentTransport (current m₀ c) - q (divergence (current m₀ c))) ^ 2) := by
  have hT : (Fintype.card (Coins N M) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right card_coins_ne_zero hT, ← sum_glue m, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [hw.glue, ← Finset.mul_sum]
  rw [mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((condVariance_mul_le m fun d =>
    q (d + divergence (restCurrent m₀ m c)) - currentTransport (restCurrent m₀ m c)).trans
      (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)))
  rw [current_glue hm, divergence_add, transport_add]
  ring

/-! ### The overlap -/

open Classical in
/-- The weight of a sector of the divergence. -/
def sector (m : Mask N) (w : Coins N M → ℝ≥0∞) (d : Vertex N → ℤ) : ℝ≥0∞ :=
  ∑ c : Coins N M, if divergence (current m c) = d then w c else 0

theorem IsLocal.sector_eq {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true)
    {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w) (d : Vertex N → ℤ) :
    sector m₀ w d = ∑ c, w c *
      ENNReal.ofReal (divLaw M m (d - divergence (restCurrent m₀ m c))) := by
  classical
  have hT : (Fintype.card (Coins N M) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have ht : (0 : ℝ) < Fintype.card (Coins N M) := Currents.total_pos
  rw [← ENNReal.mul_right_inj card_coins_ne_zero hT, sector, ← sum_glue m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_left_comm, divLaw, coinMean, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ ht.ne',
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> norm_num, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [hw.glue, current_glue hm, divergence_add]
  simp only [eq_sub_iff_add_eq]
  split_ifs <;> simp

open Classical in
theorem IsLocal.affinity_le {m₀ m : Mask N} (hm : ∀ e, m₀ e = true → m e = true)
    {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w) (b b' : Vertex N) :
    (∑ c, w c) * ENNReal.ofReal (currentAffinity M m b b') ≤
      ∑ d ∈ Finset.univ.image fun l : Coins N M => divergence (current m₀ l),
        (sector m₀ w d * sector m₀ w (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ) := by
  have hnn : ∀ d, 0 ≤ divLaw M m d := fun d => by
    unfold divLaw coinMean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ENNReal.ofReal (√(x * y)) =
      (ENNReal.ofReal x * ENNReal.ofReal y) ^ (1 / 2 : ℝ) := fun x y hx hy => by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul hx,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hx hy) (by norm_num)]
  have h1 : ∀ d, ∑ c, w c * (ENNReal.ofReal (divLaw M m (d - divergence (restCurrent m₀ m c))) *
      ENNReal.ofReal (divLaw M m (d - divergence (restCurrent m₀ m c) + Pi.single b 1 -
        Pi.single b' 1))) ^ (1 / 2 : ℝ) ≤
      (sector m₀ w d * sector m₀ w (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ) := fun d => by
    rw [hw.sector_eq hm, hw.sector_eq hm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_)) (sum_sqrt_mul_le _ _ _)
    have hww : (w c * w c) ^ (1 / 2 : ℝ) = w c := by
      rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg (w c * w c) _ (by norm_num), hww]
    congr 4
    abel_nf
  refine le_trans ?_ (Finset.sum_le_sum fun d _ => h1 d)
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.mul_sum]
  gcongr
  rw [currentAffinity, ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _]
  set δ := divergence (restCurrent m₀ m c)
  have hsub : (Finset.univ.image fun l : Coins N M => divergence (current m l)).image (· + δ) ⊆
      Finset.univ.image fun l : Coins N M => divergence (current m₀ l) := by
    intro d hd
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd ⊢
    obtain ⟨_, ⟨c', rfl⟩, rfl⟩ := hd
    exact ⟨Choice.glue m c c', by rw [current_glue hm, divergence_add]⟩
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_image fun x _ y _ h => add_right_cancel h]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [add_sub_cancel_right, hsq _ _ (hnn _) (hnn _)]

/-- Half of the weight has a point at the tail of an edge that is not erased. -/
theorem IsLocal.sum_le_two_mul (hM : 1 ≤ M) {m : Mask N} {w : Coins N M → ℝ≥0∞} (hw : IsLocal m w)
    {e : Edge N} (he : m e = false) :
    ∑ c, w c ≤ 2 * ∑ c : Coins N M with ∃ j, c e j = false, w c := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun c : Coins N M => ∃ j, c e j = false,
    two_mul]
  refine add_le_add_right ?_ _
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (s := (Finset.univ.filter
    fun c : Coins N M => ¬∃ j, c e j = false).image fun c => Function.update c e fun _ => false) ?_)
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun c _ => hw _ _ fun e' he' => ?_
      rw [Function.update_of_ne]
      rintro rfl
      simp [he] at he'
    · intro c hc c' hc' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, not_exists, Bool.not_eq_false,
        Set.mem_setOf_eq] at hc hc'
      funext e'
      by_cases h' : e' = e
      · subst h'
        funext j
        rw [hc j, hc' j]
      · simpa [Function.update_of_ne h'] using congrFun h e'
  · intro c hc
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨c', -, rfl⟩ := hc
    exact ⟨⟨0, hM⟩, by simp⟩

end BoseGas2D.Gas.Choice
