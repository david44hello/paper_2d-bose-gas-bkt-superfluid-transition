-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReserveMean

/-!
# Candidates with a small total loss are strongly good
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice
open Planar (Dir)

variable {v : ℝ → ℝ≥0∞} {ρ ε L h c₀ C₀ R C₁ e r : ℝ} {k n j' : ℕ} [NeZero k]
  {P Q : Fin n → Fin (j' + 1) → Plane} {b : Fin n → Plane} {x : Fin 2 → ZMod k}

theorem cellStep_mem (d : Dir) (c : Bool) (l : Fin 2) : 0 ≤ cellStep d c l ∧ cellStep d c l ≤ 1 := by
  cases d <;> cases c <;> fin_cases l <;> simp [cellStep]

/-- The points of the next cells are close to the anchor. -/
theorem norm_sub_le_of_mem_nextCell {s : ℝ} (hs : 0 < s) {p z : Plane} {d : Dir} {c : Bool}
    (hz : z ∈ planeBox s (nextCell s p d c)) : ‖z - p‖ ≤ 3 * s := by
  have h1 : ∀ l, (z l - p l) ^ 2 ≤ (2 * s) ^ 2 := fun l => by
    have h2 := hz l
    have h3 := cellStep_mem d c l
    have h4 := Int.floor_le (p l / s)
    have h5 := Int.lt_floor_add_one (p l / s)
    rw [le_div_iff₀ hs] at h4
    rw [div_lt_iff₀ hs] at h5
    simp only [nextCell, squareOf, Pi.add_apply, mem_Ico] at h2
    push_cast at h2
    have h6 : (0 : ℝ) ≤ cellStep d c l := by exact_mod_cast h3.1
    have h7 : (cellStep d c l : ℝ) ≤ 1 := by exact_mod_cast h3.2
    refine sq_le_sq' ?_ ?_ <;> nlinarith [mul_nonneg hs.le h6, mul_le_mul_of_nonneg_left h7 hs.le]
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  have := h1 0
  have := h1 1
  nlinarith [sq_nonneg s]

open Classical in
/-- The points of a cell that are close to a middle point of another leg have a small area. -/
theorem volume_excluded_le (hL : 0 < L) (hr0 : 0 < r) (hrs : r ≤ L / k) (Q₀ : Fin n → Plane) {i : Fin n}
    {p : Plane} (hp : boxOf L k p = x) {M : ℝ} (hM : 0 ≤ M)
    (hcount : ∀ y ∈ boxNear 200 {x}, ((Finset.univ.filter fun i => boxOf L k (Q₀ i) = y).card : ℝ) ≤ M)
    (d : Dir) (c : Bool) :
    volume {z | z ∈ planeBox (L / k) (nextCell (L / k) p d c) ∧
      ∃ i', i' ≠ i ∧ torusNorm L (z - Q₀ i') ≤ r} ≤ ENNReal.ofReal (1936 * M * r ^ 2) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le
  have hs : 0 < L / k := by positivity
  have hsL : L / k ≤ L := div_le_self hL.le hk
  set A := Finset.univ.filter fun i' => boxOf L k (Q₀ i') ∈ boxNear 5 {x} ∧ i' = i' with hA
  have hcard : (A.card : ℝ) ≤ 121 * M := by
    have h1 := card_near_le (L := L) Q₀ (fun i' => i' = i') 5 x hM fun y hy => by
      simpa using hcount y (Removal.boxNear_mono (by norm_num) _ hy)
    have h2 : ((2 * (5 : ℕ) + 1) ^ 2 * M : ℝ) = 121 * M := by norm_num
    rw [h2] at h1
    convert! h1
  have hsub : {z | z ∈ planeBox (L / k) (nextCell (L / k) p d c) ∧
      ∃ i', i' ≠ i ∧ torusNorm L (z - Q₀ i') ≤ r} ⊆
      ⋃ i' ∈ A, {z | z - corner (L / k) (nextCell (L / k) p d c) ∈ cell L ∧
        torusNorm L (z - Q₀ i') ≤ r} := by
    rintro z ⟨hz, i', _, hi'⟩
    refine mem_biUnion (x := i') ?_ ⟨cell_mono hsL (mem_planeBox_iff.1 hz), hi'⟩
    have h1 := norm_sub_le_of_mem_nextCell hs hz
    have h2 : torusNorm L (Q₀ i' - p) < (5 : ℕ) * (L / k) := by
      calc torusNorm L (Q₀ i' - p) = torusNorm L ((Q₀ i' - z) + (z - p)) := by congr 1; abel
        _ ≤ torusNorm L (Q₀ i' - z) + ‖z - p‖ := torusNorm_triangle _ _ _
        _ ≤ L / k + 3 * (L / k) := by
            rw [torusNorm_sub_comm]
            exact add_le_add (hi'.trans hrs) h1
        _ < _ := by push_cast; linarith
    have h3 := mem_boxNear_of_norm hL (r := 0) (x := x) (by rw [hp]; exact self_mem_boxNear 0 x) h2
    simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, and_true, mem_setOf_eq]
    exact h3
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ i' ∈ A, volume {z | z - corner (L / k) (nextCell (L / k) p d c) ∈ cell L ∧
        torusNorm L (z - Q₀ i') ≤ r} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i' ∈ A, ENNReal.ofReal (16 * r ^ 2) :=
        Finset.sum_le_sum fun i' _ => volume_near_le hL hr0 _ _
    _ = ENNReal.ofReal (A.card * (16 * r ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 16 * r ^ 2)]

/-- The mean over one of the cells is a part of the total loss. -/
theorem cell_le_totalLoss (i : Fin n) (dd : Dir) (c : Bool) :
    ENNReal.ofReal (((L / k) ^ 2)⁻¹) * ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
      ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z) ≤ totalLoss ρ ε L h C₁ e P Q b x i := by
  have h1 : ∀ (f : Dir × Bool → ℝ≥0∞) (a : ℝ≥0∞), f (dd, c) ≤ a + ∑ dc, f dc := fun f a =>
    (Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ (dd, c))).trans le_add_self
  exact h1 (fun dc => ENNReal.ofReal (((L / k) ^ 2)⁻¹) *
    ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dc.1 dc.2),
      ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z)) _

/-- A function with a small mean over a region is small on most of it. -/
theorem le_volume_of_mean {A Good Ex : Set Plane} {f : Plane → ℝ≥0∞} {a η ν : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hην : 5 * η ≤ ν) (hA : volume A = ENNReal.ofReal a) (hf : Measurable f)
    (h1 : ENNReal.ofReal a⁻¹ * ∫⁻ z in A, f z ≤ ENNReal.ofReal (2 * η))
    (hEx : volume Ex ≤ ENNReal.ofReal (η * a))
    (hsub : ∀ z ∈ A, z ∉ Ex → f z < ENNReal.ofReal (1 / 2) → z ∈ Good) :
    ENNReal.ofReal ((1 - ν) * a) ≤ volume Good := by
  have h2 : ∫⁻ z in A, f z ≤ ENNReal.ofReal (2 * η * a) := by
    calc ∫⁻ z in A, f z = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ * ∫⁻ z in A, f z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal (2 * η) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul ha.le, mul_comm]
  set Bad := {z | ENNReal.ofReal (1 / 2) ≤ f z} with hBad
  have hBm : MeasurableSet Bad := measurableSet_le measurable_const hf
  have h3 : volume (Bad ∩ A) ≤ ENNReal.ofReal (4 * η * a) := by
    have h4 := (mul_meas_ge_le_lintegral (μ := volume.restrict A) hf (ENNReal.ofReal (1 / 2))).trans h2
    rw [Measure.restrict_apply hBm] at h4
    calc volume (Bad ∩ A) = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * volume (Bad ∩ A)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * η * a) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  have h5 : A ⊆ Good ∪ (Ex ∪ Bad ∩ A) := by
    intro z hz
    by_cases hz1 : z ∈ Ex
    · exact Or.inr (Or.inl hz1)
    by_cases hz2 : z ∈ Bad
    · exact Or.inr (Or.inr ⟨hz2, hz⟩)
    exact Or.inl (hsub z hz hz1 (not_le.1 hz2))
  have h6 : ENNReal.ofReal a ≤ volume Good + ENNReal.ofReal (5 * η * a) := by
    calc ENNReal.ofReal a = volume A := hA.symm
      _ ≤ volume Good + (volume Ex + volume (Bad ∩ A)) :=
        (measure_mono h5).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
      _ ≤ volume Good + (ENNReal.ofReal (η * a) + ENNReal.ofReal (4 * η * a)) :=
        add_le_add le_rfl (add_le_add hEx h3)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  calc ENNReal.ofReal ((1 - ν) * a) ≤ ENNReal.ofReal (a - 5 * η * a) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_right hην ha.le]
    _ = ENNReal.ofReal a - ENNReal.ofReal (5 * η * a) := ENNReal.ofReal_sub _ (by positivity)
    _ ≤ volume Good := tsub_le_iff_right.2 h6

/-- **Strongly good legs.** -/
theorem isStrong_of_totalLoss (hv : IsRepulsive v) (hR : ∀ r, R < r → v r = 0)
    (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (m : ℕ) {d η ν : ℝ} {i : Fin n}
    (hr : guardRadius ρ ≤ r) (hd : d ≤ L / k / 4) (hi : IsCandidate L r d P Q b x i)
    (hreg : ∀ i', Visits L 150 x (withEnd (P i') (Q i' 0)) →
      IsRegularArm ρ ε c₀ C₀ h (withEnd (P i') (Q i' 0)))
    (hreg' : ∀ i', Visits L 150 x (withEnd (Q i') (b i')) →
      IsRegularArm ρ ε c₀ C₀ h (withEnd (Q i') (b i')))
    (hη : 0 < η) (hη1 : 4 * η ≤ 1) (hην : 5 * η ≤ ν)
    (htot : totalLoss ρ ε L h C₁ e P Q b x i ≤ ENNReal.ofReal (2 * η))
    (hexcl : ∀ (dd : Dir) (c : Bool), volume {z | z ∈ planeBox (L / k) (nextCell (L / k) (P i 0) dd c) ∧
      ∃ i', i' ≠ i ∧ torusNorm L (z - Q i' 0) ≤ guardRadius ρ} ≤ ENNReal.ofReal (η * (L / k) ^ 2)) :
    IsStrong v L h m (L / k) (guardRadius ρ) ν P Q b i := by
  have hs := H.side_pos
  have g1 := hi.last
  have g2 := hi.middle
  refine ⟨⟨fun k' => ?_, fun k' => ?_⟩, fun i' hi' => ⟨?_, ?_⟩, ?_, fun dd c => ?_⟩
  · linarith [hi.first k']
  · linarith [hi.second k']
  · exact hr.trans_lt (hi.isolated_first i' hi')
  · exact hr.trans_lt (hi.isolated_last i' hi')
  · refine passesTests_of_loss hv hR H m hr hi hreg hreg' (by linarith) (by linarith)
      (fun i' hi' => hr.trans_lt (hi.isolated_middle i' hi')) ?_
    have h1 : ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i (Q i 0)) ≤ ENNReal.ofReal (2 * η) := by
      refine le_trans ?_ htot
      unfold totalLoss
      exact le_self_add
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    linarith
  · refine le_volume_of_mean (by positivity) hη hην (volume_planeBox hs _) (measurable_ofReal_loss H i)
      ((cell_le_totalLoss i dd c).trans htot) (hexcl dd c) fun z hz hz1 hz2 => ⟨hz, ?_⟩
    have h6 := norm_sub_le_of_mem_nextCell hs hz
    refine passesTests_of_loss hv hR H m hr hi hreg hreg' (by linarith) ?_ (fun i' hi' => ?_) ?_
    · calc ‖b i - z‖ = ‖((b i - Q i 0) + (Q i 0 - P i 0)) - (z - P i 0)‖ := by congr 1; abel
        _ ≤ (‖b i - Q i 0‖ + ‖Q i 0 - P i 0‖) + ‖z - P i 0‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
    · by_contra h7
      exact hz1 ⟨hz, i', hi', not_lt.1 h7⟩
    · exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hz2).le

/-- **Markov.** At least half of the candidates have at most twice the mean. -/
theorem half_card_le {ι : Type*} (S : Finset ι) (F : ι → ℝ≥0∞) {η : ℝ} (hη : 0 < η)
    [DecidablePred fun i => F i ≤ ENNReal.ofReal (2 * η)]
    (h : ∑ i ∈ S, F i ≤ ENNReal.ofReal (η * S.card)) :
    (S.card : ℝ) / 2 ≤ (S.filter fun i => F i ≤ ENNReal.ofReal (2 * η)).card := by
  set T := S.filter fun i => ¬F i ≤ ENNReal.ofReal (2 * η) with hT
  have h1 : ENNReal.ofReal (T.card * (2 * η)) ≤ ENNReal.ofReal (η * S.card) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum T F _ fun i hi => ?_).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans h)
    exact (not_le.1 (Finset.mem_filter.1 hi).2).le
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : ((S.filter fun i => F i ≤ ENNReal.ofReal (2 * η)).card : ℝ) + T.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) fun i => F i ≤ ENNReal.ofReal (2 * η)
  have h3 : (T.card : ℝ) * 2 ≤ S.card := by
    refine le_of_mul_le_mul_right ?_ hη
    linarith
  linarith

end BoseGas2D.Gas.Reserve
