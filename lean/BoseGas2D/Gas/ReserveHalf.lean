-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Contact
public import BoseGas2D.Gas.ReserveTorus

/-!
# The time near an obstacle, summed over many arms

The time that is counted from the start of the arm and the time that is counted from its end are treated
in the same way. The sums run over arms with separated starts and ends, and the means over ends in a cell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice

open Classical in
/-- The indices of the times between `t₀` and three quarters of the length of the arm. -/
def window (t₀ h : ℝ) (j : ℕ) : Finset (Fin (j + 2)) :=
  Finset.univ.filter fun k => t₀ ≤ k * h ∧ k * h ≤ 3 / 4 * ((j + 1) * h)

/-- The part of the occupation that is counted from the start. -/
def halfOcc (t₀ L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) : ℝ :=
  ∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ * Real.exp (-torusNorm L (l k - linePoint j a z k) ^ 2 / (C * (k * h)))

theorem linePoint_rev (j : ℕ) (a z : Plane) (k : Fin (j + 2)) :
    linePoint j z a (k.rev : Fin (j + 2)) = linePoint j a z k := by
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ((k.rev : Fin (j + 2)) : ℝ) = j + 1 - k := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  unfold linePoint
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp
  ring

theorem occupation_eq (ρ ε L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) :
    occupation ρ ε L h C a z l = halfOcc (ρ ^ (-1 + ε)) L h C a z l +
      halfOcc (ρ ^ (-1 + ε)) L h C z a fun k => l k.rev := by
  unfold occupation halfOcc window
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ((k.rev : Fin (j + 2)) : ℝ) = j + 1 - k := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((j : ℝ) + 1 - (k.rev : Fin (j + 2))) = k := by rw [h1]; ring
  simp only [Fin.revPerm_apply, h2]
  rw [← linePoint_rev j a z k.rev, Fin.rev_rev]

theorem occupation_symm (ρ ε L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) :
    occupation ρ ε L h C a z l = occupation ρ ε L h C z a fun k => l k.rev := by
  rw [occupation_eq, occupation_eq, add_comm]
  simp only [Fin.rev_rev]

theorem halfOcc_nonneg (t₀ L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) :
    0 ≤ halfOcc t₀ L h C a z l :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem occupation_nonneg (ρ ε L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) :
    0 ≤ occupation ρ ε L h C a z l := by
  rw [occupation_eq]
  exact add_nonneg (halfOcc_nonneg ..) (halfOcc_nonneg ..)

theorem measurable_halfOcc (t₀ L h C : ℝ) {j : ℕ} (l : Fin (j + 2) → Plane) :
    Measurable fun p : Plane × Plane => halfOcc t₀ L h C p.1 p.2 l := by
  unfold halfOcc linePoint
  fun_prop

theorem measurable_occupation (ρ ε L h C : ℝ) {j : ℕ} (l : Fin (j + 2) → Plane) :
    Measurable fun p : Plane × Plane => occupation ρ ε L h C p.1 p.2 l := by
  simp_rw [occupation_eq]
  have h1 := measurable_halfOcc (ρ ^ (-1 + ε)) L h C l
  have h2 := measurable_halfOcc (ρ ^ (-1 + ε)) L h C fun k => l k.rev
  have h3 := h2.comp measurable_swap
  exact h1.add h3

/-! ### Sums over the times -/

theorem sum_inv_Icc_le {a : ℕ} (ha : 1 ≤ a) : ∀ n, a ≤ n →
    ∑ k ∈ Finset.Icc a n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n / a) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine fun n hn => Nat.le_induction ?_ (fun n hn ih => ?_) n hn
  · rw [Finset.Icc_self, Finset.sum_singleton, div_self (by positivity), Real.log_one, add_zero]
    exact inv_le_one_of_one_le₀ ha'
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) / n) := by
      have h2 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ) / n)
      refine le_trans (le_of_eq ?_) h2
      push_cast
      field_simp
      ring
    have h3 : Real.log ((n + 1 : ℕ) / a) = Real.log ((n + 1 : ℕ) / n) + Real.log (n / a) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [h3]
    linarith

theorem sum_window_inv_le {t₀ h : ℝ} {j : ℕ} (hh : 0 < h) (ht : 0 < t₀) (h1 : t₀ ≤ (j + 1) * h) :
    ∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ ≤ 1 + Real.log ((j + 1) * h / t₀) := by
  set a := ⌈t₀ / h⌉₊ with ha
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have ha2 : t₀ / h ≤ a := Nat.le_ceil _
  have ha3 : a ≤ j + 1 := Nat.ceil_le.2 (by rw [div_le_iff₀ hh]; push_cast; exact h1)
  have h2 : ∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ = ∑ k ∈ (window t₀ h j).map Fin.valEmbedding, (k : ℝ)⁻¹ := by
    rw [Finset.sum_map]; rfl
  have h3 : (window t₀ h j).map Fin.valEmbedding ⊆ Finset.Icc a (j + 1) := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hk
    simp only [window, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ?_, ?_⟩
    · rw [div_le_iff₀ hh]; exact hk'.1
    · have := k'.isLt
      simp only [Fin.valEmbedding_apply]
      omega
  rw [h2]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => by positivity).trans
    ((sum_inv_Icc_le ha1 _ ha3).trans ?_)
  have ha4 : (0 : ℝ) < a := by exact_mod_cast ha1
  refine add_le_add le_rfl (Real.log_le_log (by positivity) ?_)
  push_cast
  rw [div_le_div_iff₀ ha4 ht]
  rw [div_le_iff₀ hh] at ha2
  have : (0 : ℝ) < j + 1 := by positivity
  nlinarith

theorem mem_window_pos {t₀ h : ℝ} {j : ℕ} (hh : 0 < h) (ht : 0 < t₀) {k : Fin (j + 2)}
    (hk : k ∈ window t₀ h j) : (0 : ℝ) < k ∧ (k : ℝ) / (j + 1) ≤ 3 / 4 := by
  simp only [window, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  refine ⟨?_, ?_⟩
  · by_contra h1
    push Not at h1
    nlinarith [hk.1]
  · rw [div_le_iff₀ (by positivity)]
    have := hk.2
    rw [← mul_assoc] at this
    exact le_of_mul_le_mul_right this hh

/-- The sum over the times of a bound that is linear in the time. -/
theorem sum_window_le {t₀ h : ℝ} {j : ℕ} (hh : 0 < h) (ht : 0 < t₀) (h1 : t₀ ≤ (j + 1) * h)
    {f : Fin (j + 2) → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hf : ∀ k ∈ window t₀ h j, f k ≤ A * (1 + A' * (k * h))) :
    ∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ * f k ≤
      A * (1 + Real.log ((j + 1) * h / t₀) + 2 * A' * ((j + 1) * h)) := by
  have hcard : ((window t₀ h j).card : ℝ) ≤ 2 * (j + 1) := by
    have h2 : (window t₀ h j).card ≤ j + 2 := (Finset.card_le_univ _).trans (by simp)
    have h3 : ((window t₀ h j).card : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast h2
    push_cast at h3
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  calc ∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ * f k ≤ ∑ k ∈ window t₀ h j, (A * (k : ℝ)⁻¹ + A * A' * h) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h2 := (mem_window_pos hh ht hk).1
        calc (k : ℝ)⁻¹ * f k ≤ (k : ℝ)⁻¹ * (A * (1 + A' * (k * h))) := by gcongr; exact hf k hk
          _ = _ := by field_simp
    _ = A * ∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ + (window t₀ h j).card * (A * A' * h) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * (1 + Real.log ((j + 1) * h / t₀)) + 2 * (j + 1) * (A * A' * h) := by
        gcongr
        exact sum_window_inv_le hh ht h1
    _ = _ := by ring

/-! ### Short arms with separated starts -/

theorem sum_halfOcc_short {ι : Type*} (S : Finset ι) {t₀ L h C D r : ℝ} {j : ℕ} (hL : 0 < L) (hh : 0 < h)
    (ht : 0 < t₀) (h1 : t₀ ≤ (j + 1) * h) (hC : 0 < C) (hD : 0 < D) (hr : 0 < r) (a z : ι → Plane)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (a i - a i'))
    (hz : ∀ i ∈ S, ‖z i - a i‖ ≤ D * √((j + 1) * h)) (l : Fin (j + 2) → Plane) :
    ∑ i ∈ S, halfOcc t₀ L h C (a i) (z i) l ≤
      11 * Real.exp (D ^ 2 / C) * (1 + Real.log ((j + 1) * h / t₀) + 4 * C * ((j + 1) * h) / r ^ 2) := by
  unfold halfOcc
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine (sum_window_le hh ht h1 (A := 11 * Real.exp (D ^ 2 / C)) (A' := 2 * C / r ^ 2) (by positivity)
    (by positivity) fun k hk => ?_).trans (le_of_eq (by ring))
  obtain ⟨hk0, hk1⟩ := mem_window_pos hh ht hk
  have hδ : (0 : ℝ) < (j + 1) * h := by positivity
  refine (sum_torus_gauss_le hL S a (fun i => linePoint j (a i) (z i) k) hr
    (by positivity : 0 < C * (k * h)) (d := D * √(k * h)) hsep (fun i hi => ?_) (l k)).trans
      (le_of_eq ?_)
  · unfold linePoint
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : (k : ℝ) / (j + 1) * √((j + 1) * h) ≤ √(k * h) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hδ.le]
      have h3 : (k : ℝ) / (j + 1) * (k * h) ≤ 1 * (k * h) := by gcongr; linarith
      calc ((k : ℝ) / (j + 1)) ^ 2 * ((j + 1) * h) = (k : ℝ) / (j + 1) * (k * h) := by field_simp
        _ ≤ _ := by linarith
    calc (k : ℝ) / (j + 1) * ‖z i - a i‖ ≤ (k : ℝ) / (j + 1) * (D * √((j + 1) * h)) := by
          gcongr; exact hz i hi
      _ = D * ((k : ℝ) / (j + 1) * √((j + 1) * h)) := by ring
      _ ≤ _ := by gcongr
  · have h2 : (D * √(k * h)) ^ 2 / (C * (k * h)) = D ^ 2 / C := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [h2]
    ring

/-! ### Arms with separated starts and equal ends -/

theorem sum_halfOcc_common {ι : Type*} (S : Finset ι) {t₀ L h C r : ℝ} {j : ℕ} (hL : 0 < L) (hh : 0 < h)
    (ht : 0 < t₀) (h1 : t₀ ≤ (j + 1) * h) (hC : 0 < C) (hr : 0 < r) (a z : ι → Plane)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (a i - a i'))
    (hz : ∀ i ∈ S, ∀ i' ∈ S, ∃ u, z i - z i' = period L u ∧ ‖a i - a i' - period L u‖ ≤ L / 2)
    (l : Fin (j + 2) → Plane) :
    ∑ i ∈ S, halfOcc t₀ L h C (a i) (z i) l ≤
      11 * (1 + Real.log ((j + 1) * h / t₀) + 64 * C * ((j + 1) * h) / r ^ 2) := by
  unfold halfOcc
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine (sum_window_le hh ht h1 (A := 11) (A' := 32 * C / r ^ 2) (by positivity)
    (by positivity) fun k hk => ?_).trans (le_of_eq (by ring))
  obtain ⟨hk0, hk1⟩ := mem_window_pos hh ht hk
  refine (sum_torus_gauss_le hL S (fun i => linePoint j (a i) (z i) k)
    (fun i => linePoint j (a i) (z i) k) (by positivity : 0 < r / 4)
    (by positivity : 0 < C * (k * h)) (d := 0) (fun i hi i' hi' hne => ?_) (fun i _ => by simp)
      (l k)).trans (le_of_eq ?_)
  · obtain ⟨u, hu, hu'⟩ := hz i hi i' hi'
    set θ := (k : ℝ) / (j + 1) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have e : linePoint j (a i) (z i) k - linePoint j (a i') (z i') k =
        (1 - θ) • (a i - a i' - period L u) + period L u := by
      unfold linePoint
      rw [← hθ]
      have e1 : θ • (z i - z i') = θ • period L u := by rw [hu]
      calc a i + θ • (z i - a i) - (a i' + θ • (z i' - a i')) =
            (1 - θ) • (a i - a i') + θ • (z i - z i') := by module
        _ = _ := by rw [e1]; module
    rw [e, torusNorm_add_period, torusNorm_eq_of_norm_le hL, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    · have h2 : r ≤ ‖a i - a i' - period L u‖ := by
        refine (hsep i hi i' hi' hne).trans ?_
        refine (torusNorm_le L _ (-u)).trans (le_of_eq ?_)
        rw [LoopBounds.period_neg, sub_eq_add_neg _ (period L u)]
      calc r / 4 = 1 / 4 * r := by ring
        _ ≤ _ := mul_le_mul (by linarith) h2 hr.le (by linarith)
    · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have := norm_nonneg (a i - a i' - period L u)
      nlinarith
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero]
    field_simp
    ring

/-! ### The mean over the starts in a cell -/

theorem lintegral_halfOcc_start {t₀ L h C s : ℝ} {j : ℕ} (hs : 0 < s) (hL : 20 * s ≤ L) (hh : 0 < h)
    (ht : 0 < t₀) (hC : 0 < C) (q : Fin 2 → ℤ) (a : Plane) (l : Fin (j + 2) → Plane) :
    ∫⁻ z in planeBox s q, ENNReal.ofReal (halfOcc t₀ L h C z a l) ≤
      ENNReal.ofReal (104 * C * ((j + 1) * h)) := by
  unfold halfOcc
  have h1 : ∀ z : Plane, ENNReal.ofReal (∑ k ∈ window t₀ h j, (k : ℝ)⁻¹ *
      Real.exp (-torusNorm L (l k - linePoint j z a k) ^ 2 / (C * (k * h)))) =
      ∑ k ∈ window t₀ h j, ENNReal.ofReal ((k : ℝ)⁻¹) * ENNReal.ofReal (Real.exp (-torusNorm L
        (l k - ((k : ℝ) / (j + 1)) • a - (1 - (k : ℝ) / (j + 1)) • z) ^ 2 / (C * (k * h)))) := fun z => by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    have e : l k - linePoint j z a k =
        l k - ((k : ℝ) / (j + 1)) • a - (1 - (k : ℝ) / (j + 1)) • z := by unfold linePoint; module
    rw [e]
  simp_rw [h1]
  rw [lintegral_finset_sum _ fun k _ => by fun_prop]
  have h2 : ∀ k ∈ window t₀ h j, ∫⁻ z in planeBox s q, ENNReal.ofReal ((k : ℝ)⁻¹) *
      ENNReal.ofReal (Real.exp (-torusNorm L (l k - ((k : ℝ) / (j + 1)) • a -
        (1 - (k : ℝ) / (j + 1)) • z) ^ 2 / (C * (k * h)))) ≤ ENNReal.ofReal (52 * C * h) := fun k hk => by
    obtain ⟨hk0, hk1⟩ := mem_window_pos hh ht hk
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal ((k : ℝ)⁻¹) * ENNReal.ofReal (52 * (C * (k * h))) := by
          gcongr
          refine lintegral_torus_gauss_le hs hL (by positivity) (by linarith) ?_ q _
          have : 0 ≤ (k : ℝ) / (j + 1) := by positivity
          linarith
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (window t₀ h j).card ≤ j + 2 := (Finset.card_le_univ _).trans (by simp)
  have h4 : ((window t₀ h j).card : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast h3
  push_cast at h4
  have h5 : (0 : ℝ) ≤ j := by positivity
  calc _ ≤ (2 * ((j : ℝ) + 1)) * (52 * C * h) := by gcongr; linarith
    _ = _ := by ring

end BoseGas2D.Gas.Reserve
