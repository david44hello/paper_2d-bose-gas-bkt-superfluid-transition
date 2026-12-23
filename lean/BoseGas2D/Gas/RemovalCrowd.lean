-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.RemovalColour
import BoseGas2D.Gas.RemovalScale
import BoseGas2D.Gas.RemovalStep
import BoseGas2D.Gas.RemovalShift
import BoseGas2D.Gas.RemovalEnergy
import BoseGas2D.Gas.RemovalSums

/-!
# No large crowds

A strong field on the configurations with very many particles in one box changes the partition function by
a factor that does not depend on the strength of the field.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

theorem card_near_zero_le (k : ℕ) [NeZero k] :
    ((boxNear 2 ({0} : Finset (Fin 2 → ZMod k))).card : ℝ) ≤ 25 := by
  have h := card_boxNear_le 2 ({0} : Finset (Fin 2 → ZMod k))
  rw [Finset.card_singleton] at h
  exact_mod_cast h

/-- **No large crowds.** The constant `C` does not depend on the strength `Λ` of the field. -/
theorem exists_crowd_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Λ, 0 ≤ Λ →
    ∃ H K ρ₁ : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k : ℕ) [NeZero k], L₁ ≤ L → 1 ≤ m →
        (n : ℝ) ≤ 4 * ρ * L ^ 2 → K ≤ (L / k) ^ 2 * energyScale ρ →
          fieldTrace v L T m n (fun X => Λ * energyScale ρ *
            if H * (ρ * (L / k) ^ 2) ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0) ≤
            Real.exp (C * (energyScale ρ / T * (ρ * (L / k) ^ 2))) * fieldTrace v L T m n 0 := by
  obtain ⟨C₀, hC₀, hcol⟩ := exists_colour_bound hv.measurable
  obtain ⟨C₁, ρa, hC₁, hρa, hins⟩ := exists_insertion_bound hv
  obtain ⟨CF, KF, ρb, hCF, hKF, hρb, hfield⟩ := exists_field_bound hv 1 zero_le_one
  obtain ⟨C₂, hC₂, hideal⟩ := exists_ideal
  obtain ⟨c, hc, hscale⟩ := exists_scale hv
  set Ha := 2 * (0 + (1 + C₁) + 1) / c with hHa
  have hHa0 : 0 < Ha := by positivity
  obtain ⟨ρc, hρc, hsa⟩ := hscale Ha hHa0
  refine ⟨50 * c * Ha ^ 2 + 25 * CF + 25 * C₂ + 1, by
    have : 0 ≤ 50 * c * Ha ^ 2 + 25 * CF + 25 * C₂ := by positivity
    linarith, fun Λ hΛ => ?_⟩
  set Hb := 2 * (Λ + (2 + C₁) + 1) / c with hHb
  have hHb0 : 0 < Hb := by positivity
  obtain ⟨ρd, hρd, hsb⟩ := hscale Hb hHb0
  set H := 50 * c * Hb ^ 2 + 1 with hH
  have hH1 : 1 ≤ H := by
    have : 0 ≤ 50 * c * Hb ^ 2 := by positivity
    linarith
  refine ⟨H, max KF (max C₀ 1), min (Real.exp (-Real.exp 1)) (min (min ρa ρb) (min ρc ρd)), hH1,
    le_max_of_le_right (le_max_right _ _), by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  simp only [lt_min_iff] at hρ1
  obtain ⟨h0, ⟨ha, hb⟩, h3, h4⟩ := hρ1
  obtain ⟨hu, hTu, huρ⟩ := low_facts le_rfl hρ h0 hT
  rw [one_mul] at hTu huρ
  have hT0 : 0 < T := hT.1
  obtain ⟨L₁, hL₁, hins⟩ := hins ρ T hρ ha hT
  obtain ⟨L₂, hL₂, hfield⟩ := hfield ρ T hρ hb hT
  refine ⟨max L₁ L₂, by positivity, fun L m n k _ hL hm hn hK => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 0 < L / k := by positivity
  set u := energyScale ρ with hudef
  set A := (L / k) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hKF' : KF ≤ A * u := (le_max_left _ _).trans hK
  have hC₀' : C₀ ≤ A * u := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hAu : 1 ≤ A * u := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨sa, hsa0, hsa2, hloca⟩ := hsa ρ hρ h3 hu L k hL0 hAu
  obtain ⟨sb, hsb0, hsb2, hlocb⟩ := hsb ρ hρ h4 hu L k hL0 hAu
  -- the field
  let g : ℕ → ℝ := fun j => Λ * u * if H * (ρ * A) ≤ j then (j : ℝ) else 0
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    simp only [g]
    split_ifs <;> positivity
  have hgm : Monotone g := fun i j hij => by
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with e1 e2
    · exact hij'
    · exact absurd (e1.trans hij') e2
    · positivity
    · exact le_rfl
  have hgn : ∀ j, g j ≤ Λ * u * j := fun j => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs
    · exact le_rfl
    · positivity
  let W : ∀ i, (Fin i → Plane) → ℝ := fun i X => g (boxCount L k {0} X)
  have hW : ∀ i, IsPotential L (W i) := fun i => isPotential_comp_boxCount hL0 k {0} i g
  obtain ⟨D, hDm, hDp, hD, hcol⟩ := hcol L u (1 / T) m n k {0} W hL0 (by positivity)
    (by rw [div_le_iff₀ hA0]; linarith) hW (fun i e X he h => by
      refine hgm ?_
      unfold boxCount
      have h5 : (Finset.univ.filter fun a => boxOf L k (X a) ∈ ({0} : Finset (Fin 2 → ZMod k))) ⊆
          (Finset.univ.filter fun b => boxOf L k ((X ∘ e) b) ∈
            ({0} : Finset (Fin 2 → ZMod k))).image e := fun a ha => by
        have ha' := (Finset.mem_filter.1 ha).2
        by_cases hr : a ∈ range e
        · obtain ⟨b, rfl⟩ := hr
          exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩, rfl⟩
        · exact absurd ha' (h a hr)
      exact (Finset.card_le_card h5).trans Finset.card_image_le)
  set N := boxNear 2 ({0} : Finset (Fin 2 → ZMod k)) with hN
  have hN25 : (N.card : ℝ) ≤ 25 := card_near_zero_le k
  have hNn : N.Nonempty := (Finset.singleton_nonempty _).mono (subset_boxNear 2 _)
  have hν : (N.card : ℝ) * (ρ * A) ≤ 25 * (ρ * A) := by gcongr
  set E := u / T * (ρ * A) with hE
  have hE0 : 0 < E := by positivity
  have hZ : ∀ j, 0 < fieldTrace v L T m j 0 := fun j =>
    fieldTrace_pos hv.measurable hL0 hT0 m j (isPotential_const L j 0)
  have hnn : (n : ℝ) ≤ 8 * ρ * L ^ 2 := by nlinarith [mul_pos hρ (pow_pos hL0 2)]
  -- the outside
  have hout : ∀ i ∈ Finset.range (n + 1),
      boseTrace L (n - i) (fun X => energy v L m X - u * boxCount L k N X) (1 / T) ≤
        Real.exp (1 / T * (C₁ * u) * i) * (Real.exp (25 * CF * E) * fieldTrace v L T m n 0) := by
    intro i hi
    have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
    have e1 := hfield L m (n - i) k N ((le_max_right _ _).trans hL) hm
      ((by exact_mod_cast Nat.sub_le n i : ((n - i : ℕ) : ℝ) ≤ n).trans hn) (NeZero.pos k) hKF' hNn
    simp only [one_mul] at e1
    have e2 := fieldTrace_sub_le (T := T) (v := v) (m := m) (A := C₁ * u / T)
      (fun j hj => hins L m j ((le_max_left _ _).trans hL) hj) hnn hin
    have e3 : CF * u / T * (ρ * N.card * A) ≤ 25 * CF * E := by
      calc _ = CF * (u / T) * (N.card * (ρ * A)) := by ring
        _ ≤ CF * (u / T) * (25 * (ρ * A)) := by gcongr
        _ = _ := by rw [hE]; ring
    calc _ ≤ Real.exp (CF * u / T * (ρ * N.card * A)) * fieldTrace v L T m (n - i) 0 := e1
      _ ≤ Real.exp (25 * CF * E) * (Real.exp (C₁ * u / T * i) * fieldTrace v L T m n 0) := by
          have := (hZ (n - i)).le
          gcongr
      _ = _ := by
          rw [show C₁ * u / T * i = 1 / T * (C₁ * u) * i by ring]
          ring
  -- the inside
  have hinn : ∀ i ∈ Finset.range (n + 1),
      boseRegion L i D (fun X => energy v L m X - W i X - u * i) (1 / T) ≤
        ENNReal.ofReal (Real.exp (50 * c * Ha ^ 2 * E)) *
          (ENNReal.ofReal (Real.exp (-(1 / T * (C₁ * u) * i))) *
            (ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 (1 / T / 2))) := by
    intro i _
    by_cases hi : H * (ρ * A) ≤ i
    · have e1 := region_le hv.measurable (Λ := Λ) (b := 2 + C₁) (q := u) (a := (1 + C₁) * u) hL0 hT0
        hTu hc hHb0 (by rw [hHb]; field_simp; exact le_rfl) (by ring) hsb0 hsb2 (hlocb m hm i) (hW i)
        (fun X => (hgm (boxCount_le L k {0} X)).trans (hgn i)) hD hν
      refine e1.trans (exp_mul_mono ?_ _)
      have e2 : u / T * (50 * c * Hb ^ 2 * (ρ * A)) ≤ u / T * i := by
        gcongr
        refine le_trans ?_ hi
        gcongr
        linarith
      have e3 : 0 ≤ 50 * c * Ha ^ 2 * E := by positivity
      calc _ = u / T * (50 * c * Hb ^ 2 * (ρ * A)) - u / T * i + -(1 / T * (C₁ * u) * i) := by ring
        _ ≤ _ := by linarith
    · have e0 : ∀ X, W i X = 0 := fun X => by
        have e1 : ¬ H * (ρ * A) ≤ boxCount L k {0} X := fun h => hi (h.trans (by
          exact_mod_cast boxCount_le L k {0} X))
        simp only [W, g, ite_eq_right e1, mul_zero]
      have e1 := region_le hv.measurable (Λ := 0) (b := 1 + C₁) (q := u) (a := C₁ * u) hL0 hT0
        hTu hc hHa0 (by rw [hHa]; field_simp; exact le_rfl) (by ring) hsa0 hsa2 (hloca m hm i) (hW i)
        (fun X => by rw [e0]; simp) hD hν
      refine e1.trans (le_of_eq ?_)
      rw [show 2 * c * Ha ^ 2 * (u / T * (25 * (ρ * A))) = 50 * c * Ha ^ 2 * E by rw [hE]; ring]
  -- the ideal gas
  have hid : ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-i)) *
      boseRegion L i D 0 (1 / T / 2) ≤ ENNReal.ofReal (Real.exp (25 * C₂ * E)) := by
    refine (hideal L T u k D N hL0 hT0 hTu hAu hDm hDp hD (n + 1)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have e1 : u ≤ u / T * ρ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
      gcongr
      exact hTu.trans huρ
    calc C₂ * (N.card * A * u) ≤ C₂ * (25 * A * (u / T * ρ)) := by gcongr
      _ = _ := by rw [hE]; ring
  have key := sum_combine (by have := (hZ n).le; positivity) hinn hout hid hcol
  refine key.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hZ n).le
  linarith

end BoseGas2D.Gas.Removal
