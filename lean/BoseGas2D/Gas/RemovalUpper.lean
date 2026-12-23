-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.RemovalScale
public import BoseGas2D.Gas.RemovalStep
import BoseGas2D.Gas.RemovalShift
import BoseGas2D.Gas.RemovalEnergy
import BoseGas2D.Gas.RemovalSums
import BoseGas2D.Gas.RemovalBlock
import BoseGas2D.Gas.RemovalThree
import BoseGas2D.Gas.RemovalInside
import BoseGas2D.Gas.RemovalRecombine

/-!
# Taking particles out of a full box

A field on the configurations with many particles in one box is bounded from above. The particles in a thin
frame around the box are dropped, and particles inside are taken away, where each of them had an energy of
the order `u`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

/-- The ideal gas of `r` particles, from the sum over all numbers. -/
theorem single_le {S : ℕ → ℝ≥0∞} {G : ℝ} (r : ℕ)
    (h : ∑ i ∈ Finset.range (r + 1), ENNReal.ofReal (Real.exp (-i)) * S i ≤
      ENNReal.ofReal (Real.exp G)) : S r ≤ ENNReal.ofReal (Real.exp (r + G)) := by
  have h1 := (Finset.single_le_sum (f := fun i : ℕ => ENNReal.ofReal (Real.exp (-i)) * S i)
    (fun i _ => bot_le) (Finset.self_mem_range_succ r)).trans h
  have h2 : ENNReal.ofReal (Real.exp r) * ENNReal.ofReal (Real.exp (-r)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc S r = ENNReal.ofReal (Real.exp r) * (ENNReal.ofReal (Real.exp (-r)) * S r) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp r) * ENNReal.ofReal (Real.exp G) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

theorem exp_swap (x y : ℝ) (S : ℝ≥0∞) : ENNReal.ofReal (Real.exp x) *
    (S * ENNReal.ofReal (Real.exp y)) = ENNReal.ofReal (Real.exp (x + y)) * S := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **The upper bound**, with all scales given. `A` is the area of the box, which is divided into `n₀²`
boxes. -/
theorem upper_core {v : ℝ → ℝ≥0∞} (hv : Measurable v) {R C₀ C₁ C₂ CF c Hm ϑ δ : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ r, R < r → v r = 0) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCF : 0 < CF) (hc : 0 < c)
    (hHm : 0 < Hm) (hHm1 : 2 * (C₁ + 3) ≤ c * Hm) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hϑ2 : ϑ ≤ c * (1 / 1600) / 4) (hϑ3 : ϑ * CF * 3025 ≤ δ / 3) {c₆ : ℝ} (hc₆ : 0 ≤ c₆)
    (hc₆1 : c₆ ≤ 1) (hc₆2 : c₆ ≤ c * (1 / 1600) / 8) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hn₀δ : (448 * c * Hm ^ 2 + 224 * C₂) / n₀ ≤ δ / 3)
    (hcol : ∀ (L q t : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k)) (g : ℕ → ℝ),
      Monotone g → 0 < L → 0 < t → C₀ / (L / k) ^ 2 ≤ q → ∃ D₀ D₁ D₂ : Set Plane, MeasurableSet D₀ ∧
        MeasurableSet D₁ ∧ MeasurableSet D₂ ∧
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D₀ ↔ x ∈ D₀) ∧
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D₁ ↔ x ∈ D₁) ∧
        (∀ x ∈ D₀, boxOf L k x ∈ boxNear 2 B) ∧
        (∀ x ∈ D₁, boxOf L k x ∈ boxNear 2 (boxNear 5 B) \ B) ∧
        (∀ x ∈ D₂, boxOf L k x ∉ boxNear 5 B) ∧
        ENNReal.ofReal (boseTrace L n (fun X => energy v L m X - g (boxCount L k B X)) t) ≤
          ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun j => j.1 + j.2 ≤ n,
            boseRegion L j.1 D₀ (fun X => energy v L m X -
              q * boxCount L k (boxNear 2 (boxNear 5 B)) X - g j.1) t *
            boseRegion L j.2 D₁ (fun X => energy v L m X - 0 - q * j.2) t *
            boseRegion L (n - j.1 - j.2) D₂ (fun X => energy v L m X -
              q * boxCount L k (boxNear 2 (boxNear 5 B)) X) t)
    (hideal : ∀ (L T u : ℝ) (k : ℕ) [NeZero k] (D : Set Plane)
      (N : Finset (Fin 2 → ZMod k)), 0 < L → 0 < T → T ≤ u → 1 ≤ (L / k) ^ 2 * u → MeasurableSet D →
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) → (∀ x ∈ D, boxOf L k x ∈ N) → ∀ n : ℕ,
          ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 (1 / T / 2) ≤
            ENNReal.ofReal (Real.exp (C₂ * (N.card * (L / k) ^ 2 * u))))
    {L T u ρ μ : ℝ} {m n k r₀ s sm : ℕ} [NeZero k] (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (hu : 0 < u)
    (hTu : T ≤ u) (huρ : u ≤ ρ) (hTu8 : 8 / (c * (1 / 1600)) * T ≤ u) (hTδ : 75 * C₂ / δ * T ≤ ρ)
    (hδ : 0 < δ) (hRu : (R + 1) ^ 2 * u ≤ 1) (hk1 : 1 ≤ (L / (k * n₀ : ℕ)) ^ 2 * u)
    (hkC : C₀ ≤ ϑ * ((L / (k * n₀ : ℕ)) ^ 2 * u))
    (hs : 0 < s) (hs2 : (s : ℝ) ^ 2 ≤ 4 * (1 / 1600) * ρ * (L / (k * n₀ : ℕ)) ^ 2)
    (hloc : ∀ (n : ℕ) (f : (Fin n → Plane) → ℝ), ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c * (1 / 1600) * u * crowded L (k * n₀ * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    (hsm : 0 < sm) (hsm2 : (sm : ℝ) ^ 2 ≤ 4 * Hm * ρ * (L / (k * n₀ : ℕ)) ^ 2)
    (hlocm : ∀ (n : ℕ) (f : (Fin n → Plane) → ℝ), ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c * Hm * u * crowded L (k * n₀ * sm) X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    (hfield : HasField v L T u ρ m (k * n₀) n CF)
    (hins : ∀ n' ≤ n, ∀ i ≤ n', fieldTrace v L T m (n' - i) 0 ≤
      Real.exp (C₁ * u / T * i) * fieldTrace v L T m n' 0)
    (hμ : 0 ≤ μ) (hr₀ : (r₀ : ℝ) ≤ ρ * (L / k) ^ 2 / 8) (hr₀n : r₀ ≤ n) :
    fieldTrace v L T m n
        (fun X => μ * if ρ * (L / k) ^ 2 / 8 ≤ boxCount L k {0} X then (1 : ℝ) else 0) ≤
      Real.exp (δ * (u / T * (ρ * (L / k) ^ 2))) * fieldTrace v L T m n 0 +
        Real.exp (μ / T - c₆ * (u / T) * r₀ + δ * (u / T * (ρ * (L / k) ^ 2))) *
          fieldTrace v L T m (n - r₀) 0 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hne : NeZero (k * n₀) := ⟨Nat.mul_ne_zero (NeZero.ne k) hn₀.ne'⟩
  have hkn : (0 : ℝ) < (k * n₀ : ℕ) := by exact_mod_cast NeZero.pos (k * n₀)
  have ht : 0 < 1 / T := by positivity
  set A := (L / k) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set a := (L / (k * n₀ : ℕ)) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have haA : n₀ ^ 2 * a = A := by
    rw [ha, hA]; push_cast; field_simp
  set E := u / T * (ρ * A) with hE
  have hE0 : 0 < E := by positivity
  set M := ρ * A / 8 with hM
  set B := block k n₀ with hB
  set N := boxNear 2 (boxNear 5 B) with hN
  set g : ℕ → ℝ := fun j => if M ≤ j then μ else 0 with hg
  have hgm : Monotone g := fun i j hij => by
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [hg]
    split_ifs with e1 e2
    · exact le_rfl
    · exact absurd (e1.trans hij') e2
    · exact hμ
    · exact le_rfl
  have hZ : ∀ j, 0 < fieldTrace v L T m j 0 := fun j =>
    fieldTrace_pos hv hL hT m j (isPotential_const L j 0)
  -- numbers of boxes
  have hB1 : (B.card : ℝ) ≤ n₀ ^ 2 := by exact_mod_cast card_block_le k n₀
  have hBn : B.Nonempty := block_nonempty hn₀
  have hN2 : ((boxNear 2 B).card : ℝ) ≤ 25 * n₀ ^ 2 := by
    have : (boxNear 2 B).card ≤ 25 * n₀ ^ 2 :=
      (card_boxNear_le 2 B).trans (by have := card_block_le k n₀; nlinarith)
    exact_mod_cast this
  have hNc : (N.card : ℝ) ≤ 3025 * n₀ ^ 2 := by
    have h1 := card_boxNear_le 5 B
    have h2 := card_boxNear_le 2 (boxNear 5 B)
    have h3 := card_block_le k n₀
    have : N.card ≤ 3025 * n₀ ^ 2 := by
      rw [← hN] at h2
      rw [← hB] at h3
      omega
    exact_mod_cast this
  have hNn : N.Nonempty := (hBn.mono (subset_boxNear 5 B)).mono (subset_boxNear 2 _)
  have hNm : ((N \ B).card : ℝ) ≤ 224 * n₀ := by
    have h1 : N \ B ⊆ boxNear 7 B \ B := Finset.sdiff_subset_sdiff (boxNear_boxNear 2 5 B) subset_rfl
    have h2 : (N \ B).card ≤ 224 * n₀ :=
      (Finset.card_le_card h1).trans ((card_frame_le hn₀ 7).trans (by omega))
    exact_mod_cast h2
  -- the colours
  obtain ⟨D₀, D₁, D₂, hm₀, hm₁, hm₂, hp₀, hp₁, hD₀, hD₁, hD₂, hcol⟩ :=
    hcol L (ϑ * u) (1 / T) m n (k * n₀) B g hgm hL ht (by rw [div_le_iff₀ ha0]; linarith)
  set Ar : ℕ → ℝ≥0∞ := fun i =>
    boseRegion L i D₀ (fun X => energy v L m X - ϑ * u * boxCount L (k * n₀) N X) (1 / T) with hAr
  set O : ℕ → ℝ≥0∞ := fun i =>
    boseRegion L i D₂ (fun X => energy v L m X - ϑ * u * boxCount L (k * n₀) N X) (1 / T) with hO
  set Mr : ℕ → ℝ≥0∞ := fun j =>
    boseRegion L j D₁ (fun X => energy v L m X - 0 - ϑ * u * j) (1 / T) with hMr
  -- inside and outside together
  have hsep : ∀ x ∈ D₀, ∀ y ∈ D₂, R < torusNorm L (y - x) := fun x hx y hy => by
    refine lt_of_lt_of_le ?_ (le_torusNorm hL (hD₀ x hx) (hD₂ y hy))
    have h1 : (R + 1) ^ 2 ≤ a := by
      have h2 : (R + 1) ^ 2 * u ≤ a * u := hRu.trans hk1
      exact le_of_mul_le_mul_right h2 hu
    have h3 : R + 1 ≤ L / (k * n₀ : ℕ) := (abs_le_of_sq_le_sq' h1 (by positivity)).2
    linarith
  have hrec : ∀ n' ≤ n, ∑ i ∈ Finset.range (n' + 1), Ar i * O (n' - i) ≤
      ENNReal.ofReal (Real.exp (δ / 3 * E) * fieldTrace v L T m n' 0) := fun n' hn' => by
    refine (recombine_le hv hR0 hR hL ht (ϑ * u) N hm₀ hm₂ hsep).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (outside_le hv hL hT hfield hn' hϑ.le hϑ1 hNn).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hZ n').le
    calc ϑ * CF * (u / T * (ρ * N.card * a))
        ≤ ϑ * CF * (u / T * (ρ * (3025 * n₀ ^ 2) * a)) := by gcongr
      _ = ϑ * CF * 3025 * (u / T * (ρ * (n₀ ^ 2 * a))) := by ring
      _ ≤ _ := by rw [haA]; gcongr
  -- removal inside
  have hc6 : 0 < c * (1 / 1600) := by positivity
  have hrem : ∀ i r : ℕ, r ≤ r₀ → M ≤ i + r →
      Ar (r + i) ≤ ENNReal.ofReal (Real.exp (-(c₆ * (u / T) * r)) * Real.exp (δ / 3 * E)) * Ar i := by
    intro i r _ hir
    have h1 := remove_inside hv hL ht (by positivity : 0 ≤ c * (1 / 1600) * u)
      (by positivity : 0 ≤ ϑ * u) (j := i) (r := r) hs (hloc _) hD₀ (by
        refine le_trans ?_ hir
        calc 2 * ((boxNear 2 B).card * (s : ℝ) ^ 2)
            ≤ 2 * (25 * n₀ ^ 2 * (4 * (1 / 1600) * ρ * a)) := by gcongr
          _ = ρ * (n₀ ^ 2 * a) / 8 := by ring
          _ = _ := by rw [haA]) N
    rw [add_comm r i]
    refine h1.trans ?_
    have h2 := single_le r (hideal L T u (k * n₀) D₀ (boxNear 2 B) hL hT hTu hk1 hm₀ hp₀ hD₀ (r + 1))
    have h3 : C₂ * ((boxNear 2 B).card * a * u) ≤ δ / 3 * E := by
      have h4 : 75 * C₂ * T ≤ δ * ρ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hTδ
        linarith
      calc C₂ * ((boxNear 2 B).card * a * u) ≤ C₂ * (25 * n₀ ^ 2 * a * u) := by gcongr
        _ = 75 * C₂ * T * (u / T * A) / 3 := by rw [← haA]; field_simp; ring
        _ ≤ δ * ρ * (u / T * A) / 3 := by gcongr
        _ = _ := by rw [hE]; ring
    calc _ ≤ ENNReal.ofReal (Real.exp (-(1 / T * ((c * (1 / 1600) * u / 2 - ϑ * u) * r)))) *
          (Ar i * ENNReal.ofReal (Real.exp (r + δ / 3 * E))) := by
          gcongr
          exact h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
      _ = ENNReal.ofReal (Real.exp (-(1 / T * ((c * (1 / 1600) * u / 2 - ϑ * u) * r)) +
          (r + δ / 3 * E))) * Ar i := exp_swap _ _ _
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
          have h5 : 1 ≤ c * (1 / 1600) / 8 * (u / T) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hc6] at hTu8
            rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
            linarith
          have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) r)
          have h7 : ϑ * (u / T) * r ≤ c * (1 / 1600) / 4 * (u / T) * r := by gcongr
          have h8 : c₆ * (u / T) * r ≤ c * (1 / 1600) / 8 * (u / T) * r := by gcongr
          have h9 : 1 / T * ((c * (1 / 1600) * u / 2 - ϑ * u) * r) =
              c * (1 / 1600) / 2 * (u / T) * r - ϑ * (u / T) * r := by ring
          rw [h9]
          linarith
  -- a given number of particles in the middle
  set Q := Real.exp (δ / 3 * E) * fieldTrace v L T m n 0 + Real.exp (μ / T) *
    (Real.exp (-(c₆ * (u / T) * r₀)) * Real.exp (δ / 3 * E) *
      (Real.exp (δ / 3 * E) * fieldTrace v L T m (n - r₀) 0)) with hQ
  have hQ0 : 0 ≤ Q := by
    have h1 := (hZ n).le
    have h2 := (hZ (n - r₀)).le
    positivity
  have hw : 0 < u / T := by positivity
  have houter : ∀ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - j + 1),
      (if M ≤ i then ENNReal.ofReal (Real.exp (μ / T)) else 1) * Ar i * O (n - j - i) ≤
        ENNReal.ofReal (Real.exp ((C₁ * u / T + u / T) * j) * Q) := fun j hj =>
    outer_le (fun i => (hZ i).le) (Real.exp_pos _).le (Real.one_le_exp (by positivity))
      (Real.exp_pos _).le (by positivity) (by positivity) (mul_le_of_le_one_left hw.le hc₆1) hr₀ hr₀n
      (by have := Finset.mem_range.1 hj; omega) hrec hins hrem
  -- the middle
  have hν : ((N \ B).card : ℝ) * (ρ * a) ≤ 224 / n₀ * (ρ * A) := by
    calc _ ≤ 224 * n₀ * (ρ * a) := by gcongr
      _ = _ := by rw [← haA]; field_simp
  have hmid : ∀ j ∈ Finset.range (n + 1), Mr j ≤
      ENNReal.ofReal (Real.exp (2 * c * Hm ^ 2 * (u / T * (224 / n₀ * (ρ * A))))) *
        (ENNReal.ofReal (Real.exp (-((C₁ * u / T + u / T) * j))) *
          (ENNReal.ofReal (Real.exp (-j)) * boseRegion L j D₁ 0 (1 / T / 2))) := fun j _ => by
    have h1 := region_le hv (Λ := 0) (b := C₁ + 1 + ϑ) (q := ϑ * u) (a := (C₁ + 1) * u) (W := fun _ => 0)
      hL hT hTu hc hHm (by linarith) (by ring) hsm hsm2 (hlocm j) (isPotential_const L j 0)
      (fun X => by simp) hD₁ hν
    rw [show 1 / T * ((C₁ + 1) * u) * j = (C₁ * u / T + u / T) * j by ring] at h1
    exact h1
  have hid := hideal L T u (k * n₀) D₁ (N \ B) hL hT hTu hk1 hm₁ hp₁ hD₁ (n + 1)
  -- the sum
  have hz : ENNReal.ofReal (boseTrace L n (fun X => energy v L m X -
      g (boxCount L (k * n₀) B X)) (1 / T)) ≤ ∑ j ∈ Finset.range (n + 1),
        Mr j * ENNReal.ofReal (Real.exp ((C₁ * u / T + u / T) * j) * Q) := by
    refine hcol.trans ?_
    calc _ ≤ ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun j => j.1 + j.2 ≤ n,
          ((if M ≤ j.1 then ENNReal.ofReal (Real.exp (μ / T)) else 1) * Ar j.1) * Mr j.2 *
            O (n - j.1 - j.2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
          refine (boseRegion_sub_const hL (isPotential_sub (isPotential_energy hv L m j.1)
            (isPotential_const_mul (isPotential_boxCount hL (k * n₀) N j.1) (ϑ * u))) D₀ (1 / T)
              (g j.1)).trans ?_
          refine mul_le_mul' (le_of_eq ?_) le_rfl
          simp only [hg]
          split_ifs
          · rw [one_div_mul_eq_div]
          · simp
      _ = _ := sum_triangle n (fun i => (if M ≤ i then ENNReal.ofReal (Real.exp (μ / T)) else 1) *
          Ar i) Mr O
      _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul' le_rfl (houter j hj)
  have key := sum_combine hQ0 hmid (fun j _ => le_rfl) hid hz
  have hz2 : boseTrace L n (fun X => energy v L m X - g (boxCount L (k * n₀) B X)) (1 / T) =
      fieldTrace v L T m n
        (fun X => μ * if ρ * A / 8 ≤ boxCount L k {0} X then (1 : ℝ) else 0) := by
    unfold fieldTrace
    congr 1
    funext X
    simp only [hg, hB, boxCount_block L hn₀, ← hM]
    split_ifs <;> simp
  rw [hz2] at key
  refine key.trans ?_
  have hPG : 2 * c * Hm ^ 2 * (u / T * (224 / n₀ * (ρ * A))) + C₂ * ((N \ B).card * a * u) ≤
      δ / 3 * E := by
    have h1 : u ≤ u / T * ρ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT]
      gcongr
      exact hTu.trans huρ
    have h2 : C₂ * ((N \ B).card * a * u) ≤ 224 * C₂ / n₀ * E := by
      calc _ ≤ C₂ * (224 * n₀ * a * (u / T * ρ)) := by gcongr
        _ = _ := by rw [hE, ← haA]; field_simp
    calc _ ≤ 2 * c * Hm ^ 2 * (u / T * (224 / n₀ * (ρ * A))) + 224 * C₂ / n₀ * E := by gcongr
      _ = (448 * c * Hm ^ 2 + 224 * C₂) / n₀ * E := by rw [hE]; ring
      _ ≤ _ := by gcongr
  have h1 := (hZ n).le
  have h2 := (hZ (n - r₀)).le
  calc _ ≤ Real.exp (δ / 3 * E) * Q := by gcongr
    _ = Real.exp (δ / 3 * E + δ / 3 * E) * fieldTrace v L T m n 0 +
        Real.exp (μ / T - c₆ * (u / T) * r₀ + δ * E) * fieldTrace v L T m (n - r₀) 0 := by
        rw [hQ, show μ / T - c₆ * (u / T) * r₀ + δ * E = δ / 3 * E + (μ / T +
          (-(c₆ * (u / T) * r₀) + (δ / 3 * E + δ / 3 * E))) by ring]
        simp only [Real.exp_add]
        ring
    _ ≤ _ := by
        gcongr
        have : 0 ≤ δ * E := by positivity
        linarith

/-- **The upper bound** for a field `μ` on the configurations with many particles in the box zero. The
error is an arbitrarily small fraction `δ` of the natural scale. -/
theorem exists_upper_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ δ, 0 < δ →
    ∃ K ρ₁ : ℝ, 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L μ : ℝ) (m n k r₀ : ℕ) [NeZero k], L₁ ≤ L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
        K ≤ (L / k) ^ 2 * energyScale ρ → 0 ≤ μ → (r₀ : ℝ) ≤ ρ * (L / k) ^ 2 / 8 → r₀ ≤ n →
          fieldTrace v L T m n
              (fun X => μ * if ρ * (L / k) ^ 2 / 8 ≤ boxCount L k {0} X then (1 : ℝ) else 0) ≤
            Real.exp (δ * (energyScale ρ / T * (ρ * (L / k) ^ 2))) * fieldTrace v L T m n 0 +
              Real.exp (μ / T - c * (energyScale ρ / T) * r₀ +
                δ * (energyScale ρ / T * (ρ * (L / k) ^ 2))) * fieldTrace v L T m (n - r₀) 0 := by
  obtain ⟨Rv, hRv⟩ := hv.finite_range
  obtain ⟨C₀, hC₀, hcol⟩ := exists_three_colour_bound hv.measurable
  obtain ⟨C₁, ρa, hC₁, hρa, hins⟩ := exists_insertion_bound hv
  obtain ⟨CF, KF, ρb, hCF, hKF, hρb, hfield⟩ := exists_field_bound hv 1 zero_le_one
  obtain ⟨C₂, hC₂, hideal⟩ := exists_ideal
  obtain ⟨c, hc, hscale⟩ := exists_scale hv
  obtain ⟨ρc, hρc, hsi⟩ := hscale (1 / 1600) (by norm_num)
  set R := max 0 Rv with hR
  have hR0 : 0 ≤ R := le_max_left _ _
  refine ⟨min 1 (c * (1 / 1600) / 8), by positivity, min_le_left _ _, fun δ hδ => ?_⟩
  set Hm := 2 * (C₁ + 3) / c with hHm
  have hHm0 : 0 < Hm := by positivity
  obtain ⟨ρd, hρd, hsm⟩ := hscale Hm hHm0
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((448 * c * Hm ^ 2 + 224 * C₂) / (δ / 3))
  have hn₀' : (0 : ℝ) < n₀ := lt_of_le_of_lt (by positivity) hn₀
  have hn₀p : 0 < n₀ := by exact_mod_cast hn₀'
  set ϑ := min 1 (min (c * (1 / 1600) / 4) (δ / 3 / (CF * 3025))) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ3 : ϑ * CF * 3025 ≤ δ / 3 := by
    have h1 : ϑ ≤ δ / 3 / (CF * 3025) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set Mb := max 1 (max (8 / (c * (1 / 1600))) (75 * C₂ / δ)) with hMb
  refine ⟨n₀ ^ 2 * (1 + KF + C₀ / ϑ), min (Real.exp (-Real.exp Mb)) (min (1 / (R + 1) ^ 2)
    (min (min ρa ρb) (min ρc ρd))), ?_, by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  · have h1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀p
    have h2 : (1 : ℝ) ≤ n₀ ^ 2 := one_le_pow₀ h1
    have h3 : 0 ≤ C₀ / ϑ := by positivity
    nlinarith
  simp only [lt_min_iff] at hρ1
  obtain ⟨h0, hr, ⟨ha, hb⟩, h3, h4⟩ := hρ1
  obtain ⟨hu, hTu, huρ⟩ := low_facts (le_max_left _ _) hρ h0 hT
  have hT0 : 0 < T := hT.1
  have hTu1 : T ≤ energyScale ρ := le_trans (by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (max (8 / (c * (1 / 1600))) (75 * C₂ / δ))) hT0.le
    linarith) hTu
  have huρ1 : energyScale ρ ≤ ρ := le_trans (by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (max (8 / (c * (1 / 1600))) (75 * C₂ / δ))) hu.le
    linarith) huρ
  have hTu8 : 8 / (c * (1 / 1600)) * T ≤ energyScale ρ := le_trans (by
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)) hTu
  have hTδ : 75 * C₂ / δ * T ≤ ρ := le_trans (le_trans (by
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)) hTu) huρ1
  obtain ⟨L₁, hL₁, hins⟩ := hins ρ T hρ ha hT
  obtain ⟨L₂, hL₂, hfield⟩ := hfield ρ T hρ hb hT
  refine ⟨max L₁ L₂, by positivity, fun L μ m n k r₀ _ hL hm hn hK hμ hr₀ hr₀n => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hne : NeZero (k * n₀) := ⟨Nat.mul_ne_zero (NeZero.ne k) hn₀p.ne'⟩
  set u := energyScale ρ with hudef
  have hau : 1 + KF + C₀ / ϑ ≤ (L / (k * n₀ : ℕ)) ^ 2 * u := by
    have h1 : (L / (k * n₀ : ℕ)) ^ 2 * u = (L / k) ^ 2 * u / n₀ ^ 2 := by push_cast; field_simp
    rw [h1, le_div_iff₀ (by positivity)]
    linarith
  have hC₀ϑ : 0 ≤ C₀ / ϑ := by positivity
  have hau1 : 1 ≤ (L / (k * n₀ : ℕ)) ^ 2 * u := by linarith
  obtain ⟨s, hs, hs2, hloc⟩ := hsi ρ hρ h3 hu L (k * n₀) hL0 hau1
  obtain ⟨sm, hsm0, hsm2, hlocm⟩ := hsm ρ hρ h4 hu L (k * n₀) hL0 hau1
  have hnn : (n : ℝ) ≤ 8 * ρ * L ^ 2 := by nlinarith [mul_pos hρ (pow_pos hL0 2)]
  refine upper_core hv.measurable hR0 (fun r hr => hRv r ((le_max_right _ _).trans_lt hr)) hC₁ hC₂ hCF
    hc hHm0 (by rw [hHm]; field_simp; exact le_rfl) hϑ0 (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) hϑ3 (by positivity) (min_le_left _ _)
    (min_le_right _ _) hn₀p ?_ hcol hideal hL0 hT0 hρ hu hTu1 huρ1 hTu8 hTδ hδ ?_ hau1 ?_ hs hs2
    (hloc m hm) hsm0 hsm2 (hlocm m hm) ?_ ?_ hμ hr₀ hr₀n
  · rw [div_lt_iff₀ (by positivity)] at hn₀
    rw [div_le_iff₀ hn₀']
    linarith
  · rw [lt_div_iff₀ (by positivity)] at hr
    calc (R + 1) ^ 2 * u ≤ (R + 1) ^ 2 * ρ := by gcongr
      _ ≤ 1 := by linarith
  · have h1 : C₀ / ϑ ≤ (L / (k * n₀ : ℕ)) ^ 2 * u := by linarith
    rw [div_le_iff₀ hϑ0] at h1
    linarith
  · intro j hj B hB
    have h1 := hfield L m j (k * n₀) B ((le_max_right _ _).trans hL) hm
      ((by exact_mod_cast hj : (j : ℝ) ≤ n).trans hn) (NeZero.pos _) (by linarith) hB
    simp only [one_mul] at h1
    rwa [mul_div_assoc, mul_assoc] at h1
  · intro n' hn' i hi
    exact fieldTrace_sub_le (T := T) (v := v) (m := m) (A := C₁ * u / T)
      (fun j hj => hins L m j ((le_max_left _ _).trans hL) hj)
      ((by exact_mod_cast hn' : (n' : ℝ) ≤ n).trans hnn) hi

end BoseGas2D.Gas.Removal
