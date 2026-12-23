-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.ShortageBoxes
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.Removal
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.IdealRegion
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.ShortageColour
import BoseGas2D.Gas.ShortageInsert
import BoseGas2D.Gas.ShortageSteps

/-!
# Shortage: the choice of the constants
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

/-- The sum over the number of particles inside. -/
theorem sum_inside_le {C₃ : ℝ} (hideal : ∀ (L t : ℝ) (D : Set Plane), 0 < L → 0 < t →
    MeasurableSet D → (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) → ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 t ≤
        ENNReal.ofReal (Real.exp (C₃ * (volume (D ∩ cell L)).toReal * (1 / t + 1 / L ^ 2))))
    (hC₃ : 0 ≤ C₃) {L t w A : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane} (hD : MeasurableSet D)
    (hDp : ∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) (hA0 : 0 ≤ A)
    (hA : volume (D ∩ cell L) ≤ ENNReal.ofReal A) {n : ℕ} {R : ℕ → ℝ≥0∞} {G b : ℝ}
    (hR : ∀ i ≤ n, R i ≤ ENNReal.ofReal (Real.exp (b * i) * G)) (hw : 1 + b ≤ t * w) :
    ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-(t * (w * i)))) * boseRegion L i D 0 t *
      R i ≤ ENNReal.ofReal (Real.exp (C₃ * A * (1 / t + 1 / L ^ 2)) * G) := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      ENNReal.ofReal (Real.exp (-(t * (w * i)))) * boseRegion L i D 0 t * R i ≤
        ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 t * ENNReal.ofReal G := by
    intro i hi
    have h2 := hR i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at h2
    calc _ ≤ ENNReal.ofReal (Real.exp (-(t * (w * i)))) * boseRegion L i D 0 t *
          (ENNReal.ofReal (Real.exp (b * i)) * ENNReal.ofReal G) := mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (Real.exp (-(t * (w * i))) * Real.exp (b * i)) * boseRegion L i D 0 t *
          ENNReal.ofReal G := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
      _ ≤ _ := by
          refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h3 := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) i)
          linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' ((hideal L t D hL ht hD hDp (n + 1)).trans
    (ENNReal.ofReal_le_ofReal ?_)) le_rfl
  have h2 : (volume (D ∩ cell L)).toReal ≤ A := ENNReal.toReal_le_of_le_ofReal hA0 hA
  refine Real.exp_le_exp.2 ?_
  gcongr

/-- The fraction of particles that are inserted. -/
theorem exists_fraction {c₅ C₂ : ℝ} (hc₅ : 0 < c₅) (hC₂ : 0 < C₂) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ C₂ * η ≤ c₅ / 8 := by
  refine ⟨min (1 / 8) (c₅ / (8 * C₂)), by positivity, min_le_left _ _, ?_⟩
  calc C₂ * min (1 / 8) (c₅ / (8 * C₂)) ≤ C₂ * (c₅ / (8 * C₂)) := by gcongr; exact min_le_right _ _
    _ = _ := by field_simp

/-- The size of the boxes. -/
theorem exists_size {c₅ η Cf C₀ C₂ Kf Kr : ℝ} (hc₅ : 0 < c₅) (hη : 0 < η)
    (hKf : 1 ≤ Kf) : ∃ K : ℝ, 1 ≤ K ∧ Kf ≤ K ∧ Kr ≤ K ∧ C₀ / K ≤ 1 ∧
      C₀ / K * Cf ≤ c₅ * η / 8 ∧ C₂ / K ≤ c₅ / 8 := by
  set K := max (max Kf Kr) (max C₀ (max (8 * Cf * C₀ / (c₅ * η)) (8 * C₂ / c₅))) with hK
  have hKKf : Kf ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKC₀ : C₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKf' : 8 * Cf * C₀ / (c₅ * η) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK2 : 8 * C₂ / c₅ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK1 : 1 ≤ K := hKf.trans hKKf
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK1, hKKf, (le_max_right _ _).trans (le_max_left _ _), (div_le_one hK0).2 hKC₀, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    rw [div_le_iff₀ (by positivity)] at hKf'
    linarith
  · rw [div_le_iff₀ hK0]
    rw [div_le_iff₀ hc₅] at hK2
    linarith

/-- The factors of the outside particles. -/
theorem outside_le {R : ℝ≥0∞} {p a b c d W Z₁ Z₂ Z : ℝ} (hp : p ≤ a) (hW0 : 0 ≤ W)
    (hR : R ≤ ENNReal.ofReal (Real.exp p * W)) (hW : W ≤ Real.exp b * Z₁)
    (h₁ : Z₁ ≤ Real.exp c * Z₂) (h₂ : Z₂ ≤ Real.exp d * Z) :
    R ≤ ENNReal.ofReal (Real.exp c * (Real.exp (a + b + d) * Z)) := by
  refine hR.trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ Real.exp a * (Real.exp b * (Real.exp c * (Real.exp d * Z))) := by
        refine mul_le_mul (Real.exp_le_exp.2 hp) ?_ hW0 (Real.exp_pos _).le
        refine hW.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- The kinetic energy of the inserted particles. -/
theorem inserted_cost_le {T κ C₂ s u K η c₅ N : ℝ} (hT : 0 < T) (hκ : κ ≤ η * N)
    (hN : 0 ≤ N) (hη : 0 ≤ η) (hC₂ : 0 ≤ C₂) (hs : 1 / s ^ 2 ≤ u / K) (hK : C₂ / K ≤ c₅ / 8)
    (hηC : C₂ * η ≤ c₅ / 8) (hu : 0 ≤ u) (hs0 : 0 < s) :
    1 / T * (κ * (C₂ * (1 / s ^ 2 + η * u))) ≤ c₅ * η / 4 * (u / T * N) := by
  have h5 : C₂ * (1 / s ^ 2 + η * u) ≤ c₅ / 4 * u := by
    have h6 : C₂ * (1 / s ^ 2) ≤ c₅ / 8 * u := by
      calc _ ≤ C₂ * (u / K) := by gcongr
        _ = C₂ / K * u := by ring
        _ ≤ _ := by gcongr
    have h7 := mul_le_mul_of_nonneg_right hηC hu
    linarith
  calc _ ≤ 1 / T * (η * N * (c₅ / 4 * u)) := by gcongr
    _ = _ := by ring

/-- The entropy of the particles inside. -/
theorem entropy_le {C₃ A L T ρ u M c : ℝ} (hC₃ : 0 ≤ C₃) (hA : 0 ≤ A) (hL : 0 < L) (hAL : A ≤ L ^ 2)
    (hAρ : 1 ≤ ρ * A) (hTρ : T ≤ ρ) (hc : 0 ≤ c) (hM : 2 * C₃ ≤ c * M) (hu : M ≤ u / T) :
    C₃ * A * (1 / (1 / T) + 1 / L ^ 2) ≤ c * (u / T * (ρ * A)) := by
  have h5 : A * T ≤ ρ * A := by
    calc A * T ≤ A * ρ := by gcongr
      _ = _ := mul_comm _ _
  have h6 : A * (1 / L ^ 2) ≤ ρ * A := by
    refine le_trans ?_ hAρ
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 hAL
  have h7 : 0 ≤ ρ * A := by linarith
  calc _ = C₃ * (A * T + A * (1 / L ^ 2)) := by rw [one_div_one_div]; ring
    _ ≤ C₃ * (ρ * A + ρ * A) := by gcongr
    _ = 2 * C₃ * (ρ * A) := by ring
    _ ≤ c * M * (ρ * A) := by gcongr
    _ ≤ c * (u / T) * (ρ * A) := by gcongr
    _ = _ := by ring

/-- The area of the boxes. -/
theorem area_facts {L ρ u K : ℝ} {k : ℕ} [NeZero k] {B : Finset (Fin 2 → ZMod k)} (hL : 0 < L)
    (hK1 : 1 ≤ K) (huρ : u ≤ ρ) (hs : K ≤ (L / k) ^ 2 * u) (hB : B.Nonempty) :
    B.card * (L / k) ^ 2 ≤ L ^ 2 ∧ 1 ≤ ρ * (B.card * (L / k) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hB1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
  have hBk : (B.card : ℝ) ≤ k ^ 2 := by
    have h1 := Finset.card_le_univ B
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    exact_mod_cast h1
  constructor
  · calc _ ≤ k ^ 2 * (L / k) ^ 2 := by gcongr
      _ = L ^ 2 := by field_simp
  · have h1 : 1 ≤ (L / k) ^ 2 * ρ := (hK1.trans hs).trans (by gcongr)
    calc (1 : ℝ) ≤ 1 * ((L / k) ^ 2 * ρ) := by rwa [one_mul]
      _ ≤ B.card * ((L / k) ^ 2 * ρ) := by gcongr
      _ = _ := by ring

/-- **The particles outside.** The central halves are filled up with new particles, then the particles
inside are inserted again, and the new ones are removed. -/
theorem outside_at {v : ℝ → ℝ≥0∞} (hv : Measurable v) {C₁ C₂ Cf c₅ ε η K ρ T u L A s : ℝ}
    {m n k r b : ℕ} [NeZero k] {B : Finset (Fin 2 → ZMod k)} {D₂ : Set Plane} (hC₂ : 0 < C₂)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hηC : C₂ * η ≤ c₅ / 8) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεf : ε * Cf ≤ c₅ * η / 8) (hKC₂ : C₂ / K ≤ c₅ / 8) (hρ : 0 < ρ) (hT0 : 0 < T) (hu : 0 < u)
    (hL0 : 0 < L) (hn1 : ρ * L ^ 2 / 2 ≤ n) (hn2 : (n : ℝ) ≤ 2 * ρ * L ^ 2) (hs0 : 0 < s)
    (hinvs : 1 / s ^ 2 ≤ u / K) (hA0 : 0 ≤ A) (hAL : A ≤ L ^ 2) (hbA : b * s ^ 2 = A)
    (hr : (r : ℝ) ≤ η * ρ * s ^ 2)
    (hins : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2 →
      fieldTrace v L T m j 0 ≤ Real.exp (C₁ * u / T) * fieldTrace v L T m (j + 1) 0)
    (hrem : ∀ j : ℕ, ρ * L ^ 2 / 4 ≤ j → (j : ℝ) ≤ 4 * ρ * L ^ 2 → fieldTrace v L T m j 0 ≤
      Real.exp (-c₅ * u / T * (η * ρ * s ^ 2)) * fieldTrace v L T m (j - r) 0)
    (hfield : ∀ j : ℕ, (j : ℝ) ≤ 4 * ρ * L ^ 2 →
      fieldTrace v L T m j (fun X => 1 * u * boxCount L k B X) ≤
        Real.exp (Cf * u / T * (ρ * A)) * fieldTrace v L T m j 0)
    (hstate : ∀ l i : ℕ, (i : ℝ) ≤ η * (ρ * A) →
      boseRegion L l D₂ (fun X => energy v L m X - ε * u * boxCount L k B X) (1 / T) ≤
        ENNReal.ofReal (Real.exp (1 / T * (i * (C₂ * (1 / s ^ 2 + η * u)))) *
          boseTrace L (i + l) (fun X => energy v L m X - ε * u * boxCount L k B X) (1 / T)))
    (i : ℕ) (hi : i ≤ n) :
    boseRegion L (n - i) D₂ (fun X => energy v L m X - ε * u * boxCount L k B X) (1 / T) ≤
      ENNReal.ofReal (Real.exp (C₁ * u / T * i) * (Real.exp (c₅ * η / 4 * (u / T * (ρ * A)) +
        c₅ * η / 8 * (u / T * (ρ * A)) + -(c₅ * η * (u / T * (ρ * A)))) *
          fieldTrace v L T m n 0)) := by
  have hκ1 : ((b * r : ℕ) : ℝ) ≤ η * (ρ * A) := by
    push_cast
    calc (b : ℝ) * r ≤ b * (η * ρ * s ^ 2) := by gcongr
      _ = _ := by rw [← hbA]; ring
  have hρL : 0 < ρ * L ^ 2 := by positivity
  have hκL : ((b * r : ℕ) : ℝ) ≤ ρ * L ^ 2 := by
    calc _ ≤ η * (ρ * A) := hκ1
      _ ≤ 1 * (ρ * L ^ 2) := by gcongr; linarith
      _ = _ := one_mul _
  -- removal
  have h1 : fieldTrace v L T m (n + b * r) 0 ≤
      Real.exp (-(c₅ * η * (u / T * (ρ * A)))) * fieldTrace v L T m n 0 := by
    have h2 := removal_iterate (Z := fun j => fieldTrace v L T m j 0)
      (N := 4 * ρ * L ^ 2) (M := ρ * L ^ 2 / 4) (n := n) (by linarith) hrem b
      (by push_cast at hκL ⊢; linarith)
    refine h2.trans (le_of_eq ?_)
    congr 2
    rw [← hbA]
    ring
  generalize b * r = κ at hκ1 hκL h1
  -- insertion
  have h2 : fieldTrace v L T m (κ + (n - i)) 0 ≤
      Real.exp (C₁ * u / T * i) * fieldTrace v L T m (n + κ) 0 := by
    have h3 : κ + (n - i) + i = n + κ := by omega
    have h4 := insertion_iterate (Z := fun j => fieldTrace v L T m j 0) hins (κ + (n - i)) i (by
      rw [h3]; push_cast; linarith)
    rwa [h3] at h4
  -- the error field
  have h3 : boseTrace L (κ + (n - i))
      (fun X => energy v L m X - ε * u * boxCount L k B X) (1 / T) ≤
        Real.exp (c₅ * η / 8 * (u / T * (ρ * A))) * fieldTrace v L T m (κ + (n - i)) 0 := by
    have h4 : ((κ + (n - i) : ℕ) : ℝ) ≤ 4 * ρ * L ^ 2 := by
      have h5 : ((κ + (n - i) : ℕ) : ℝ) ≤ κ + n := by
        exact_mod_cast Nat.add_le_add_left (Nat.sub_le n i) κ
      linarith
    have h6 := weak_field_le hv hL0 hT0 m (κ + (n - i))
      (isPotential_const_mul (isPotential_boxCount hL0 k B _) (1 * u)) hε0 hε1 (hfield _ h4)
    simp only [one_mul, ← mul_assoc ε u] at h6
    refine h6.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (fieldTrace_pos hv hL0 hT0 m _).le)
    calc _ = ε * Cf * (u / T * (ρ * A)) := by ring
      _ ≤ _ := by gcongr
  exact outside_le
    (inserted_cost_le hT0 hκ1 (by positivity) hη0.le hC₂.le hinvs hKC₂ hηC hu.le hs0)
    (boseTrace_pos hL0 (isPotential_sub (isPotential_energy hv L m _)
      (isPotential_const_mul (isPotential_boxCount hL0 k B _) _)) (one_div_pos.2 hT0)).le
    (hstate (n - i) κ hκ1) h3 h2 h1

/-- **The shortage bound for fixed parameters.** The hypotheses are the bounds for one insertion, for one
removal, for the attractive field, for the inserted particles, for the two colours and for the ideal
gas. -/
theorem shortage_at {v : ℝ → ℝ≥0∞} (hv : Measurable v) {C₁ C₂ C₃ C₀ Cf c₅ η K M ρ T u L : ℝ}
    {m n k : ℕ} [NeZero k] {B : Finset (Fin 2 → ZMod k)} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hC₀ : 0 < C₀) (hc₅ : 0 < c₅) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hηC : C₂ * η ≤ c₅ / 8) (hK1 : 1 ≤ K) (hε1 : C₀ / K ≤ 1) (hεf : C₀ / K * Cf ≤ c₅ * η / 8)
    (hKC₂ : C₂ / K ≤ c₅ / 8) (hM1 : 1 ≤ M) (hM2 : 2 * C₃ ≤ c₅ * η / 8 * M) (hρ : 0 < ρ)
    (hT0 : 0 < T) (hu : 0 < u) (hTu : M * T ≤ u) (huρ : u ≤ ρ) (hL0 : 0 < L)
    (hn1 : ρ * L ^ 2 / 2 ≤ n) (hn2 : (n : ℝ) ≤ 2 * ρ * L ^ 2) (hs : K ≤ (L / k) ^ 2 * u)
    (hB : B.Nonempty)
    (hins : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2 →
      fieldTrace v L T m j 0 ≤ Real.exp (C₁ * u / T) * fieldTrace v L T m (j + 1) 0)
    (hrem : ∀ j : ℕ, ρ * L ^ 2 / 4 ≤ j → (j : ℝ) ≤ 4 * ρ * L ^ 2 → fieldTrace v L T m j 0 ≤
      Real.exp (-c₅ * u / T * (η * ρ * (L / k) ^ 2)) *
        fieldTrace v L T m (j - ⌊η * ρ * (L / k) ^ 2⌋₊) 0)
    (hfield : ∀ j : ℕ, (j : ℝ) ≤ 4 * ρ * L ^ 2 →
      fieldTrace v L T m j (fun X => 1 * u * boxCount L k B X) ≤
        Real.exp (Cf * u / T * (ρ * B.card * (L / k) ^ 2)) * fieldTrace v L T m j 0)
    (hstate : ∀ (q : ℝ) (l i : ℕ) (D₂ : Set Plane), 0 ≤ q →
      (i : ℝ) ≤ η * (ρ * (B.card * (L / k) ^ 2)) → (∀ x ∈ D₂, boxOf L (k * 24) x ∉ window B 6 17) →
        boseRegion L l D₂ (fun X => energy v L m X - q * boxCount L k B X) (1 / T) ≤
          ENNReal.ofReal (Real.exp (1 / T * (i * (C₂ * (1 / (L / k) ^ 2 + η * u)))) *
            boseTrace L (i + l) (fun X => energy v L m X - q * boxCount L k B X) (1 / T)))
    (hcol : ∀ q w : ℝ, C₀ / (L / k) ^ 2 ≤ q → 0 ≤ w → ∃ D₀ D₂ : Set Plane, MeasurableSet D₀ ∧
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D₀ ↔ x ∈ D₀) ∧ (∀ x ∈ D₀, boxOf L k x ∈ B) ∧
        (∀ x ∈ D₂, boxOf L (k * 24) x ∉ window B 6 17) ∧
        ENNReal.ofReal (boseTrace L n (fun X => energy v L m X + w * coreCount L k B X) (1 / T)) ≤
          ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-(1 / T * ((w - q) * i)))) *
            boseRegion L i D₀ 0 (1 / T) *
              boseRegion L (n - i) D₂ (fun X => energy v L m X - q * boxCount L k B X) (1 / T))
    (hideal : ∀ (L t : ℝ) (D : Set Plane), 0 < L → 0 < t → MeasurableSet D →
      (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) → ∀ n : ℕ,
        ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 t ≤
          ENNReal.ofReal (Real.exp (C₃ * (volume (D ∩ cell L)).toReal * (1 / t + 1 / L ^ 2)))) :
    fieldTrace v L T m n (fun X => -((2 * C₁ + 3) * u * coreCount L k B X)) ≤
      Real.exp (-(c₅ * η / 2) * u / T * (ρ * B.card * (L / k) ^ 2)) * fieldTrace v L T m n 0 := by
  have hK0 : 0 < K := by linarith
  have ht0 : 0 < 1 / T := one_div_pos.2 hT0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs0 : 0 < L / k := by positivity
  obtain ⟨hAL, hAρ⟩ := area_facts hL0 hK1 huρ hs hB
  have hA0 : 0 ≤ B.card * (L / k) ^ 2 := by positivity
  rw [mul_assoc ρ] at hfield ⊢
  have hq : C₀ / (L / k) ^ 2 ≤ C₀ / K * u := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK0]
    calc _ ≤ C₀ * ((L / k) ^ 2 * u) := by gcongr
      _ = _ := by ring
  have hinvs : 1 / (L / k) ^ 2 ≤ u / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    linarith
  have hε0 : 0 ≤ C₀ / K := by positivity
  obtain ⟨D₀, D₂, hD₀, hDp, hDB, hD₂, hsplit⟩ :=
    hcol (C₀ / K * u) ((2 * C₁ + 3) * u) hq (by positivity)
  have hout := outside_at (D₂ := D₂) hv hC₂ hη0 hη8 hηC hε0 hε1 hεf hKC₂ hρ hT0 hu hL0 hn1 hn2 hs0
    hinvs hA0 hAL rfl (Nat.floor_le (by positivity)) hins hrem hfield
    fun l i hi => hstate _ l i D₂ (by positivity) hi hD₂
  have hvol := (measure_mono (inter_subset_inter_left (cell L) hDB)).trans (volume_boxes_le hL0 B)
  have hβu : M ≤ u / T := (le_div_iff₀ hT0).2 hTu
  have hw : 1 + C₁ * u / T ≤ 1 / T * ((2 * C₁ + 3) * u - C₀ / K * u) := by
    have h4 : 1 / T * ((2 * C₁ + 3) * u - C₀ / K * u) = (2 * C₁ + 3 - C₀ / K) * (u / T) := by ring
    have h5 : C₁ * u / T = C₁ * (u / T) := by ring
    rw [h4, h5]
    nlinarith
  have hfin := hsplit.trans (sum_inside_le hideal hC₃.le hL0 ht0 hD₀ hDp hA0 hvol hout hw)
  have hlhs : fieldTrace v L T m n (fun X => -((2 * C₁ + 3) * u * coreCount L k B X)) =
      boseTrace L n (fun X => energy v L m X + (2 * C₁ + 3) * u * coreCount L k B X) (1 / T) := by
    unfold fieldTrace
    simp only [sub_neg_eq_add]
  have hZn := fieldTrace_pos hv hL0 hT0 m n
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  rw [hlhs]
  refine hfin.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hZn.le
  have h4 := entropy_le hC₃.le hA0 hL0 hAL hAρ (by nlinarith : T ≤ ρ) (by positivity) hM2 hβu
  refine (add_le_add_left h4 _).trans (le_of_eq ?_)
  ring

theorem main {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ Λ c K ρ₁ : ℝ, 0 < Λ ∧ 0 < c ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k : ℕ) (B : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
        ρ * L ^ 2 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          L / k ≤ L / 16 → B.Nonempty →
            fieldTrace v L T m n (fun X => -(Λ * energyScale ρ * coreCount L k B X)) ≤
              Real.exp (-c * energyScale ρ / T * (ρ * B.card * (L / k) ^ 2)) *
                fieldTrace v L T m n 0 := by
  obtain ⟨C₁, ρa, hC₁, hρa, hins⟩ := exists_insertion_bound hv
  obtain ⟨c₅, hc₅, hrem⟩ := exists_removal_bound hv
  obtain ⟨Cf, Kf, ρf, hCf, hKf, hρf, hfield⟩ := exists_field_bound hv 1 zero_le_one
  obtain ⟨C₀, hC₀, hcol⟩ := exists_colour_bound hv.measurable
  obtain ⟨C₂, ρb, hC₂, hρb, hstate⟩ := exists_insert_bound hv
  obtain ⟨C₃, hC₃, hideal⟩ := exists_ideal_region_bound
  obtain ⟨η, hη0, hη8, hηC⟩ := exists_fraction hc₅ hC₂
  obtain ⟨Kr, ρr, hKr, hρr, hrem⟩ := hrem η hη0 hη8
  obtain ⟨K, hK1, hKKf, hKKr, hε1, hεf, hKC₂⟩ :=
    exists_size (Cf := Cf) (C₀ := C₀) (C₂ := C₂) (Kr := Kr) hc₅ hη0 hKf
  set M := max 1 (16 * C₃ / (c₅ * η)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * C₃ ≤ c₅ * η / 8 * M := by
    have h1 : 16 * C₃ / (c₅ * η) ≤ M := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  refine ⟨2 * C₁ + 3, c₅ * η / 2, K,
    min (Real.exp (-Real.exp M)) (min (min ρa ρf) (min ρb ρr)), by positivity, by positivity, hK1,
    by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, hTu, huρ⟩ := low_facts hM1 hρ (hρ1.trans_le (min_le_left _ _)) hT
  have hρ2 := hρ1.trans_le (min_le_right _ _)
  obtain ⟨La, hLa, hins⟩ := hins ρ T hρ
    (hρ2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hT
  obtain ⟨Lf, hLf, hfield⟩ := hfield ρ T hρ
    (hρ2.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hT
  have hstate := hstate ρ hρ (hρ2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Lr, hLr, hrem⟩ := hrem ρ T hρ
    (hρ2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  refine ⟨max La (max Lf Lr), by positivity, fun L m n k B hL hm hn1 hn2 hk hs hk16 hB => ?_⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hLa' : La ≤ L := (le_max_left _ _).trans hL
  have hLf' : Lf ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLr' : Lr ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := hLa.trans_le hLa'
  have ht0 : 0 < 1 / T := one_div_pos.2 hT.1
  exact shortage_at hv.measurable hC₁ hC₂ hC₃ hC₀ hc₅ hη0 hη8 hηC hK1 hε1 hεf hKC₂ hM1 hM2 hρ
    hT.1 hu
    hTu huρ hL0 hn1 hn2 hs hB (fun j => hins L m j hLa')
    (fun j h1 h2 => hrem L m j k hLr' hm h1 h2 hk (hKKr.trans hs) hk16)
    (fun j h1 => hfield L m j k B hLf' hm h1 hk (hKKf.trans hs) hB)
    (fun q l i D₂ hq hi hD => hstate L q η (1 / T) m l i k B D₂ hL0 ht0 hq hη0.le
      (hη8.trans (by norm_num)) hB (hK1.trans hs) hi hD)
    (fun q w hq hw => hcol L q w (1 / T) m n k B hL0 ht0 hq hw) hideal

end BoseGas2D.Gas.Shortage
