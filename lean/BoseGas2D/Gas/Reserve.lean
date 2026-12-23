-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.Contact
import BoseGas2D.Gas.ReserveStrong
import BoseGas2D.Gas.ReserveChoice

/-!
# Many strongly good legs in good surroundings

Lemma 7.4, the deterministic part.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open Classical in
/-- Good surroundings of the box `x`. At the three cuts every box nearby contains between `c μ` and `C μ`
points, `μ = ρ s²`, and at most `a₀ μ` points with another point within `ζ/√ρ`. At most `a₀ μ` arms on
each side are long and visit the neighbourhood of `x`, and all visiting arms are regular. -/
structure IsGoodEnvironment (ρ L ζ c C a₀ D ε c₀ C₀ h : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ}
    (P Q : Fin n → Fin (j' + 1) → Plane) (b : Fin n → Plane) (x : Fin 2 → ZMod k) : Prop where
  counts : ∀ X ∈ ({fun i => P i 0, fun i => Q i 0, b} : Set (Fin n → Plane)), ∀ y ∈ boxNear 200 {x},
    c * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i => boxOf L k (X i) = y).card ∧
    (Finset.univ.filter fun i => boxOf L k (X i) = y).card ≤ C * (ρ * (L / k) ^ 2) ∧
    (Finset.univ.filter fun i => boxOf L k (X i) = y ∧
      ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ ζ / √ρ).card ≤ a₀ * (ρ * (L / k) ^ 2)
  long_first : (Finset.univ.filter fun i => IsLong (D * √((j' + 1) * h)) (withEnd (P i) (Q i 0)) ∧
    Visits L 150 x (withEnd (P i) (Q i 0))).card ≤ a₀ * (ρ * (L / k) ^ 2)
  long_second : (Finset.univ.filter fun i => IsLong (D * √((j' + 1) * h)) (withEnd (Q i) (b i)) ∧
    Visits L 150 x (withEnd (Q i) (b i))).card ≤ a₀ * (ρ * (L / k) ^ 2)
  regular_first : ∀ i, Visits L 150 x (withEnd (P i) (Q i 0)) →
    IsRegularArm ρ ε c₀ C₀ h (withEnd (P i) (Q i 0))
  regular_second : ∀ i, Visits L 150 x (withEnd (Q i) (b i)) →
    IsRegularArm ρ ε c₀ C₀ h (withEnd (Q i) (b i))

namespace Reserve

section Environment

variable {v : ℝ → ℝ≥0∞} {ρ ε L h c₀ C₀ R C₁ e ζ c C D K η ν : ℝ} {k n j' : ℕ} [NeZero k]
  {P Q : Fin n → Fin (j' + 1) → Plane} {b : Fin n → Plane} {x : Fin 2 → ZMod k}

open Classical in
/-- The number of candidates in good surroundings. -/
private theorem half_le_card_candidates (hρ : 0 < ρ) (hL : 0 < L) (hc : 0 < c) (hD : 0 < D)
    (hshort : D * √((j' + 1) * h) ≤ L / k / 4)
    (hE : IsGoodEnvironment ρ L ζ c C (c / 200) D ε c₀ C₀ h P Q b x) :
    c / 2 * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i =>
      IsCandidate L (ζ / √ρ) (D * √((j' + 1) * h)) P Q b x i).card := by
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hμ0 : 0 < c * (ρ * (L / k) ^ 2) := by positivity
  have h1 := card_candidates_ge hL P Q b x (d := D * √((j' + 1) * h))
    (A := c / 200 * (ρ * (L / k) ^ 2)) (r := ζ / √ρ) (by linarith) (by positivity) (by positivity)
    (fun X hX y hy => (hE.counts X hX y hy).2.2) hE.long_first hE.long_second
  have h2 := (hE.counts (fun i => P i 0) (by simp) x (self_mem_boxNear 200 x)).1
  linarith

/-- The number of visitors in good surroundings. -/
private theorem visitorCount_le (hρ : 0 < ρ) (hL : 0 < L) (hc : 0 < c) (hC : 0 < C)
    (hshort : D * √((j' + 1) * h) ≤ L / k / 4)
    (hE : IsGoodEnvironment ρ L ζ c C (c / 200) D ε c₀ C₀ h P Q b x) :
    (visitorCount L P Q b x : ℝ) ≤ 2 * (91809 * C + c) * (ρ * (L / k) ^ 2) := by
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hμ0 : 0 < c * (ρ * (L / k) ^ 2) := by positivity
  have hM : 0 ≤ C * (ρ * (L / k) ^ 2) := by positivity
  have h1 := card_visitors_le hL P (fun i => Q i 0) x (d := D * √((j' + 1) * h)) (by linarith) hM
    (fun y hy => (hE.counts (fun i => P i 0) (by simp) y hy).2.1) hE.long_first
  have h2 := card_visitors_le hL Q b x (d := D * √((j' + 1) * h)) (by linarith) hM
    (fun y hy => (hE.counts (fun i => Q i 0) (by simp) y hy).2.1) hE.long_second
  unfold visitorCount visitors
  push_cast
  linarith

open Classical in
/-- Strongly good legs in good surroundings, for given scales and a small mean loss. -/
private theorem card_strong_ge (hv : IsRepulsive v) (hR : ∀ r, R < r → v r = 0)
    (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (m : ℕ) (hζ : 0 < ζ) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hlen : IsLengthScale ρ ε ζ K R C η D (L / k) ((j' + 1) * h))
    (hE : IsGoodEnvironment ρ L ζ c C (c / 200) D ε c₀ C₀ h P Q b x)
    (hη : 0 < η) (hη1 : 4 * η ≤ 1) (hην : 5 * η ≤ ν)
    (hmean : ∀ N M : ℕ, (N : ℝ) ≤ 2 * (91809 * C + c) * (ρ * (L / k) ^ 2) →
      c / 2 * (ρ * (L / k) ^ 2) ≤ M → 5 * (M * baseLoss ρ e N) +
        C₁ / Real.log (1 / ρ) * (N * (realBound ρ ε C₁ D (ζ / √ρ) ((j' + 1) * h) +
          4 * (cellBound ρ ε C₁ (ζ / √ρ) ((j' + 1) * h) (L / k) M / (L / k) ^ 2))) ≤ η * M) :
    c / 4 * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
      IsStrong v L h m (L / k) (guardRadius ρ) ν P Q b i).card := by
  have hρ := H.density
  have hs := H.side_pos
  have hr : 0 < ζ / √ρ := by positivity
  have hScard := half_le_card_candidates hρ H.side hc hD hlen.short hE
  have hN := visitorCount_le hρ H.side hc hC hlen.short hE
  set S := Finset.univ.filter fun i => IsCandidate L (ζ / √ρ) (D * √((j' + 1) * h)) P Q b x i
  have hScand : ∀ i ∈ S, IsCandidate L (ζ / √ρ) (D * √((j' + 1) * h)) P Q b x i := fun i hi =>
    (Finset.mem_filter.1 hi).2
  have hsum : ∑ i ∈ S, totalLoss ρ ε L h C₁ e P Q b x i ≤ ENNReal.ofReal (η * S.card) :=
    (sum_totalLoss_le H hD hr hlen.window hlen.short S hScand).trans
      (ENNReal.ofReal_le_ofReal (hmean _ _ hN hScard))
  have hhalf := half_card_le S _ hη hsum
  refine le_trans (by linarith) (hhalf.trans ?_)
  refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
  obtain ⟨hiS, hi⟩ := Finset.mem_filter.1 hi
  have hcand := hScand i hiS
  refine Finset.mem_filter.2 ⟨Finset.mem_univ i, hcand.box, ?_⟩
  refine isStrong_of_totalLoss hv hR H m hlen.guard_isolation hlen.short hcand hE.regular_first
    hE.regular_second hη hη1 hην hi fun dd cc => ?_
  exact (volume_excluded_le H.side hlen.guard_pos hlen.guard_le (fun i => Q i 0) hcand.box
    (M := C * (ρ * (L / k) ^ 2)) (by positivity)
    (fun y hy => (hE.counts (fun i => Q i 0) (by simp) y hy).2.1) dd cc).trans
      (ENNReal.ofReal_le_ofReal hlen.area)

end Environment

end Reserve

open Classical in
/-- **Reserve.** In good surroundings a fraction of the legs that begin in the box `x` is strongly good. -/
theorem exists_reserve {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (ν c C c₀ C₀ : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hC : 0 < C) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ D ζ K : ℝ, 0 < D → 0 < ζ → 1 ≤ K → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B ≥ B₀,
      ∃ ε ρ₁ : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ →
        ∀ (L h : ℝ) (m n k j' : ℕ) [NeZero k], 0 < L → 0 < h → h ≤ 1 → 1000 ≤ k →
          IsScale ρ L K B k ((j' + 1) * h) →
          ∀ (P Q : Fin n → Fin (j' + 1) → Plane) (b : Fin n → Plane) (x : Fin 2 → ZMod k),
            IsGoodEnvironment ρ L ζ c C a₀ D ε c₀ C₀ h P Q b x →
              c / 4 * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
                IsStrong v L h m (L / k) (guardRadius ρ) ν P Q b i).card := by
  obtain ⟨R₀, hR₀⟩ := hv.finite_range
  obtain ⟨R, hRdef⟩ : ∃ R, R = max R₀ 1 := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hRdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : ∀ r, R < r → v r = 0 := fun r hr =>
    hR₀ r ((le_max_left _ _).trans_lt (by rwa [hRdef] at hr))
  obtain ⟨C₁, hC₁, hcontact⟩ := exists_contact_bound R c₀ C₀ hRpos hc₀ hC₀
  obtain ⟨c₂, C₂, hc₂, hC₂, hescape⟩ := exists_escape_bound
  refine ⟨c / 200, by positivity, fun D ζ K hD hζ hK => ?_⟩
  -- the constants
  have hCv0 : 0 < 91809 * C + c := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η, η = min ν 1 / 10 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; have := lt_min hν one_pos; positivity
  have hην : 5 * η ≤ ν := by rw [hηdef]; have := min_le_left ν 1; have := lt_min hν one_pos; linarith
  have hη1 : 4 * η ≤ 1 := by rw [hηdef]; have := min_le_right ν 1; linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * C₁ * (91809 * C + c) / c * (22 * Real.exp (D ^ 2 / C₁) + 44) :=
    ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 20 * C₂ / c₂ + G * (512 * C₁ * K / ζ ^ 2) +
    6656 * C₁ ^ 2 * (91809 * C + c) * K := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hq : 0 ≤ 2 * A / η := by positivity
  have hD2 : 0 ≤ 32 * D ^ 2 := by positivity
  refine ⟨1 + 32 * D ^ 2 + 2 * A / η, by linarith, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hBD : 32 * D ^ 2 ≤ B := by linarith
  have hBA : A / B ≤ η / 2 := by
    have h1 : 2 * A / η ≤ B := by linarith
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (1 / 8) (η / (8 * G)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min (by norm_num) (by positivity)
  have hε8 : ε ≤ 1 / 8 := by rw [hεdef]; exact min_le_left _ _
  have hεG : G * (2 * ε) ≤ η / 4 := by
    have h1 : ε ≤ η / (8 * G) := by rw [hεdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ρa, hρa, hρa1, hcontact⟩ := hcontact ε K B hε hε8 hK hB1
  obtain ⟨ρb, hρb, hρb1, hsmall⟩ :=
    Reserve.exists_isSmallDensity hε ζ K B R C (91809 * C + c) η
  refine ⟨ε, min ρa ρb, hε, hε8, lt_min hρa hρb, ?_⟩
  intro ρ hρ hρ1 L h m n k j' _ hL hh hh1 hk hS P Q b x hE
  have hρa' : ρ < ρa := hρ1.trans_le (min_le_left _ _)
  have hρlt : ρ < 1 := hρa'.trans hρa1
  have hsm := hsmall ρ hρ (hρ1.trans_le (min_le_right _ _))
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  have hδ : 0 < (j' + 1) * h := by positivity
  have hlen := Reserve.isLengthScale hρ hρlt hε hζ hK hB1 hC hη hD hBD hs hδ hS hsm
  have hℓ1 := hsm.one_le
  have hμ2 := (Reserve.scale_bounds hρ (by linarith) hS).2
  have H : Reserve.IsContactScale ρ ε L h c₀ C₀ R C₁
      (C₂ * Real.exp (-c₂ * (L / k) ^ 2 / ((j' + 1) * h))) k j' :=
    { density := hρ
      density_lt := hρlt
      side := hL
      step := hh
      boxes := hk
      range := hlen.range_le
      const := hC₁
      escape_nonneg := by positivity
      contact := fun a z l haz hl h1 h2 =>
        hcontact ρ hρ hρa' L h k j' hL hh hh1 (by omega) hS a z l haz hl h1 h2
      escape := fun a z haz => hescape h (L / k) j' a z hh hs haz }
  refine Reserve.card_strong_ge hv hR H m hζ hc hC hD hlen hE hη hη1 hην fun N M hN hM => ?_
  refine Reserve.mean_le hρ hρlt hC₁ hζ hδ hs hK hB1 hc hCv0 hc₂ hC₂ hε hℓ1 hμ2 hS.time_upper
    hlen.log_window hN hM ?_ ?_ ?_
  · rw [← hG, ← hA]
    exact hBA
  · rw [← hG]
    exact hεG
  · have h1 := hsm.visitors_le
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ (by linarith)]
    linarith

end BoseGas2D.Gas
