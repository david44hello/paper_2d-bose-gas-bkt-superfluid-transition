-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.Reserve
import BoseGas2D.Gas.Counts
import BoseGas2D.Gas.Isolation
import BoseGas2D.Gas.Visits
import BoseGas2D.Gas.FreePaths
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.EnvironmentMean
import BoseGas2D.Gas.EnvironmentVisits
import BoseGas2D.Gas.EnvironmentGood
import BoseGas2D.Gas.EnvironmentScale

/-!
# Lemma 7.4

Except on a sparse random set of boxes, every box supplies many strongly good legs, and there are not
too many legs near it.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open Classical in
/-- The box `x` supplies at least `c₁ μ` strongly good legs, `μ = ρ s²`, and at most `C₂ μ` legs begin or
end in its neighbourhood. -/
def IsReserved (v : ℝ → ℝ≥0∞) (ρ L h ν c₁ C₂ : ℝ) (m : ℕ) {k : ℕ} [NeZero k] {n j' : ℕ}
    (P Q : Fin n → Fin (j' + 1) → Plane) (b : Fin n → Plane) (x : Fin 2 → ZMod k) : Prop :=
  c₁ * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
      IsStrong v L h m (L / k) (guardRadius ρ) ν P Q b i).card ∧
    (Finset.univ.filter fun i => boxOf L k (P i 0) ∈ boxNear 60 {x}).card ≤ C₂ * (ρ * (L / k) ^ 2) ∧
    (Finset.univ.filter fun i => boxOf L k (b i) ∈ boxNear 60 {x}).card ≤ C₂ * (ρ * (L / k) ^ 2)

open Classical in
/-- Good surroundings and a reserve of strongly good legs. -/
private theorem Environment.isReserved_of_good {v : ℝ → ℝ≥0∞} {ρ L ζ ν c C a₀ D ε c₀ C₀ h : ℝ} {m k : ℕ}
    [NeZero k] {n j' : ℕ} {P Q : Fin n → Fin (j' + 1) → Plane} {b : Fin n → Plane} {x : Fin 2 → ZMod k}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hgood : IsGoodEnvironment ρ L ζ c C a₀ D ε c₀ C₀ h P Q b x)
    (hres : c / 4 * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
      IsStrong v L h m (L / k) (guardRadius ρ) ν P Q b i).card) :
    IsReserved v ρ L h ν (c / 4) (121 ^ 2 * C) m P Q b x := by
  have hM : 0 ≤ C * (ρ * (L / k) ^ 2) := by positivity
  have hnum : ((2 * (60 : ℕ) + 1 : ℝ)) ^ 2 = 121 ^ 2 := by norm_num
  refine ⟨hres, ?_, ?_⟩
  · have h1 := Environment.card_near_le (r := 60) (r' := 200) (by norm_num) hM (fun i => P i 0) x
      fun y hy => (hgood.counts _ (by simp) y hy).2.1
    rwa [hnum, ← mul_assoc] at h1
  · have h1 := Environment.card_near_le (r := 60) (r' := 200) (by norm_num) hM b x
      fun y hy => (hgood.counts _ (by simp) y hy).2.1
    rwa [hnum, ← mul_assoc] at h1

open Classical in
/-- The union bound for given bounds of the single kinds of failure. -/
private theorem Environment.not_reserved_le {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {q q' : ℝ}
    (Hunion : ∀ {v : ℝ → ℝ≥0∞} (_ : IsRepulsive v) {L T : ℝ} (_ : 0 < L) (_ : 0 < T)
      (m n j k : ℕ) [NeZero k] (E : Environment.Kind → (Fin 2 → ZMod k) → Set (Legs n j)),
      (∀ t y, MeasurableSet (E t y)) →
      (∀ t (U : Finset (Fin 2 → ZMod k)), U.Nonempty →
        gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, w ∈ E t y then 1 else 0) ≤
          ENNReal.ofReal (q' ^ U.card)) →
      ∀ (V : Finset (Fin 2 → ZMod k)) (G : Legs n j → Prop),
        (∀ w, G w → ∀ x ∈ V, ∃ t, ∃ y ∈ boxNear 200 {x}, w ∈ E t y) →
        gridMean v L T m (fun w : Legs n j => if G w then 1 else 0) ≤ ENNReal.ofReal (q ^ V.card))
    {ρ L T ζ ν c C a₀ D ε c₀ C₀ h g g' : ℝ} {m k n j j' : ℕ} [NeZero k] (hL : 0 < L) (hT : 0 < T)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hj : 2 * (j' + 1) ≤ j)
    (hlong : IsRareTest L h g {w : Fin (j' + 1 + 1) → Plane | IsLong (D * √((j' + 1) * h)) w})
    (hirr : IsRareTest L h g' {w : Fin (j' + 1 + 1) → Plane | ¬IsRegularArm ρ ε c₀ C₀ h w})
    (h₁ : ∀ (U : Finset (Fin 2 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, (Finset.univ.filter fun i => boxOf L k (w i a) = b).card < c * (ρ * (L / k) ^ 2)
        then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₂ : ∀ (U : Finset (Fin 2 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, C * (ρ * (L / k) ^ 2) < (Finset.univ.filter fun i => boxOf L k (w i a) = b).card
        then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₃ : ∀ (U : Finset (Fin 2 → ZMod k)) (a : Fin (j + 1)), gridMean v L T m (fun w : Legs n j =>
      if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 2) < (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
        ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ ζ / √ρ).card
          then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₄ : ∀ (U : Finset (Fin 2 → ZMod k)), U.Nonempty → ∀ (a : ℕ) (ha : a + (j' + 1) ≤ j),
      gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, a₀ * (ρ * (L / k) ^ 2) ≤ Environment.visitors L 150
        {w : Fin (j' + 1 + 1) → Plane | IsLong (D * √((j' + 1) * h)) w}
          (fun i => Environment.armAt a ha (w i)) y then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (h₅ : ∀ (U : Finset (Fin 2 → ZMod k)), U.Nonempty → ∀ (a : ℕ) (ha : a + (j' + 1) ≤ j),
      gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, (1 : ℝ) ≤ Environment.visitors L 150
        {w : Fin (j' + 1 + 1) → Plane | ¬IsRegularArm ρ ε c₀ C₀ h w}
          (fun i => Environment.armAt a ha (w i)) y then 1 else 0) ≤ ENNReal.ofReal (q' ^ U.card))
    (hres : ∀ (P Q : Fin n → Fin (j' + 1) → Plane) (b : Fin n → Plane) (x : Fin 2 → ZMod k),
      IsGoodEnvironment ρ L ζ c C a₀ D ε c₀ C₀ h P Q b x →
        c / 4 * (ρ * (L / k) ^ 2) ≤ (Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
          IsStrong v L h m (L / k) (guardRadius ρ) ν P Q b i).card) (V : Finset (Fin 2 → ZMod k)) :
    gridMean v L T m (fun w : Legs n j => if ∀ x ∈ V,
      ¬IsReserved v ρ L h ν (c / 4) (121 ^ 2 * C) m (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
      ENNReal.ofReal (q ^ V.card) := by
  have hE := Environment.measurableSet_failure (n := n) L (ζ / √ρ) (c * (ρ * (L / k) ^ 2))
    (C * (ρ * (L / k) ^ 2)) (a₀ * (ρ * (L / k) ^ 2)) (k := k) hj hlong.measurable hirr.measurable
  have hU := fun t (U : Finset (Fin 2 → ZMod k)) (hU : U.Nonempty) =>
    Environment.gridMean_failure_le hj (h₁ U) (h₂ U) (h₃ U) (h₄ U hU) (h₅ U hU) t
  have hmain := Hunion hv hL hT m n j k _ hE hU V
    (fun w => ∀ x ∈ V, ¬IsReserved v ρ L h ν (c / 4) (121 ^ 2 * C) m (fun i => firstArm hj (w i))
      (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x) (by
      intro w hw x hx
      by_contra! hno
      have hgood := Environment.isGoodEnvironment_of_no_failure hj w x hno
      exact hw x hx (Environment.isReserved_of_good hC hρ hgood (hres _ _ _ x hgood)))
  exact le_trans (Environment.gridMean_if_le fun w hw => hw) hmain

open Classical in
/-- **Lemma 7.4.** The probability that all boxes in `V` fail. -/
theorem exists_environment {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (ν q : ℝ) (hν : 0 < ν) (hq : 0 < q) :
    ∃ c₁ C₂ K B ρ₁ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ 1 ≤ K ∧ 1 ≤ B ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k], L₁ ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n →
        (n : ℝ) ≤ 2 * ρ * L ^ 2 → IsScale ρ L K B k (1 / T / 2 ^ q₀) →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (V : Finset (Fin 2 → ZMod k)),
              gridMean v L T m (fun w : Legs n (2 ^ p - 1) => if ∀ x ∈ V,
                  ¬IsReserved v ρ L (1 / T / 2 ^ p) ν c₁ C₂ m (fun i => firstArm hj (w i))
                    (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x then 1 else 0) ≤
                ENNReal.ofReal (q ^ V.card) := by
  obtain ⟨c, C, hc, hC, Hcount⟩ := exists_count_bounds hv
  obtain ⟨c₀, C₀, hc₀, hC₀, Hirr⟩ := exists_isRareTest_irregular
  obtain ⟨a₀, ha₀, Hres⟩ := exists_reserve hv ν c C c₀ C₀ hν hc hC hc₀ hC₀
  obtain ⟨q', hq', hq'1, Hunion⟩ := Environment.exists_union_bound Environment.Kind 200 q hq
  obtain ⟨K₀, hK₀, Hcount⟩ := Hcount q' hq'
  obtain ⟨ζ, K₁, hζ, -, hK₁, Hiso⟩ := exists_isolation_bound hv a₀ q' ha₀ hq'
  obtain ⟨κ, Cv, K₂, g₀, ρv, hκ, hCv, hK₂, hg₀, hρv, Hvis⟩ := Environment.exists_visitors_bound hv 150
  obtain ⟨κ₁, C₁, hκ₁, hC₁, Hlong⟩ := exists_isRareTest_long
  obtain ⟨D, hD, hDg, hDκ, hDC⟩ :=
    Environment.exists_long_constant (C₁ := C₁) (C := Cv) (g₀ := g₀) hκ hκ₁ ha₀
  -- the side of the boxes
  set K : ℝ := max K₀ (max K₁ K₂) with hK
  have hKK₀ : K₀ ≤ K := le_max_left _ _
  have hKK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK1 : 1 ≤ K := hK₀.trans hKK₀
  have hK0 : 0 < K := by linarith
  -- the parameter of the irregular visits
  obtain ⟨lam, hlam0, hlamq⟩ := Environment.exists_visit_parameter hq' hq'1
  -- the length of the arms
  obtain ⟨B₀, hB₀, Hres⟩ := Hres D ζ K hD hζ hK1
  set B : ℝ := max B₀ (max (8 * K) (max (2 / κ) (2 * lam / κ))) with hB
  have hBB₀ : B₀ ≤ B := le_max_left _ _
  have hB8 : 8 * K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBκ : 2 / κ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBlam : 2 * lam / κ ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB1 : 1 ≤ B := hB₀.trans hBB₀
  have hB0 : 0 < B := by linarith
  obtain ⟨ε, ρr, hε, hε8, hρr, Hres⟩ := Hres B hBB₀
  obtain ⟨ρi, hρi, -, Hirr⟩ := Hirr ε hε hε8
  obtain ⟨ρc, hρc, Hcount⟩ := Hcount K hKK₀
  obtain ⟨ρs, hρs, Hiso⟩ := Hiso K hKK₁
  obtain ⟨ρl, hρl, Hlarge⟩ := Environment.exists_log_large (a₀ := a₀) (q' := q') (g₀ := g₀) (lam := lam)
    (κ := κ) (K := K) (C := Cv) (B := B) ha₀ hq' hκ hK0
  refine ⟨c / 4, 121 ^ 2 * C, K, B, min ρv (min ρr (min ρi (min ρc (min ρs ρl)))), by positivity,
    by positivity, hK1, hB1, by positivity, fun ρ T hρ hρ' hT => ?_⟩
  simp only [lt_min_iff] at hρ'
  obtain ⟨hv', hr', hi', hc', hs', hl'⟩ := hρ'
  obtain ⟨hl8, hla, hlg, hllam, hlC, hlB⟩ := Hlarge ρ hρ hl'
  set l : ℝ := Real.log (1 / ρ) with hl
  have hl0 : 0 < l := (Real.exp_pos 8).trans_le hl8
  have hu : 0 < energyScale ρ := div_pos hρ hl0
  have hT0 : 0 < T := hT.1
  obtain ⟨L₁, hL₁, Hcount⟩ := Hcount ρ T hρ hc' hT
  obtain ⟨L₂, hL₂, Hiso⟩ := Hiso ρ T hρ hs' hT
  obtain ⟨L₃, hL₃, Hvis⟩ := Hvis ρ T hρ hv' hT
  refine ⟨max (1 + 4 * K * 1000 ^ 2 / energyScale ρ) (max L₁ (max L₂ L₃)),
    lt_max_of_lt_right (lt_max_of_lt_left hL₁), ?_⟩
  intro L m n k q₀ _ hL hm hn hn' hs
  simp only [max_le_iff] at hL
  obtain ⟨hLk, hLL₁, hLL₂, hLL₃⟩ := hL
  have hL0 : 0 < L := hL₁.trans_le hLL₁
  have hk : 1000 ≤ k := Environment.le_card_side hu hK0 hLk hs
  have hn4 : (n : ℝ) ≤ 4 * ρ * L ^ 2 := by
    have : 0 ≤ ρ * L ^ 2 := by positivity
    linarith
  -- the number of particles in a box
  set μ : ℝ := ρ * (L / k) ^ 2 with hμ
  have hμl : K * l ≤ μ := Environment.mul_log_le hρ hl0 hs
  have hμu : μ ≤ 4 * K * l := Environment.le_mul_log hρ hl0 hs
  have hlμ : l ≤ μ := (le_mul_of_one_le_left hl0.le hK1).trans hμl
  have hμ0 : 0 < μ := hl0.trans_le hlμ
  -- the time of the arms
  have hδu := Environment.time_mul_energy_le hρ hl0 hB0 hB8 hs
  obtain ⟨q₁, hq3, hqq, hqu, hqu'⟩ := Environment.exists_long_time hρ hT hl8 hδu
  have hside : K₂ ≤ (L / k) ^ 2 * energyScale ρ := hKK₂.trans hs.side_lower
  -- the bounds for the single kinds of failure
  obtain ⟨p₁, hp₁⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.2
    fun U : Finset (Fin 2 → ZMod k) => Filter.eventually_atTop.2
      (Hcount L m n k U hLL₁ hm hn hn' hs.pos hs.side_lower hs.side_upper))
  obtain ⟨p₂, hp₂⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.2
    fun U : Finset (Fin 2 → ZMod k) => Filter.eventually_atTop.2
      (Hiso L m n k U hLL₂ hm hn' hs.pos hs.side_lower hs.side_upper))
  have hnumlong := Environment.long_number ha₀ hμ0.le hlμ hDC hla
  have hnumirr := Environment.irregular_number hCv.le (Real.exp_pos _).le hμu hlC hlamq
  obtain ⟨p₃, hp₃⟩ := Hvis L m n k q₁ q₀ (κ₁ * D ^ 2 - C₁) 1 (a₀ * μ) q' hLL₃ hm hn4 hside hq3 hqq hqu
    hqu' hDg zero_le_one hDκ (Environment.mul_time_le hκ hB0 hs zero_le_one (by rwa [mul_one])) hnumlong
  obtain ⟨p₄, hp₄⟩ := Hvis L m n k q₁ q₀ (8 * l) lam 1 q' hLL₃ hm hn4 hside hq3 hqq hqu
    hqu' hlg hlam0 hllam (Environment.mul_time_le hκ hB0 hs hlam0 hBlam) hnumirr
  obtain ⟨p₅, hp₅⟩ := pow_unbounded_of_one_lt (1 / T) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨max p₁ (max p₂ (max p₃ (max p₄ p₅))), fun p hp hqp j' hj' hj V => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hp
  obtain ⟨hpp₁, hpp₂, hpp₃, hpp₄, hpp₅⟩ := hp
  -- the time grid
  set h : ℝ := 1 / T / 2 ^ p with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := Environment.step_le_one hp₅ hpp₅
  have hjh : ((j' + 1 : ℕ) : ℝ) * h = 1 / T / 2 ^ q₀ := Environment.steps_mul hqp hj'
  have hjh' : ((j' : ℝ) + 1) * h = 1 / T / 2 ^ q₀ := by
    rw [← hjh]
    push_cast
    ring
  have hlongtest : IsRareTest L h (κ₁ * D ^ 2 - C₁)
      {w : Fin (j' + 1 + 1) → Plane | IsLong (D * √((j' + 1) * h)) w} := by
    have h1 := Hlong L h D (j' + 1) hL0 hh0 hD.le (by omega)
    rwa [Nat.cast_add_one] at h1
  have hirrtest : IsRareTest L h (8 * l)
      {w : Fin (j' + 1 + 1) → Plane | ¬IsRegularArm ρ ε c₀ C₀ h w} := by
    refine (Hirr ρ hρ hi' L h hL0 hh0 hh1).1 (j' + 1) ?_ ?_
    · rw [hjh]
      exact Environment.inv_density_le_time hρ hl0 hB0 hlB hs
    · rw [hjh]
      exact Environment.time_le_inv_density_sq hρ hl0 hB0 hB8 hs
  have hscale : IsScale ρ L K B k ((j' + 1) * h) := by rwa [hjh']
  refine Environment.not_reserved_le (m := m) (n := n) (k := k) (c := c) (C := C) (a₀ := a₀) (ζ := ζ)
    hv Hunion hL0 hT0 hC.le hρ.le hj hlongtest hirrtest ?_ ?_ ?_ ?_ ?_
      (Hres ρ hρ hr' L h m n k j' hL0 hh0 hh1 hk hscale) V
  · intro U a
    refine le_of_eq_of_le ?_ (hp₁ p hpp₁ U a).2
    congr!
  · intro U a
    refine le_of_eq_of_le ?_ (hp₁ p hpp₁ U a).1
    congr!
  · intro U a
    refine le_of_eq_of_le ?_ (hp₂ p hpp₂ U a)
    congr!
  · exact fun U hU => hp₃ p hpp₃ hqp U hU (j' + 1) hj' _ hlongtest
  · exact fun U hU => hp₄ p hpp₄ hqp U hU (j' + 1) hj' _ hirrtest

end BoseGas2D.Gas
