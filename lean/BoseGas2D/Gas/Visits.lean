-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import all BoseGas2D.Gas.RareArms
import BoseGas2D.Gas.FreePaths
import BoseGas2D.Gas.UnfoldHeat
import BoseGas2D.Gas.VisitBoundBoxes
import BoseGas2D.Gas.VisitBoundSum

/-!
# Visits of rare arms

Lemma 7.3 in a general form: the number of visits of arms with a property that is rare for free paths
has exponential moments in the interacting gas.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open VisitBound

open Classical in
/-- **Visits.** The arms are the paths during the time `δ = β/2^q`. The number of prescribed boxes whose
`A`-neighbourhood is visited by an arm of the class `S`, counted with multiplicity. -/
theorem exists_visit_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (A : ℕ) :
    ∃ κ C K g₀ ρ₁ : ℝ, 0 < κ ∧ 0 < C ∧ 1 ≤ K ∧ 0 < g₀ ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k q' q : ℕ) [NeZero k] (U : Finset (Fin 2 → ZMod k)) (g lam : ℝ),
        L₁ ≤ L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 → K ≤ (L / k) ^ 2 * energyScale ρ →
        3 ≤ q' → q' ≤ q → 1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        g₀ ≤ g → 0 ≤ lam → lam ≤ κ * g → lam * (1 / T / 2 ^ q) ≤ κ * (L / k) ^ 2 → U.Nonempty →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ S : Set (Fin (2 ^ (p - q) + 1) → Plane),
            IsRareTest L (1 / T / 2 ^ p) g S →
              gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp (lam *
                ∑ i, ((U.filter fun c =>
                  (fun k' : Fin (2 ^ (p - q) + 1) => w i ⟨min k' (2 ^ p - 1), by omega⟩) ∈ S ∧
                  Visits L A c fun k' : Fin (2 ^ (p - q) + 1) =>
                    w i ⟨min k' (2 ^ p - 1), by omega⟩).card : ℝ)))) ≤
                ENNReal.ofReal (2 * Real.exp (C * (ρ * U.card * (L / k) ^ 2) * Real.exp (-κ * g))) := by
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hlong⟩ := exists_isRareTest_long
  obtain ⟨C, K, ρ₁, hC, hK, hρ₁, hrare⟩ := exists_rare_arms hv 2 one_le_two
  -- the constants
  let κ₂ : ℝ := min (1 / 256) (κ₁ / 512)
  have hκ₂ : 0 < κ₂ := lt_min (by norm_num) (by positivity)
  have hκ₂1 : 256 * κ₂ ≤ 1 := by linarith [min_le_left (1 / 256 : ℝ) (κ₁ / 512)]
  have hκ₂κ₁ : 512 * κ₂ ≤ κ₁ := by linarith [min_le_right (1 / 256 : ℝ) (κ₁ / 512)]
  let κ : ℝ := min (1 / 16) (min (κ₁ / 256) (1 / (16 * (2 * (A : ℝ) + 3) ^ 2)))
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hκ16 : κ ≤ 1 / 16 := min_le_left _ _
  have hκκ₁ : 256 * κ ≤ κ₁ := by
    have : κ ≤ κ₁ / 256 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hκA : 16 * (2 * (A : ℝ) + 3) ^ 2 * κ ≤ 1 := by
    have : κ ≤ 1 / (16 * (2 * (A : ℝ) + 3) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  let sA : ℝ := ∑' i : ℕ, (2 * (i : ℝ) + 1) ^ 2 * Real.exp (-κ₂ * (i : ℝ) ^ 2)
  let sB : ℝ := ∑' i : ℕ, Real.exp (-(κ₁ / 4) * (i : ℝ) ^ 2)
  have hsA : 0 < sA := (summable_colour hκ₂).tsum_pos (fun i => by positivity) 0 (by positivity)
  have hsB : 0 ≤ sB := tsum_nonneg fun i => (Real.exp_pos _).le
  let c₃ : ℝ := Real.exp (((A : ℝ) + 1) ^ 2 + 17 + C₁ / 2)
  have hc₃ : 0 < c₃ := Real.exp_pos _
  let g₀ : ℝ := 16 * C + 16 * sA + 16 * c₃ * sB
  have hg₀ : 0 < g₀ := by positivity
  refine ⟨κ, C * sA, K, g₀, ρ₁, hκ, by positivity, hK, hg₀, hρ₁, fun ρ T hρ hρρ₁ hlow => ?_⟩
  obtain ⟨L₁, hL₁, hmain⟩ := hrare ρ T hρ hρρ₁ hlow
  refine ⟨L₁, hL₁, fun L m n k q' q _ U g lam hL hm hn hKs hq' hq'q hτ1 hτ2 hg hlam hlamg hlamτ
    hU => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hT := hlow.1
  have hg0 : 0 < g := hg₀.trans_le hg
  have hgC : C ≤ g / 16 := by
    have : 0 ≤ 16 * sA + 16 * c₃ * sB := by positivity
    linarith
  have hgsA : Real.exp (-(g / 16)) * sA ≤ 1 := by
    have h1 : sA ≤ g / 16 := by
      have : 0 ≤ 16 * C + 16 * c₃ * sB := by positivity
      linarith
    calc _ ≤ (g / 16)⁻¹ * (g / 16) := by gcongr; exact exp_neg_le_inv (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hgsB : 4 * c₃ * Real.exp (-(g / 4)) * sB ≤ 1 := by
    have h1 : 4 * c₃ * sB ≤ g / 4 := by
      have : 0 ≤ 16 * C + 16 * sA := by positivity
      linarith
    calc _ = Real.exp (-(g / 4)) * (4 * c₃ * sB) := by ring
      _ ≤ (g / 4)⁻¹ * (g / 4) := by gcongr; exact exp_neg_le_inv (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  -- the times
  have hτ0 : 0 < 1 / T / 2 ^ q' := by positivity
  have hu : 0 < energyScale ρ := by
    by_contra hneg
    nlinarith [mul_nonneg hτ0.le (neg_nonneg.2 (not_lt.1 hneg))]
  have hτs : 1 / T / 2 ^ q' ≤ 2 * (L / k) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hu
    nlinarith
  -- the colours
  let b : Fin (k + 1) → ℝ := fun d => g / 16 + κ₂ * ((d : ℕ) : ℝ) ^ 2
  let Ω : Fin (k + 1) → Finset (Fin 2 → ZMod k) := fun d => boxNear (d : ℕ) U
  have hb : ∀ d, C ≤ b d := fun d => hgC.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨p₀, hp₀⟩ := hmain L m n k q q' (k + 1) hL hm hn (NeZero.pos k) hKs hq' hq'q hτ1 hτ2 b Ω hb
    ((sum_exp_colours_le hκ₂ _).trans hgsA)
  refine ⟨p₀, fun p hp hqp S hS => ?_⟩
  have hh : 0 < 1 / T / 2 ^ p := by positivity
  have hδ : ((2 ^ (p - q) : ℕ) : ℝ) * (1 / T / 2 ^ p) = 1 / T / 2 ^ q := by
    have h1 : (2 : ℝ) ^ p = 2 ^ (p - q) * 2 ^ q := by rw [← pow_add, Nat.sub_add_cancel hqp]
    rw [h1]
    push_cast
    field_simp
  have hδτ : 1 / T / 2 ^ q ≤ 1 / T / 2 ^ q' := by
    gcongr
    exact one_le_two
  have key := hp₀ p hp hqp (visitFun L A U lam S) (measurable_visitFun L A U lam hS.measurable)
    (visitFun_nonneg L A U hlam S) (visitFun_add_period hL0 A U lam hS.periodic) (by
      intro σ₁ σ₂ x x' h1 h2 h3 h4
      obtain ⟨M, hMk, hMx, hMx', hM⟩ := exists_colour L hU x x'
      have h5 := bridge_visitFun_le (κ₂ := κ₂) (x := x) (x' := x') hL0 hh Nat.one_le_two_pow hS
        (fun i => hlong L _ i _ hL0 hh (Nat.cast_nonneg i) Nat.one_le_two_pow) hM
        (by rw [hδ]; exact hδτ.trans hτs) (hτ0.trans_le h1) (by linarith) (hτ0.trans_le h3)
        (by linarith) hg0.le hlam hlamg (by rwa [hδ]) hκ.le (by linarith) hκA hκκ₁ hκ₂.le hκ₂1
        hκ₂κ₁ hκ₁ hC₁.le hgsB
      rw [hδ] at h5
      refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
      have hheat : 0 ≤ heat (2 * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x) :=
        Unfold.heat_nonneg (by have := hτ0.trans_le h1; have := hτ0.trans_le h3; positivity) _
      have h6 := Finset.single_le_sum (f := fun d => Real.exp (-2 * b d) *
        (boxRegion L k (Ω d)).indicator 1 x * (boxRegion L k (Ω d)).indicator 1 x' *
          heat (2 * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x))
        (fun d _ => mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (indicator_nonneg (fun _ _ => zero_le_one) _))
          (indicator_nonneg (fun _ _ => zero_le_one) _)) hheat)
        (Finset.mem_univ (⟨M, Nat.lt_succ_of_le hMk⟩ : Fin (k + 1)))
      refine le_trans (le_of_eq ?_) h6
      have h7 : x ∈ boxRegion L k (Ω ⟨M, Nat.lt_succ_of_le hMk⟩) := hMx
      have h8 : x' ∈ boxRegion L k (Ω ⟨M, Nat.lt_succ_of_le hMk⟩) := hMx'
      simp only [indicator_of_mem h7, indicator_of_mem h8, Pi.one_apply, mul_one, b])
  have hsum : ∑ d, ρ * (Ω d).card * (L / k) ^ 2 * Real.exp (-b d) ≤
      ρ * (L / k) ^ 2 * U.card * (Real.exp (-(g / 16)) * sA) := by
    refine le_trans (le_of_eq ?_) (sum_area_le (g := g) hκ₂
      (by positivity : 0 ≤ ρ * (L / k) ^ 2) U (k + 1))
    exact Finset.sum_congr rfl fun d _ => by simp only [Ω, b]; ring
  refine (le_of_eq ?_).trans (key.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [visitFun, Finset.mul_sum]
  · have hexp : Real.exp (-(g / 16)) ≤ Real.exp (-κ * g) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hκ16 hg0.le
      linarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    calc _ ≤ C * (ρ * (L / k) ^ 2 * U.card * (Real.exp (-(g / 16)) * sA)) :=
          mul_le_mul_of_nonneg_left hsum hC.le
      _ = C * sA * (ρ * U.card * (L / k) ^ 2) * Real.exp (-(g / 16)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end BoseGas2D.Gas
