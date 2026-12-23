-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
import BoseGas2D.Gas.Expansion
import BoseGas2D.Gas.ArmExpansionTools
import BoseGas2D.Gas.ArmExpansionMean

/-!
# The positive expansion for the arms of one side

The arms of the legs in a set `G` interact with fixed arms of the other legs and among each other. The
integral over these arms is the product of the kernels of the single arms times a sum of nonnegative
weights over subsets `S` of `G`. The weight of `S` depends on the end points of the arms in `S` only.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

open ArmExpansion

open Classical in
/-- **Expansion for arms.** The arms go from `a i` to `z i`, `i ∈ G`, the fixed arms are `c i`, `i ∉ G`. -/
theorem exists_arm_expansion (K : ℕ) (q₁ : ℝ) (hq₁ : 0 < q₁) : ∃ η : ℝ, 0 < η ∧
    ∀ (v : ℝ → ℝ≥0∞) (N n m j' : ℕ) (s h r₀ B ε : ℝ), IsRepulsive v →
      IsArmScale v N s h r₀ B ε η m j' → ∀ G : Finset (Fin n),
      ∃ U : Finset (Fin n) → (Fin n → Fin (j' + 1) → Plane) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞,
        (∀ S, Measurable fun x : (Fin n → Fin (j' + 1) → Plane) × (Fin n → Plane) × (Fin n → Plane) =>
          U S x.1 x.2.1 x.2.2) ∧
        (∀ S c c' a a' z z', (∀ i ∉ G, c i = c' i) → (∀ i ∈ S, a i = a' i ∧ z i = z' i) →
          U S c a z = U S c' a' z') ∧
        ∀ c a z,
          (∀ i ∈ G, ‖z i - a i‖ ≤ 6 * s ∧ ENNReal.ofReal (heat ((j' + 1) * h) (z i - a i) / 2) ≤
            armKernel v (N * s) h m s Gᶜ c (a i) (z i)) →
          (∀ i ∈ G, ∀ i' ∈ G, i ≠ i' →
            r₀ < torusNorm (N * s) (a i - a i') ∧ r₀ < torusNorm (N * s) (z i - z i')) →
          ((∀ i ∈ G, (G.filter fun i' => torusNorm (N * s) (a i - a i') ≤ 50 * s).card ≤ K) ∨
            ∀ i ∈ G, (G.filter fun i' => torusNorm (N * s) (z i - z i') ≤ 50 * s).card ≤ K) →
          (∫⁻ w : G → Fin (j' + 1) → Plane, (∏ i, legKernel (heat h) (w i) (fun _ => z i) *
              if Confined (10 * s) (w i) then
                ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v (N * s) h m (w i) (c i'))) else 0) *
              ENNReal.ofReal (Real.exp (-pairSum (legEnergy v (N * s) h m) w))
                ∂Measure.pi fun i : G => startLegs (a i) j') =
            (∏ i ∈ G, armKernel v (N * s) h m s Gᶜ c (a i) (z i)) * ∑ S ∈ G.powerset, U S c a z ∧
          ∀ D ⊆ G, ∑ S ∈ G.powerset with D ⊆ S, U S c a z ≤
            ENNReal.ofReal (q₁ ^ D.card) * ∑ S ∈ G.powerset, U S c a z := by
  obtain ⟨η₀, hη₀, -, H⟩ := exists_positive_expansion K
  obtain ⟨η', hη', hle, hq, hq3, hq1⟩ := exists_small K hq₁ hη₀
  refine ⟨η' / 4, by positivity, fun v N n m j' s h r₀ B ε hv hS G => ?_⟩
  set q := η' ^ (1 / (4 + 4 * (K : ℝ)))
  have hvm := hv.measurable
  have hh := hS.step
  refine ⟨fun S c a z => armWeight v (N * s) h m s q G S c a z,
    fun S => measurable_armWeight hvm (N * s) hh.le m s q G S,
    fun S c c' a a' z z' hc haz => armWeight_congr v (N * s) h m s q G S hc haz, ?_⟩
  intro c a z hgood hsep hdeg
  have h0 : ∀ i : G, armKernel v (N * s) h m s Gᶜ c (a i) (z i) ≠ 0 := fun i =>
    armKernel_ne_zero hh (hgood i i.2).2
  have hdegree : ∀ x : G, (nearGraph (N * s) (21 * s) fun i : G => a i).degree x ≤ K :=
    fun x => degree_le hS.side (fun i hi => (hgood i hi).1) hdeg x
  have hmean : ∀ e ∈ (nearGraph (N * s) (21 * s) fun i : G => a i).edgeFinset,
      ∫ w, edgeDefect v (N * s) h m e w
        ∂(Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) ≤ η' := by
    intro e he
    induction e with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have h1 := integral_edgeDefect_le hvm (by positivity) hS hgood hsep he.ne
      linarith
  obtain ⟨hpos, hid, hincl⟩ := H (fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i))
    (nearGraph (N * s) (21 * s) fun i : G => a i) (edgeDefect v (N * s) h m) η' hdegree
    (measurable_edgeDefect hvm (N * s) h m) (edgeDefect_mem v (N * s) hh.le m)
    (dependsOn_edgeDefect v (N * s) h m) hη' hle hmean
  have hW : ∀ S' : Finset G, 0 ≤ rawWeight v (N * s) h m s q G S' c a z := fun S' =>
    mul_nonneg (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg (by linarith) _)) (hpos S').le
  have hU : ∀ S, armWeight v (N * s) h m s q G S c a z =
      ENNReal.ofReal (rawWeight v (N * s) h m s q G (S.subtype (· ∈ G)) c a z) := fun S =>
    armWeight_eq hvm (N * s) h m s q G S c a z
  have htot : ∑ S ∈ G.powerset, armWeight v (N * s) h m s q G S c a z =
      ENNReal.ofReal (∑ S' : Finset G, rawWeight v (N * s) h m s q G S' c a z) := by
    simp_rw [hU]
    rw [sum_powerset_subtype_univ G fun S' => ENNReal.ofReal (rawWeight v (N * s) h m s q G S' c a z),
      ENNReal.ofReal_sum_of_nonneg fun S' _ => hW S']
  refine ⟨?_, fun D hD => ?_⟩
  · have h1 := lintegral_arms_eq hvm hS h0
    rw [hid] at h1
    rw [htot, ← Finset.prod_coe_sort]
    exact h1
  · have h3 : ∑ S ∈ G.powerset with D ⊆ S, armWeight v (N * s) h m s q G S c a z =
        ENNReal.ofReal (∑ S' : Finset G with D.subtype (· ∈ G) ⊆ S',
          rawWeight v (N * s) h m s q G S' c a z) := by
      simp_rw [hU]
      rw [sum_powerset_subtype hD fun S' => ENNReal.ofReal (rawWeight v (N * s) h m s q G S' c a z),
        ENNReal.ofReal_sum_of_nonneg fun S' _ => hW S']
    have hcard : (D.subtype (· ∈ G)).card = D.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => hD hi]
    have h4 := hincl (D.subtype (· ∈ G))
    rw [hid, hcard] at h4
    rw [h3, htot, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq1 _)
      (Finset.sum_nonneg fun S' _ => hW S')

end BoseGas2D.Gas
