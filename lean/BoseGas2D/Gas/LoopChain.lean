-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopDefs
import BoseGas2D.Gas.CycleSum
import BoseGas2D.Gas.LoopChainOpen
import BoseGas2D.Gas.LoopChainWinding

/-!
# Upper bounds for an open chain and for the winding

In both bounds the loop or the chain through one particle is singled out and its interaction with
everything is dropped.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {E : S → S → ℝ}

/-- The counting of the points outside the marked cycle. -/
private theorem descFactorial_nsmul_mul {n k : ℕ} (hk : k ≤ n) (x y : ℝ≥0∞) :
    n.descFactorial k • (x * ((n - k)! * y)) = n ! * (x * y) := by
  rw [nsmul_eq_mul, ← Nat.factorial_mul_descFactorial hk, Nat.cast_mul]
  ring

/-- One particle starts with the law `μ₁`, and the link that closes its loop is replaced by the
factor `ψ`. -/
theorem open_le_sum_chain {M : S → S → ℝ≥0∞} (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w') (hEs : ∀ w w', E w w' = E w' w)
    (μ₁ : Measure S) [SigmaFinite μ₁] {ψ : S → ℝ≥0∞} (hψ : Measurable ψ) (n : ℕ) :
    ∫⁻ x, ∫⁻ w : Fin n → S, (∑ π : Equiv.Perm (Fin (n + 1)), ∏ i,
        if π i = 0 then ψ ((Fin.cons x w : Fin (n + 1) → S) i) else
          M ((Fin.cons x w : Fin (n + 1) → S) i) ((Fin.cons x w : Fin (n + 1) → S) (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum E (Fin.cons x w : Fin (n + 1) → S)))
          ∂(Measure.pi fun _ => ν) ∂μ₁ ≤
      n ! * ∑ k ∈ Finset.range (n + 1), openChain ν M μ₁ ψ k * part ν M E (n - k) := by
  set G : (Fin (n + 1) → S) → ℝ≥0∞ := fun w =>
    (∑ π : Equiv.Perm (Fin (n + 1)), LoopChain.cutLinks M ψ 0 π w) * LoopChain.boltz E w with hG
  have hmeas : ∀ π : Equiv.Perm (Fin (n + 1)), Measurable fun w : Fin (n + 1) → S =>
      LoopChain.cutLinks M ψ 0 π w * LoopChain.boltz E w := fun π =>
    (LoopChain.measurable_cutLinks hM hψ 0 π).mul (LoopChain.measurable_boltz hE)
  have hGm : Measurable G :=
    (Finset.measurable_sum _ fun π _ => LoopChain.measurable_cutLinks hM hψ 0 π).mul
      (LoopChain.measurable_boltz hE)
  have h1 : ∫⁻ w, G w ∂Measure.pi (LoopChain.mark μ₁ ν 0) =
      ∑ π, LoopChain.chainWeight ν M E μ₁ ψ (Fin (n + 1)) 0 π := by
    simp only [hG, Finset.sum_mul]
    exact lintegral_finsetSum _ fun π _ => hmeas π
  have h2 := sum_perm_by_cycle
    (fun ι [Fintype ι] [DecidableEq ι] => LoopChain.chainWeight ν M E μ₁ ψ ι)
    (fun ι κ _ _ _ _ e a π => LoopChain.chainWeight_relabel ι κ e a π) n
  refine (LoopChain.lintegral_cons μ₁ ν n hGm).trans_le ?_
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← descFactorial_nsmul_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
    ← LoopChain.sum_lintegral_links hM hE, Finset.mul_sum]
  exact nsmul_le_nsmul_right
    (Finset.sum_le_sum fun σ _ => LoopChain.chainWeight_le hM hE hE0 hψ k (n - k) σ) _

/-- The second moment of the total winding. -/
theorem winding_le_sum_loop {W : Type*} [Countable W] {Mu : W → S → S → ℝ≥0∞}
    (hM : ∀ u, Measurable (Function.uncurry (Mu u))) (a : W → ℝ)
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w') (hEs : ∀ w w', E w w' = E w' w)
    (n : ℕ) :
    ∫⁻ w : Fin n → S, (∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → W,
        (∏ i, Mu (u i) (w i) (w (π i))) * ENNReal.ofReal ((∑ i, a (u i)) ^ 2)) *
        ENNReal.ofReal (Real.exp (-pairSum E w)) ∂(Measure.pi fun _ => ν) ≤
      n ! * (n * ∑ k ∈ Finset.Icc 1 n, loopSecond ν Mu a k *
        part ν (fun w w' => ∑' u, Mu u w w') E (n - k)) := by
  obtain _ | m := n
  · simp
  have hM' : Measurable (Function.uncurry fun x y => ∑' v, Mu v x y) :=
    Measurable.tsum hM
  have hmeas : ∀ (i : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))),
      Measurable fun w : Fin (m + 1) → S =>
        LoopChain.windLinks Mu a i π w * LoopChain.boltz E w := fun i π =>
    (LoopChain.measurable_windLinks hM i π).mul (LoopChain.measurable_boltz hE)
  -- every permutation is bounded by the sum over the marked points
  have h1 : ∫⁻ w : Fin (m + 1) → S, (∑ π : Equiv.Perm (Fin (m + 1)), ∑' u : Fin (m + 1) → W,
        (∏ i, Mu (u i) (w i) (w (π i))) * ENNReal.ofReal ((∑ i, a (u i)) ^ 2)) *
        ENNReal.ofReal (Real.exp (-pairSum E w)) ∂(Measure.pi fun _ => ν) ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ∑ i : Fin (m + 1), ∑ π,
        LoopChain.windWeight ν Mu a E (Fin (m + 1)) i π := by
    have h : ((m + 1 : ℕ) : ℝ≥0∞) * ∑ i : Fin (m + 1), ∑ π,
        LoopChain.windWeight ν Mu a E (Fin (m + 1)) i π =
        ∫⁻ w : Fin (m + 1) → S, ((m + 1 : ℕ) : ℝ≥0∞) * ∑ i : Fin (m + 1), ∑ π,
          LoopChain.windLinks Mu a i π w * LoopChain.boltz E w ∂(Measure.pi fun _ => ν) := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun π _ => hmeas i π),
        lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun π _ => hmeas i π]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum _ fun π _ => hmeas i π]
      rfl
    rw [h]
    refine lintegral_mono fun w => ?_
    simp only [← Finset.sum_mul]
    rw [← mul_assoc, Finset.sum_comm, Finset.mul_sum]
    refine mul_le_mul_left (Finset.sum_le_sum fun π _ => ?_) _
    simpa using LoopChain.total_le_sum_windLinks (Mu := Mu) (b := a) π w
  have h2 := sum_perm_by_cycle
    (fun ι [Fintype ι] [DecidableEq ι] => LoopChain.windWeight ν Mu a E ι)
    (fun ι κ _ _ _ _ e x π => LoopChain.windWeight_relabel ι κ e x π) m
  -- the marked point `0`
  have h3 : ∑ π, LoopChain.windWeight ν Mu a E (Fin (m + 1)) 0 π ≤
      m ! * ∑ k ∈ Finset.range (m + 1), loopSecond ν Mu a (k + 1) *
        part ν (fun w w' => ∑' u, Mu u w w') E (m - k) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← descFactorial_nsmul_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
      ← LoopChain.sum_lintegral_links hM' hE, Finset.mul_sum]
    exact nsmul_le_nsmul_right
      (Finset.sum_le_sum fun σ _ => LoopChain.windWeight_le hM hE hE0 k (m - k) σ) _
  have h4 : ∑ k ∈ Finset.Icc 1 (m + 1), loopSecond ν Mu a k *
        part ν (fun w w' => ∑' u, Mu u w w') E (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1), loopSecond ν Mu a (k + 1) *
        part ν (fun w w' => ∑' u, Mu u w w') E (m - k) := by
    have hs : Finset.Icc 1 (m + 1) = Finset.Ico (0 + 1) (m + 1 + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hs, Finset.range_eq_Ico, ← Finset.sum_Ico_add']
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_add_right]
  refine h1.trans ?_
  simp only [LoopChain.sum_windWeight_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h4,
    Nat.factorial_succ, Nat.cast_mul]
  calc _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * (m ! *
        ∑ k ∈ Finset.range (m + 1), loopSecond ν Mu a (k + 1) *
          part ν (fun w w' => ∑' u, Mu u w w') E (m - k))) := by gcongr
    _ = _ := by ring

end BoseGas2D.Gas
