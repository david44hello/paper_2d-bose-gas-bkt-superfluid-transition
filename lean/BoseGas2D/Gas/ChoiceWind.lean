-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoicePiece

/-!
# The variance of the transport when the positions are known without names
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

theorem sum_by_sector {A : Type*} [AddCommMonoid A] {N M : ℕ} [NeZero N] (m : Mask N)
    (F : Coins N M → A) :
    ∑ l, F l = ∑ d ∈ Finset.univ.image fun l : Coins N M => divergence (current m l),
      ∑ l : Coins N M with divergence (current m l) = d, F l :=
  (Finset.sum_fiberwise_of_maps_to (fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)) F).symm

namespace IsPiece

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N M : ℕ} {m₀ : Mask N} [NeZero N] {K : ℕ}
  {s r₀ τ η : ℝ} {P : Vertex N → Set Plane} {h f : ι → Plane → ℝ≥0∞}
  {a : ι → Fin 2 → ℤ} {κ : Kept m₀ M ↪ ι} (H : IsPiece K s r₀ τ η P h f a κ)

include H

/-- Choices with the same divergence differ by new names and lifts. -/
theorem exists_relabel_coins {c c' : Coins N M}
    (hc : divergence (current m₀ c') = divergence (current m₀ c)) :
    ∃ (σ : Equiv.Perm ι) (u : ι → Fin 2 → ℤ),
      (∀ y, coinDensity s r₀ P f a κ c' (fun i => y (σ i) + period (N * s) (u i)) =
        coinDensity s r₀ P f a κ c y) ∧
      ∀ y : ι → Plane, ∑ i, (y (σ i) + period (N * s) (u i)) 0 / (N * s) =
        ∑ i, y i 0 / (N * s) + (currentTransport (current m₀ c') - currentTransport (current m₀ c)) := by
  obtain ⟨π, hπ⟩ := exists_perm_of_divergence_eq hc
  obtain ⟨σ, u, h1, h2⟩ := exists_relabel (s := s) (P := P) (κ := κ) (f := f) (place κ a c)
    (place κ a c') π fun k => by rw [H.boxClass_place, H.boxClass_place, hπ]
  refine ⟨σ, u, fun y => h1 _ r₀ rfl y, fun y => ?_⟩
  have hs := H.side.ne'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← Finset.sum_div, h2 y, transport_eq, transport_eq, ← Finset.sum_sub_distrib, add_div,
    Finset.sum_div]
  congr 1
  rw [mul_comm (N : ℝ) s, mul_div_mul_left _ _ hs, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [place, Pi.add_apply, Int.cast_add]
  ring

theorem coinMass_congr {c c' : Coins N M}
    (hc : divergence (current m₀ c') = divergence (current m₀ c)) :
    coinMass s r₀ P f a κ c' = coinMass s r₀ P f a κ c := by
  obtain ⟨σ, u, h1, -⟩ := H.exists_relabel_coins hc
  unfold coinMass
  rw [← (measurePreserving_relabel σ fun i => period (N * s) (u i)).lintegral_comp
    (H.measurable_coinDensity c')]
  exact lintegral_congr h1

/-- The variance of the transport for one density with coins. -/
theorem sum_variance_le {g : (ι → Plane) → ℝ} (hg : Measurable g)
    (hgp : ∀ y (σ : Equiv.Perm ι) (u : ι → Fin 2 → ℤ),
      g (fun i => y (σ i) + period (N * s) (u i)) = g y) :
    ∃ q : (Vertex N → ℤ) → ℝ, ∑ c, coinMass s r₀ P f a κ c * ENNReal.ofReal
        ((currentTransport (current m₀ c) - q (divergence (current m₀ c))) ^ 2) ≤
      ∑ c, ∫⁻ y, coinDensity s r₀ P f a κ c y *
        ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2) := by
  classical
  refine ⟨fun d => (∑ l : Coins N M with divergence (current m₀ l) = d,
    currentTransport (current m₀ l)) /
      (Finset.univ.filter fun l : Coins N M => divergence (current m₀ l) = d).card, ?_⟩
  rw [sum_by_sector m₀, sum_by_sector m₀]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨c₀, -, hc₀⟩ := Finset.mem_image.1 hd
  set A := Finset.univ.filter fun l : Coins N M => divergence (current m₀ l) = d with hA
  set Hm := (∑ l ∈ A, currentTransport (current m₀ l)) / (A.card : ℝ) with hHm
  have hT : Measurable fun y : ι → Plane => ∑ i, y i 0 / (N * s) := by fun_prop
  have h1 : ∀ c ∈ A, ∫⁻ y, coinDensity s r₀ P f a κ c y *
      ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2) =
      ∫⁻ y, coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal ((currentTransport (current m₀ c) -
        (currentTransport (current m₀ c₀) - ∑ i, y i 0 / (N * s) + g y)) ^ 2) := fun c hc => by
    have hc' : divergence (current m₀ c) = divergence (current m₀ c₀) := by
      rw [hc₀]; exact (Finset.mem_filter.1 hc).2
    obtain ⟨σ, u, h1, h2⟩ := H.exists_relabel_coins hc'
    have hm : Measurable fun y => coinDensity s r₀ P f a κ c y *
        ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2) :=
      (H.measurable_coinDensity c).mul ((hT.sub hg).pow_const 2).ennreal_ofReal
    rw [← (measurePreserving_relabel σ fun i => period (N * s) (u i)).lintegral_comp hm]
    refine lintegral_congr fun y => ?_
    rw [h1, hgp, h2 y]
    congr 2
    ring
  have h2 : ∀ c ∈ A, coinMass s r₀ P f a κ c = coinMass s r₀ P f a κ c₀ := fun c hc =>
    H.coinMass_congr (by rw [hc₀]; exact (Finset.mem_filter.1 hc).2)
  have hD := H.measurable_coinDensity c₀
  calc ∑ c ∈ A, coinMass s r₀ P f a κ c * ENNReal.ofReal
        ((currentTransport (current m₀ c) - (fun d => (∑ l : Coins N M with
          divergence (current m₀ l) = d, currentTransport (current m₀ l)) /
          (Finset.univ.filter fun l : Coins N M => divergence (current m₀ l) = d).card)
            (divergence (current m₀ c))) ^ 2)
      = ∑ c ∈ A, coinMass s r₀ P f a κ c₀ * ENNReal.ofReal
          ((currentTransport (current m₀ c) - Hm) ^ 2) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [h2 c hc, (Finset.mem_filter.1 hc).2]
    _ = ∫⁻ y, coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal
          (∑ c ∈ A, (currentTransport (current m₀ c) - Hm) ^ 2) := by
        rw [lintegral_mul_const _ hD, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
          Finset.mul_sum]
        rfl
    _ ≤ ∫⁻ y, ∑ c ∈ A, coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal
          ((currentTransport (current m₀ c) - (currentTransport (current m₀ c₀) -
            ∑ i, y i 0 / (N * s) + g y)) ^ 2) := by
        refine lintegral_mono fun y => ?_
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sum_sq_sub_mean_le A _ _)) _
    _ = ∑ c ∈ A, ∫⁻ y, coinDensity s r₀ P f a κ c y *
          ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2) := by
        have hm : ∀ c ∈ A, Measurable fun y => coinDensity s r₀ P f a κ c₀ y * ENNReal.ofReal
            ((currentTransport (current m₀ c) - (currentTransport (current m₀ c₀) -
              ∑ i, y i 0 / (N * s) + g y)) ^ 2) := fun c _ =>
          hD.mul ((measurable_const.sub ((measurable_const.sub hT).add hg)).pow_const 2).ennreal_ofReal
        rw [lintegral_finsetSum _ hm]
        exact Finset.sum_congr rfl fun c hc => (h1 c hc).symm

/-- **The variance on a piece.** -/
theorem sum_condVariance_le {g : (ι → Plane) → ℝ} (hg : Measurable g)
    (hgp : ∀ y (σ : Equiv.Perm ι) (u : ι → Fin 2 → ℤ),
      g (fun i => y (σ i) + period (N * s) (u i)) = g y) :
    ∑ X, (∑ c, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X) *
        ENNReal.ofReal (condVariance M (maskOf m₀ X)) ≤
      ∫⁻ y, (∑ c, coinDensity s r₀ P f a κ c y) *
        ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2) := by
  obtain ⟨q, hq⟩ := H.sum_variance_le hg hgp
  have hT : Measurable fun y : ι → Plane => ∑ i, y i 0 / (N * s) := by fun_prop
  have h1 : ∀ e X, m₀ e = true → maskOf m₀ X e = true := fun e X he => maskOf_eq_true.2 (.inl he)
  calc _ ≤ ∑ X, ∑ c, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X *
          ENNReal.ofReal ((currentTransport (current m₀ c) - q (divergence (current m₀ c))) ^ 2) :=
        Finset.sum_le_sum fun X _ => (H.isLocal_exceptional X).condVariance_le (fun e => h1 e X) q
    _ = ∑ c, coinMass s r₀ P f a κ c * ENNReal.ofReal
          ((currentTransport (current m₀ c) - q (divergence (current m₀ c))) ^ 2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_mul, H.sum_exceptional]
    _ ≤ _ := hq
    _ = _ := by
        have hm : ∀ c ∈ (Finset.univ : Finset (Coins N M)), Measurable fun y =>
            coinDensity s r₀ P f a κ c y * ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2) :=
          fun c _ => (H.measurable_coinDensity c).mul ((hT.sub hg).pow_const 2).ennreal_ofReal
        rw [← lintegral_finsetSum _ hm]
        exact lintegral_congr fun y => (Finset.sum_mul _ _ _).symm

end IsPiece

end BoseGas2D.Gas.Choice
