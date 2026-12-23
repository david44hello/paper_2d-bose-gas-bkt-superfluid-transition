-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
import BoseGas2D.Gas.HighTemperature
import BoseGas2D.Gas.LowTemperature

/-!
# The two phases of the dilute two-dimensional Bose gas

Theorem 1.1 with both parts, and the endpoints `T_-(ρ)` and `T_+(ρ)`.
-/

@[expose] public section

open Filter Topology

namespace BoseGas2D.Gas

/-- The two sets of estimates exclude each other: along the samples with `n + 1 = ρ L²` the superfluid
fraction would stay above a positive number and tend to zero. -/
theorem Transition.not_both {v : ℝ → ENNReal} {ρ T : ℝ} (hρ : 0 < ρ) (hs : IsSuperfluidPhase v ρ T)
    (hn : IsNormalPhase v ρ T) : False := by
  obtain ⟨a, _, _, _, _, δ, L₀, ha, _, _, _, _, hδ, _, H⟩ := hs
  obtain ⟨C, c, δ', L₀', _, hc, hδ', _, H'⟩ := hn
  have hL : Tendsto (fun n : ℕ => √(((n + 1 : ℕ) : ℝ) / ρ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)).atTop_div_const hρ)
  have hdecay : Tendsto (fun L : ℝ => C * Real.exp (-c * L)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul C
    simpa using this
  obtain ⟨n, h1, h2, h3⟩ := ((hL.eventually_ge_atTop L₀).and ((hL.eventually_ge_atTop L₀').and
    ((hdecay.comp hL).eventually_lt_const ha))).exists
  have hsq : ((n + 1 : ℕ) : ℝ) / √(((n + 1 : ℕ) : ℝ) / ρ) ^ 2 = ρ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hzero : |((n + 1 : ℕ) : ℝ) / √(((n + 1 : ℕ) : ℝ) / ρ) ^ 2 - ρ| = 0 := by
    rw [hsq, sub_self, abs_zero]
  exact absurd ((H n _ h1 (hzero.trans_le hδ.le)).2.1.trans (H' n _ h2 (hzero.trans_le hδ'.le)).2.2.1)
    (not_le.2 h3)

/-- `T_- ≤ T_+` at every positive density. -/
theorem Transition.lowerEndpoint_le_upperEndpoint {v : ℝ → ENNReal} {ρ : ℝ} (hρ : 0 < ρ) :
    lowerEndpoint v ρ ≤ upperEndpoint v ρ := by
  refine sSup_le fun t ht => le_sInf fun t' ht' => ?_
  obtain ⟨s, rfl, hs, H⟩ := ht
  obtain ⟨s', rfl, hs', H'⟩ := ht'
  refine EReal.coe_le_coe_iff.2 (not_lt.1 fun hlt => ?_)
  exact Transition.not_both hρ (H ((s + s') / 2) (by linarith) (by linarith)) (H' ((s + s') / 2) (by linarith))

/-- `x / (x - log x - C) → 1`. -/
theorem Transition.tendsto_ratio (C : ℝ) :
    Tendsto (fun x : ℝ => x / (x - Real.log x - C)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun x : ℝ => (1 - Real.log x / x - C / x)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2).inv₀ (by simp)
  refine h3.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
  have : 1 - Real.log x / x - C / x = (x - Real.log x - C) / x := by field_simp
  rw [this, inv_div]

/-- `log log (1/ρ) → ∞` as `ρ ↓ 0`. -/
theorem Transition.tendsto_logLog : Tendsto (fun ρ : ℝ => Real.log (Real.log (1 / ρ))) (𝓝[>] 0) atTop := by
  simp_rw [one_div]
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

/-- **Theorem 1.1**, both parts with the same threshold `ρ₀`. Let `v` be measurable and radial, with values
in `[0, ∞]`, of finite range and nonzero on a set of positive area (`IsRepulsive`). There are `ρ₀`, `Cs` and
`c`, positive and depending on `v` only, such that for every density `0 < ρ < ρ₀`, with `ℓ = log (1/ρ)`:

* (a) at every temperature `0 < T ≤ ρ / (ℓ log ℓ)` the superfluid fraction is at least `c T / ρ`, and the
  one-particle density matrix between `x` and `x + z` lies between `c' (1 + |z|_L)^(-1/2)` and
  `C (1 + |z|_L)^(-ν)` with `ν > 0`,
* (b) at every temperature `T ≥ 4πρ / (log ℓ - log log ℓ - Cs)` the superfluid fraction lies between `0` and
  `C exp (-c L)`, and the density matrix between `0` and `C exp (-c |z|_L)`.

Both hold for all numbers of particles `N = n + 1` and sides `L ≥ L₀` with `|N / L² - ρ| ≤ δ`, and all `x`,
`z`. The partition function without twist is positive there. The constants `c'`, `C`, `ν`, `δ`, `L₀`, and `c` in (b), may
depend on `v`, `ρ` and `T`, not on `N`, `L`, `x`, `z`. -/
theorem two_phases {v : ℝ → ENNReal} (hv : IsRepulsive v) :
    ∃ ρ₀ Cs c : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧ 0 < c ∧
      ∀ ρ, 0 < ρ → ρ < ρ₀ → 1 < diluteLog Cs ρ ∧
        (∀ T, 0 < T → T ≤ ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) →
          ∃ c' C ν δ L₀ : ℝ, 0 < c' ∧ 0 < C ∧ 0 < ν ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
              0 < (partitionFunction v L T (n + 1) 0).re ∧
              c * T / ρ ≤ superfluidFraction v L T (n + 1) ∧
              ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
                c' * (1 + torusNorm L z) ^ (-(1 / 2) : ℝ) ≤ (densityMatrix v L T n x (x + z)).re ∧
                (densityMatrix v L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν)) ∧
        ∀ T, 4 * Real.pi * ρ / diluteLog Cs ρ ≤ T →
          ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
              0 < (partitionFunction v L T (n + 1) 0).re ∧
              0 ≤ superfluidFraction v L T (n + 1) ∧
              superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
              ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
                0 ≤ (densityMatrix v L T n x (x + z)).re ∧
                (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by
  obtain ⟨ρa, c, hρa, hρae, hc, HL⟩ := low_temperature hv
  obtain ⟨ρb, Cs, hρb, -, hCs, HH⟩ := high_temperature hv
  exact ⟨min ρa ρb, Cs, c, lt_min hρa hρb, (min_le_left _ _).trans_lt hρae, hCs, hc,
    fun ρ hρ hρ0 => ⟨(HH ρ hρ (lt_min_iff.1 hρ0).2).1, HL ρ hρ (lt_min_iff.1 hρ0).1,
      (HH ρ hρ (lt_min_iff.1 hρ0).2).2⟩⟩

/-- **The endpoints.** Let `v` be as in Theorem 1.1. There are `ρ₀` and `Cs`, positive and depending on `v`
only, such that for every density `0 < ρ < ρ₀`, with `ℓ = log (1/ρ)`,
`0 < ρ / (ℓ log ℓ) ≤ T_-(ρ) ≤ T_+(ρ) ≤ 4πρ / (log ℓ - log log ℓ - Cs)`, and the last denominator is larger than
one. Also `limsup T_+(ρ) log ℓ / (4πρ) ≤ 1` as `ρ ↓ 0`. -/
theorem endpoint_bounds {v : ℝ → ENNReal} (hv : IsRepulsive v) :
    (∃ ρ₀ Cs : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ →
      0 < ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) ∧ 1 < diluteLog Cs ρ ∧
      ((ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) : ℝ) : EReal) ≤ lowerEndpoint v ρ ∧
      lowerEndpoint v ρ ≤ upperEndpoint v ρ ∧
      upperEndpoint v ρ ≤ ((4 * Real.pi * ρ / diluteLog Cs ρ : ℝ) : EReal)) ∧
    limsup (fun ρ : ℝ => upperEndpoint v ρ *
      ((Real.log (Real.log (1 / ρ)) / (4 * Real.pi * ρ) : ℝ) : EReal)) (𝓝[>] 0) ≤ 1 := by
  obtain ⟨ρ₀, Cs, c, hρ₀, hρ₀e, hCs, hc, H⟩ := two_phases hv
  have hlog : ∀ ρ, 0 < ρ → ρ < ρ₀ → 1 < Real.log (Real.log (1 / ρ)) := by
    intro ρ hρ hρ0
    have h1 : Real.exp 1 < Real.log (1 / ρ) := by
      rw [Real.lt_log_iff_exp_lt (by positivity), one_div, ← inv_inv (Real.exp (Real.exp 1)),
        ← Real.exp_neg]
      exact inv_strictAnti₀ hρ (hρ0.trans hρ₀e)
    exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans h1)).2 h1
  have hup : ∀ ρ, 0 < ρ → ρ < ρ₀ →
      upperEndpoint v ρ ≤ ((4 * Real.pi * ρ / diluteLog Cs ρ : ℝ) : EReal) := by
    intro ρ hρ hρ0
    have hD := (H ρ hρ hρ0).1
    exact sInf_le ⟨_, rfl, div_pos (by positivity) (one_pos.trans hD),
      fun T hT => (H ρ hρ hρ0).2.2 T hT.le⟩
  refine ⟨⟨ρ₀, Cs, hρ₀, hρ₀e, hCs, fun ρ hρ hρ0 => ?_⟩, ?_⟩
  · have hll := hlog ρ hρ hρ0
    have hl : 0 < Real.log (1 / ρ) := by
      refine Real.log_pos ((one_lt_div hρ).2 (hρ0.trans (hρ₀e.trans ?_)))
      rw [Real.exp_lt_one_iff, neg_lt_zero]
      exact Real.exp_pos 1
    have hs : 0 < ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) :=
      div_pos hρ (mul_pos hl (one_pos.trans hll))
    refine ⟨hs, (H ρ hρ hρ0).1, le_sSup ⟨_, rfl, hs, fun T hT hTs => ?_⟩,
      Transition.lowerEndpoint_le_upperEndpoint hρ, hup ρ hρ hρ0⟩
    obtain ⟨c', C, ν, δ, L₀, hc', hC, hν, hδ, hL₀, h⟩ := (H ρ hρ hρ0).2.1 T hT hTs.le
    exact ⟨c * T / ρ, c', C, 1 / 2, ν, δ, L₀, by positivity, hc', hC, by norm_num, hν, hδ, hL₀, h⟩
  · have hlim : Tendsto (fun ρ : ℝ =>
        ((Real.log (Real.log (1 / ρ)) / diluteLog Cs ρ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 1) :=
      (continuous_coe_real_ereal.tendsto 1).comp ((Transition.tendsto_ratio Cs).comp
        Transition.tendsto_logLog)
    refine (limsup_le_limsup ?_).trans hlim.limsup_eq.le
    filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
    have hll := one_pos.trans (hlog ρ hρ.1 hρ.2)
    have hD := one_pos.trans (H ρ hρ.1 hρ.2).1
    have hρ' := hρ.1
    refine (mul_le_mul_of_nonneg_right (hup ρ hρ.1 hρ.2)
      (EReal.coe_nonneg.2 (by positivity))).trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp

end BoseGas2D.Gas
