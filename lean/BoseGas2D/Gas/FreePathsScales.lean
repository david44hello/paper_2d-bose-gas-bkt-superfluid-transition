-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FreePathsRegular
public import BoseGas2D.Gas.FreePathsLong

/-!
# The tests of a regular path in terms of maximal displacements

A path that fails a forward test has, from one of the grid times nearest to the integer times on, a
large displacement during a short window, or large displacements on many dyadic scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas.FreePaths

open Sausage (walkPos shiftSteps)

/-! ### Exponentials -/

theorem two_pow_eq_exp (i : ℕ) : (2 : ℝ) ^ i = Real.exp (i * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem rpow_eq_exp {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : ρ ^ x = Real.exp (-x * Real.log (1 / ρ)) := by
  rw [Real.rpow_def_of_pos hρ, one_div, Real.log_inv]
  congr 1
  ring

theorem inv_eq_exp {ρ : ℝ} (hρ : 0 < ρ) : ρ⁻¹ = Real.exp (Real.log (1 / ρ)) := by
  rw [one_div, Real.exp_log (inv_pos.2 hρ)]

/-- The conditions on the parameters. -/
structure IsSetup (ρ ε h : ℝ) (r : ℕ) : Prop where
  pos : 0 < ρ
  step_pos : 0 < h
  step_le : h ≤ 1
  log_ge : 200 ≤ Real.log (1 / ρ)
  window_ge : 1 ≤ ρ ^ (-1 + ε)
  window_le : 8 * ρ ^ (-1 + ε) ≤ ρ⁻¹
  time_ge : ρ⁻¹ ≤ r * h
  time_le : r * h ≤ ρ⁻¹ ^ 2
  guard : 42 * Real.log (1 / ρ) ≤ (guardRadius ρ / 20) ^ 2 / (16 * ρ ^ (-1 + ε))

/-! ### The grid indices of the dyadic times -/

/-- The index `0`, and then the last grid index up to the time `2^i`. -/
def gridIdx (h : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ⌊2 ^ i / h⌋₊

variable {ρ ε h : ℝ} {r : ℕ}

theorem floor_div_mul_le (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) : (⌊x / h⌋₊ : ℝ) * h ≤ x := by
  have h1 := Nat.floor_le (div_nonneg hx hh.le)
  calc (⌊x / h⌋₊ : ℝ) * h ≤ x / h * h := by gcongr
    _ = x := by field_simp

theorem le_floor_div (hh : 0 < h) {x : ℝ} {n : ℕ} (hn : (n : ℝ) * h ≤ x) : n ≤ ⌊x / h⌋₊ :=
  Nat.le_floor ((le_div_iff₀ hh).2 hn)

theorem monotone_gridIdx (hh : 0 < h) : Monotone (gridIdx h) := by
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    refine Nat.floor_le_floor ?_
    gcongr
    · norm_num
    · omega

theorem gridIdx_succ_mul_le (hh : 0 < h) (i : ℕ) : (gridIdx h (i + 1) : ℝ) * h ≤ 2 ^ i :=
  floor_div_mul_le hh (by positivity)

theorem gridIdx_sub_mul_le (hh : 0 < h) (i : ℕ) :
    ((gridIdx h (i + 1) - gridIdx h i : ℕ) : ℝ) * h ≤ 2 ^ i := by
  refine le_trans ?_ (gridIdx_succ_mul_le hh i)
  gcongr
  exact Nat.sub_le _ _

theorem floor_le_quarter (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) (hxr : 4 * x ≤ r * h) :
    ⌊x / h⌋₊ ≤ r / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 := floor_div_mul_le hh hx
  have h2 : ((⌊x / h⌋₊ : ℝ) * 4) * h ≤ r * h := by linarith
  exact_mod_cast le_of_mul_le_mul_right h2 hh

/-- The number of the dyadic blocks that are looked at. -/
def scaleCount (ρ : ℝ) : ℕ := ⌊Real.log (1 / ρ)⌋₊ + 4

theorem log_two_le : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]

theorem gridIdx_scaleCount_le (H : IsSetup ρ ε h r) : gridIdx h (scaleCount ρ) ≤ r / 4 := by
  have hℓ := H.log_ge
  have hr := H.time_ge
  rw [inv_eq_exp H.pos] at hr
  change ⌊2 ^ (⌊Real.log (1 / ρ)⌋₊ + 3) / h⌋₊ ≤ r / 4
  refine floor_le_quarter H.step_pos (by positivity) (le_trans ?_ hr)
  set ℓ := Real.log (1 / ρ)
  have h1 : (⌊ℓ⌋₊ : ℝ) ≤ ℓ := Nat.floor_le (by linarith)
  have h2 : (2 : ℝ) ^ ⌊ℓ⌋₊ ≤ Real.exp (7 / 10 * ℓ) := by
    rw [two_pow_eq_exp]
    refine Real.exp_le_exp.2 ?_
    have h3 := log_two_le
    have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have h5 : (32 : ℝ) ≤ Real.exp (3 / 10 * ℓ) := by
    have := Real.add_one_le_exp (3 / 10 * ℓ)
    linarith
  calc 4 * (2 : ℝ) ^ (⌊ℓ⌋₊ + 3) = 32 * 2 ^ ⌊ℓ⌋₊ := by rw [pow_add]; ring
    _ ≤ Real.exp (3 / 10 * ℓ) * Real.exp (7 / 10 * ℓ) := by gcongr
    _ = Real.exp ℓ := by rw [← Real.exp_add]; congr 1; ring

/-! ### The scales -/

/-- All scales between `ρ^{-1/4}` and `ρ^{-1/2}`. -/
def scaleSet (ρ : ℝ) : Finset ℕ :=
  (Finset.range ⌈1 / ρ⌉₊).filter fun i => ρ ^ (-(1 / 4) : ℝ) ≤ 2 ^ i ∧
    (2 : ℝ) ^ i ≤ ρ ^ (-(1 / 2) : ℝ)

theorem le_floor_of_mem_scaleSet (hρ : 0 < ρ) (hℓ : 200 ≤ Real.log (1 / ρ)) {i : ℕ}
    (hi : i ∈ scaleSet ρ) : i ≤ ⌊Real.log (1 / ρ)⌋₊ := by
  have h1 := (Finset.mem_filter.1 hi).2.2
  rw [rpow_eq_exp hρ, two_pow_eq_exp, Real.exp_le_exp] at h1
  refine Nat.le_floor ?_
  have h2 := Real.log_two_gt_d9
  have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

theorem one_le_of_mem_scaleSet (hρ : 0 < ρ) (hℓ : 200 ≤ Real.log (1 / ρ)) {i : ℕ}
    (_ : i ∈ scaleSet ρ) : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)

theorem card_scaleSet_ge (hρ : 0 < ρ) (hℓ : 200 ≤ Real.log (1 / ρ)) :
    Real.log (1 / ρ) / 4 ≤ (scaleSet ρ).card := by
  have hinv : 1 / ρ = Real.exp (Real.log (1 / ρ)) := (Real.exp_log (by positivity)).symm
  set ℓ := Real.log (1 / ρ) with hℓd
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  set A := ℓ / (4 * Real.log 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAℓ : A * Real.log 2 = ℓ / 4 := by rw [hA]; field_simp
  have hsub : Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊ ⊆ scaleSet ρ := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h3 : A ≤ i := (Nat.le_ceil A).trans (by exact_mod_cast hi.1)
    have h4 : (i : ℝ) ≤ 2 * A := (Nat.cast_le.2 hi.2).trans (Nat.floor_le (by positivity))
    have h5 : (2 : ℝ) ^ i ≤ Real.exp (ℓ / 2) := by
      rw [two_pow_eq_exp]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 ?_), ?_, ?_⟩
    · have h6 : (i : ℝ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
      rw [hinv]
      exact h6.trans_le (h5.trans (Real.exp_le_exp.2 (by linarith)))
    · rw [rpow_eq_exp hρ, two_pow_eq_exp]
      refine Real.exp_le_exp.2 ?_
      rw [← hℓd]
      nlinarith
    · rw [rpow_eq_exp hρ, ← hℓd]
      refine h5.trans (Real.exp_le_exp.2 (by linarith))
  have h7 : ((Finset.Icc ⌈A⌉₊ ⌊2 * A⌋₊).card : ℝ) ≤ (scaleSet ρ).card := by
    exact_mod_cast Finset.card_le_card hsub
  refine le_trans ?_ h7
  rw [Nat.card_Icc]
  have h8 : ((⌊2 * A⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊2 * A⌋₊ + 1 - ⌈A⌉₊ : ℕ) + ⌈A⌉₊ := by
    exact_mod_cast le_tsub_add
  have h9 := Nat.lt_floor_add_one (2 * A)
  have h10 := Nat.ceil_lt_add_one hA0
  have h11 : ℓ / 4 + 1 ≤ A := by
    rw [hA, le_div_iff₀ (by linarith)]
    nlinarith
  push_cast at h8 ⊢
  linarith

theorem goodScales_subset (C₀ : ℝ) (l : Fin (r + 1) → Plane) (dir : Bool) (k : Fin (r + 1)) :
    goodScales ρ C₀ h l dir k ⊆ scaleSet ρ := by
  intro i hi
  unfold goodScales at hi
  have h1 := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨h1.1, h1.2.1, h1.2.2.1⟩

theorem exists_of_notMem_goodScales {C₀ : ℝ} {l : Fin (r + 1) → Plane} {k : Fin (r + 1)} {i : ℕ}
    (hi : i ∈ scaleSet ρ) (hi' : i ∉ goodScales ρ C₀ h l true k) :
    ∃ k' : Fin (r + 1), k ≤ k' ∧ ((k' : ℝ) - k) * h ≤ 4 * 2 ^ i ∧
      C₀ * √(2 ^ i) < ‖l k' - l k‖ := by
  by_contra hcon
  push Not at hcon
  refine hi' ?_
  unfold goodScales
  have h1 := Finset.mem_filter.1 hi
  refine Finset.mem_filter.2 ⟨h1.1, h1.2.1, h1.2.2, fun k' hk hw => ?_⟩
  have hk' : k ≤ k' := by simpa using hk
  have h2 : (k : ℝ) ≤ k' := by exact_mod_cast hk'
  rw [abs_of_nonneg (by linarith)] at hw
  exact hcon k' hk' hw

/-! ### The bad event for one start -/

/-- The walk has a large displacement during a short window, or large ones on many scales. -/
def badSet (ρ ε h : ℝ) : Set (ℕ → Plane) :=
  {ω | guardRadius ρ / 20 ≤ maxDisp ⌊2 * ρ ^ (-1 + ε) / h⌋₊ ω} ∪
    {ω | 768 * Real.log (1 / ρ) ≤ blockSum (gridIdx h) (scaleCount ρ) ω}

/-- The number of steps between two starts. -/
def startStep (h : ℝ) : ℕ := ⌊1 / h⌋₊

theorem startStep_pos (hh : 0 < h) (hh1 : h ≤ 1) : 0 < startStep h :=
  Nat.floor_pos.2 ((one_le_div hh).2 hh1)

/-- Two positions of the path after a start. -/
theorem norm_sub_le_maxDisp {j s n : ℕ} (a x : Plane) (ω : ℕ → Plane) {k k' : Fin (j + 1 + 1)}
    (hs : s ≤ k) (hk : k ≤ k') (hk' : (k' : ℕ) ≤ s + n) (hkj : (k' : ℕ) < j + 1) :
    ‖withEnd (fun k : Fin (j + 1) => a + walkPos ω k) x k' -
      withEnd (fun k : Fin (j + 1) => a + walkPos ω k) x k‖ ≤ 2 * maxDisp n (shiftSteps s ω) := by
  have hkk : (k : ℕ) ≤ k' := hk
  rw [withEnd_of_lt _ _ hkj, withEnd_of_lt _ _ (by omega)]
  obtain ⟨u, hu⟩ : ∃ u, (k : ℕ) = s + u := ⟨k - s, by omega⟩
  obtain ⟨u', hu'⟩ : ∃ u', (k' : ℕ) = s + u' := ⟨k' - s, by omega⟩
  simp only [hu, hu', Sausage.walkPos_add]
  have h1 : a + (walkPos ω s + walkPos (shiftSteps s ω) u') -
      (a + (walkPos ω s + walkPos (shiftSteps s ω) u)) =
        walkPos (shiftSteps s ω) u' - walkPos (shiftSteps s ω) u := by abel
  rw [h1]
  have h2 := norm_walkPos_le_maxDisp (k := u) (n := n) (by omega) (shiftSteps s ω)
  have h3 := norm_walkPos_le_maxDisp (k := u') (n := n) (by omega) (shiftSteps s ω)
  have h4 := norm_sub_le (walkPos (shiftSteps s ω) u') (walkPos (shiftSteps s ω) u)
  linarith

/-- Many bad scales give a large sum over the blocks. -/
theorem le_blockSum_of_scales (H : IsSetup ρ ε h r) (ω : ℕ → Plane) (I : Finset ℕ)
    (hI : I ⊆ scaleSet ρ) (hc : Real.log (1 / ρ) / 5 ≤ I.card)
    (hbad : ∀ i ∈ I, 1280 * √(2 ^ i) ≤ 2 * maxDisp (gridIdx h (i + 3 + 1)) ω) :
    768 * Real.log (1 / ρ) ≤ blockSum (gridIdx h) (scaleCount ρ) ω := by
  have hℓ := H.log_ge
  have h1 := sum_maxDisp_le_blockSum (monotone_gridIdx H.step_pos) rfl (scaleCount ρ) ω
  have h2 : ∑ i ∈ I, (51200 : ℝ) ≤
      ∑ i ∈ I, maxDisp (gridIdx h (i + 3 + 1)) ω ^ 2 / 2 ^ (i + 3) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h3 := hbad i hi
    have h4 : (640 * √(2 ^ i)) ^ 2 ≤ maxDisp (gridIdx h (i + 3 + 1)) ω ^ 2 := by
      gcongr
      linarith
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h4
    rw [le_div_iff₀ (by positivity), pow_add]
    linarith
  have h5 : ∑ i ∈ I, maxDisp (gridIdx h (i + 3 + 1)) ω ^ 2 / 2 ^ (i + 3) ≤
      ∑ i ∈ Finset.range (scaleCount ρ), maxDisp (gridIdx h (i + 1)) ω ^ 2 / 2 ^ i := by
    have h7 := Finset.sum_map I (addRightEmbedding 3)
      fun i => maxDisp (gridIdx h (i + 1)) ω ^ 2 / 2 ^ i
    simp only [addRightEmbedding_apply] at h7
    rw [← h7]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    have h6 := le_floor_of_mem_scaleSet H.pos hℓ (hI hi')
    rw [Finset.mem_range, scaleCount, addRightEmbedding_apply]
    omega
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

/-- **A path that fails a forward test** fails it from one of the starts. -/
theorem exists_start_of_isForwardBad {j : ℕ} (H : IsSetup ρ ε h (j + 1)) (a x : Plane)
    (ω : ℕ → Plane) (hbad : IsForwardBad ρ ε (1 / 20) 1280 h
      (withEnd (fun k : Fin (j + 1) => a + walkPos ω k) x)) :
    ∃ i ≤ (j + 1) / (2 * startStep h), shiftSteps (i * startStep h) ω ∈ badSet ρ ε h := by
  have hh := H.step_pos
  have hN := startStep_pos hh H.step_le
  have hNh : (startStep h : ℝ) * h ≤ 1 := floor_div_mul_le hh zero_le_one
  set N := startStep h
  -- the start for the index `k`
  have hstart : ∀ k : ℕ, 2 * k ≤ j + 1 → k / N ≤ (j + 1) / (2 * N) ∧ k / N * N ≤ k ∧
      ((k : ℝ) - (k / N * N : ℕ)) * h ≤ 1 := by
    intro k hk
    have h1 : k / N * N ≤ k := Nat.div_mul_le_self k N
    refine ⟨?_, h1, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega)]
      calc k / N * (2 * N) = 2 * (k / N * N) := by ring
        _ ≤ j + 1 := by omega
    · have h2 : k < k / N * N + N := by
        have := Nat.div_add_mod k N
        have := Nat.mod_lt k hN
        rw [mul_comm]; omega
      have h3 : (k : ℝ) - (k / N * N : ℕ) ≤ N := by
        have : (k : ℝ) ≤ (k / N * N : ℕ) + N := by exact_mod_cast h2.le
        linarith
      exact (mul_le_mul_of_nonneg_right h3 hh.le).trans hNh
  rcases hbad with ⟨k, k', hk, hkk, hw, hd⟩ | ⟨k, hk, hcard⟩
  · -- a short window
    obtain ⟨h1, h2, h3⟩ := hstart k hk
    refine ⟨k / N, h1, Or.inl ?_⟩
    have hwin := H.window_ge
    have h4 : (k' : ℕ) - k / N * N ≤ ⌊2 * ρ ^ (-1 + ε) / h⌋₊ := by
      refine le_floor_div hh ?_
      have hkk' : (k : ℕ) ≤ k' := hkk
      rw [Nat.cast_sub (h2.trans hkk')]
      have h5 : ((k' : ℝ) - (k / N * N : ℕ)) * h =
          ((k' : ℝ) - k) * h + ((k : ℝ) - (k / N * N : ℕ)) * h := by ring
      linarith
    have h6 : ⌊2 * ρ ^ (-1 + ε) / h⌋₊ ≤ (j + 1) / 4 := by
      refine floor_le_quarter hh (by linarith) ?_
      have := H.window_le
      have := H.time_ge
      linarith
    have h7 := norm_sub_le_maxDisp a x ω (n := ⌊2 * ρ ^ (-1 + ε) / h⌋₊) h2 hkk (by omega) (by omega)
    change guardRadius ρ / 20 ≤ _
    linarith
  · -- many bad scales
    obtain ⟨h1, h2, h3⟩ := hstart k hk
    refine ⟨k / N, h1, Or.inr ?_⟩
    set l := withEnd (fun k : Fin (j + 1) => a + walkPos ω k) x
    refine le_blockSum_of_scales H _ (scaleSet ρ \ goodScales ρ 1280 h l true k)
      Finset.sdiff_subset ?_ fun i hi => ?_
    · have h4 := card_scaleSet_ge H.pos H.log_ge
      have h5 := Finset.card_sdiff_add_card_eq_card
        (goodScales_subset (h := h) (ρ := ρ) 1280 l true k)
      have h6 : ((scaleSet ρ \ goodScales ρ 1280 h l true k).card : ℝ) +
          (goodScales ρ 1280 h l true k).card = (scaleSet ρ).card := by exact_mod_cast h5
      linarith
    · rw [Finset.mem_sdiff] at hi
      obtain ⟨k', hkk, hw, hd⟩ := exists_of_notMem_goodScales hi.1 hi.2
      have hkk' : (k : ℕ) ≤ k' := hkk
      have h4 := one_le_of_mem_scaleSet H.pos H.log_ge hi.1
      have h5 : (k' : ℕ) - k / N * N ≤ gridIdx h (i + 3 + 1) := by
        refine le_floor_div hh ?_
        rw [Nat.cast_sub (h2.trans hkk'), pow_add]
        have h6 : ((k' : ℝ) - (k / N * N : ℕ)) * h =
            ((k' : ℝ) - k) * h + ((k : ℝ) - (k / N * N : ℕ)) * h := by ring
        linarith
      have h7 : gridIdx h (i + 3 + 1) ≤ (j + 1) / 4 := by
        refine le_trans (monotone_gridIdx hh ?_) (gridIdx_scaleCount_le H)
        have := le_floor_of_mem_scaleSet H.pos H.log_ge hi.1
        unfold scaleCount
        omega
      have h8 := norm_sub_le_maxDisp a x ω (n := gridIdx h (i + 3 + 1)) h2 hkk (by omega) (by omega)
      linarith

end BoseGas2D.Gas.FreePaths
