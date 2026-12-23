-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.WaitLower
import BoseGas2D.Gas.WaitUpper
import BoseGas2D.Gas.TiltPrice
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.FieldBoundStep
import BoseGas2D.Gas.GridUpperPair
import BoseGas2D.Gas.UnfoldLegs

/-!
# The upper power bound on the time grid
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Upper bound on the grid.** At fixed density and temperature the one-particle density matrix decays at
least like a power. -/
theorem exists_grid_upper {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ C ν L₁ : ℝ, 0 < C ∧ 0 < ν ∧ 0 < L₁ ∧
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 → ∃ p₀ : ℕ, ∀ p ≥ p₀,
        ∀ x z : Plane, gridOpen v L T m (2 ^ p - 1) n x (x + z) ≤
          ENNReal.ofReal (C * (1 + torusNorm L z) ^ (-ν)) * gridPart v L T m (2 ^ p - 1) (n + 1) := by
  obtain ⟨C₀, hC₀, hlower⟩ := exists_gridOpen_le_waitTrace
  obtain ⟨Cw, hCw, hupper⟩ := exists_waitTrace_le
  obtain ⟨A, Ct, K, ρa, hA, hCt, hK1, hρa, hprice⟩ := exists_tilt_price hv
  obtain ⟨Ci, ρb, hCi, hρb, hins⟩ := exists_insertion_bound hv
  refine ⟨min (Real.exp (-3)) (min ρa ρb), by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, -, -⟩ := FieldBound.low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  obtain ⟨La, hLa, hprice⟩ :=
    hprice ρ T hρ (hρ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  obtain ⟨Lb, hLb, hins⟩ :=
    hins ρ T hρ (hρ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  have hT0 : 0 < T := hT.1
  have hK : 0 < K := by linarith
  -- the constants, which depend on `ρ` and `T` only
  set u := energyScale ρ with hudef
  set t₀ : ℝ := 1 / T / 2 ^ 3 with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  set κ : ℝ := u / Cw with hκ
  have hκ0 : 0 < κ := by positivity
  have hCκ : Cw * κ = u := by rw [hκ]; field_simp
  set E : ℝ := u + 4 * K + Ci * u + T with hE
  have hE0 : 0 ≤ E := by positivity
  set C₂ : ℝ := Ct * (ρ / T) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set lam : ℝ := min (1 / A) (min 1 (1 / (2 * C₂))) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamA : lam ≤ 1 / A := min_le_left _ _
  have hlam1 : lam ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hlam2 : C₂ * lam ≤ 1 / 2 := by
    have h1 : lam ≤ 1 / (2 * C₂) := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ C₂ * (1 / (2 * C₂)) := by gcongr
      _ = _ := by field_simp
  set γ₀ : ℝ := K / u / (C₀ * t₀) with hγ₀
  have hγ₀0 : 0 < γ₀ := by positivity
  obtain ⟨S, hS, hsum⟩ := GridUpper.exists_sum_pair_le hγ₀0
  set P : ℝ := C₀ * Real.exp (4 * t₀ * E) / (t₀ ^ 3 * (1 / T) * κ * κ) with hP
  have hP0 : 0 < P := by positivity
  set b₁ : ℝ := C₀ * (4 * K / u) / t₀ with hb₁
  set M : ℝ := 3 * P * Real.exp b₁ * Real.exp C₂ * Real.exp (A * lam) with hM
  have hM0 : 0 < M := by positivity
  set s₁ : ℝ := √(4 * K / u) with hs₁
  have hs₁0 : 0 < s₁ := Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * (M * (S * (1 + 2 * s₁))), lam / 2, max (max La Lb) (max (2 / √(u / K)) (√t₀)),
    by positivity, by positivity, by positivity, fun L m n hL hm hn => ?_⟩
  have hLLa : La ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLLb : Lb ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hLu : 2 / √(u / K) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLt : √t₀ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := hLa.trans_le hLLa
  have ht₀L : t₀ ≤ L ^ 2 := (Real.sqrt_le_left hL0.le).1 hLt
  obtain ⟨k, hk, hkK, hkK4⟩ := GridUpper.exists_boxes hK hu hLu
  have : NeZero k := ⟨hk.ne'⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsu : (L / k) ^ 2 ≤ 4 * K / u := (le_div_iff₀ hu).2 hkK4
  have hsl : K / u ≤ (L / k) ^ 2 := (div_le_iff₀ hu).2 hkK
  have hs1 : L / k ≤ s₁ := Real.le_sqrt_of_sq_le hsu
  -- the partition functions
  have hN4 : ((n + 1 : ℕ) : ℝ) ≤ 4 * ρ * L ^ 2 := by
    push_cast
    have : 0 ≤ ρ * L ^ 2 := by positivity
    linarith
  have hN8 : ((n + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2 := by
    have : 0 ≤ ρ * L ^ 2 := by positivity
    linarith
  obtain ⟨hZ0, p₁, hp₁⟩ := GridUpper.exists_fieldTrace_le_gridPart hv hL0 hT0 m (n + 1)
  set Z := fieldTrace v L T m (n + 1) 0 with hZ
  have hinsert : ∀ i ≤ n + 1, fieldTrace v L T m (n + 1 - i) 0 ≤
      Real.exp (Ci * u / T * i) * fieldTrace v L T m (n + 1 - 0) 0 := fun i hi =>
    FieldBound.fieldTrace_sub_le (fun j hj => hins L m j hLLb hj) hN8 hi
  -- the tilts
  choose f F hf hfp hF hF0 hfc hfc' hfield using fun c c' : Fin 2 → ZMod k =>
    hprice L k c c' lam hLLa hk hkK hkK4 hlam0 hlamA
  have hwait : ∀ᶠ p : ℕ in Filter.atTop, ∀ c c' : Fin 2 → ZMod k, waitTrace v L (1 / T / 2 ^ p)
      (Real.exp (-(1 / T / 2 ^ p) * E)) (boxAmplitude L k c' (1 / T / 2 ^ p * κ))
      (boxAmplitude L k c (1 / T / 2 ^ p * (κ * Real.exp (F c c')))) m (n + 1) (2 ^ p - 1) ≤
        ENNReal.ofReal (2 * Real.exp (C₂ * (1 + lam ^ 2 * Real.log (1 + boxDist c c'))) * Z + Z) := by
    refine Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun c' => ?_
    obtain ⟨p₀, hp₀⟩ := hupper v L T m (n + 1) k κ E (F c c') c c' (f c c') hv hL0 hT0 hκ0 hE0
      (hf c c') (hfp c c') (hfc c c') (hfc' c c') Z hZ0
    refine Filter.eventually_atTop.2 ⟨p₀, fun p hp => (hp₀ p hp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine add_le_add ?_ le_rfl
    rw [hCκ, neg_mul (1 / T) (E - u * (1 + (L / k) ^ 2))]
    refine GridUpper.sum_wait_le (A := Ci * u / T)
      (Z := fun i => fieldTrace v L T m (n + 1 - i) 0) ?_ (fun i hi => ?_) hinsert hZ0.le
    · have h1 : u * (1 + (L / k) ^ 2) ≤ u + 4 * K := by linarith
      calc Ci * u / T + 1 = 1 / T * (Ci * u + T) := by field_simp
        _ ≤ _ := by gcongr; linarith
    · refine hfield c c' m (n + 1 - i) hm (le_trans ?_ hN4)
      exact_mod_cast Nat.sub_le _ _
  obtain ⟨p₂, hp₂⟩ := Filter.eventually_atTop.1 hwait
  refine ⟨max 5 (max p₁ p₂), fun p hp x z => ?_⟩
  have hp5 : 3 + 2 ≤ p := (le_max_left _ _).trans hp
  have hpp₁ : p₁ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hpp₂ : p₂ ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  -- the sum over the pairs of boxes
  have hterm : ∀ c c' : Fin 2 → ZMod k,
      ENNReal.ofReal (C₀ * Real.exp (4 * t₀ * E) / (t₀ ^ 3 * (1 / T) * κ * (κ * Real.exp (F c c'))) *
        Real.exp (C₀ * (L / k) ^ 2 / t₀) *
        Real.exp (-((boxDist (boxOf L k x) c : ℝ) ^ 2 + (boxDist (boxOf L k (x + z)) c' : ℝ) ^ 2) *
          (L / k) ^ 2 / (C₀ * t₀))) *
      waitTrace v L (1 / T / 2 ^ p) (Real.exp (-(1 / T / 2 ^ p) * E))
        (boxAmplitude L k c' (1 / T / 2 ^ p * κ))
        (boxAmplitude L k c (1 / T / 2 ^ p * (κ * Real.exp (F c c')))) m (n + 1) (2 ^ p - 1) ≤
      ENNReal.ofReal (M * Z * (Real.exp (-γ₀ * ((boxDist (boxOf L k x) c : ℝ) ^ 2 +
        (boxDist (boxOf L k (x + z)) c' : ℝ) ^ 2)) * (1 + boxDist c c' : ℝ) ^ (-(lam / 2)))) :=
    fun c c' => by
    refine (mul_le_mul' le_rfl (hp₂ p hpp₂ c c')).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hD0 : (0 : ℝ) ≤ boxDist c c' := Nat.cast_nonneg _
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + boxDist c c')]
    have e1 : C₀ * Real.exp (4 * t₀ * E) / (t₀ ^ 3 * (1 / T) * κ * (κ * Real.exp (F c c'))) =
        P / Real.exp (F c c') := by
      rw [hP, div_div]
      ring_nf
    rw [e1]
    refine GridUpper.pair_le hP0.le hZ0.le ?_ ?_ (hF c c') (Real.log_nonneg (by linarith)) hC₂0 hlam0
      hlam2 (by positivity) le_rfl
    · rw [hb₁]
      gcongr
    · have h1 : γ₀ ≤ (L / k) ^ 2 / (C₀ * t₀) := by
        rw [hγ₀]
        gcongr
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
        (0 : ℝ) ≤ (boxDist (boxOf L k x) c : ℝ) ^ 2 + (boxDist (boxOf L k (x + z)) c' : ℝ) ^ 2)
      rw [mul_div_assoc]
      linarith
  have hmain := hlower v L T m n k 3 p κ (fun c c' => κ * Real.exp (F c c')) E hv hL0 hT0 le_rfl hp5
    ht₀L hκ0 (fun c c' => by positivity) hE0 x (x + z)
  refine (hmain.trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => hterm c c')).trans ?_
  have hr0 : 0 ≤ (1 + torusNorm L z) ^ (-(lam / 2)) :=
    Real.rpow_nonneg (by linarith [Unfold.torusNorm_nonneg L z]) _
  have hreal : ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k, M * Z *
      (Real.exp (-γ₀ * ((boxDist (boxOf L k x) c : ℝ) ^ 2 +
        (boxDist (boxOf L k (x + z)) c' : ℝ) ^ 2)) * (1 + boxDist c c' : ℝ) ^ (-(lam / 2))) ≤
      M * (S * (1 + 2 * s₁)) * (1 + torusNorm L z) ^ (-(lam / 2)) * Z := by
    simp_rw [← Finset.mul_sum]
    have h1 := hsum (lam / 2) (by positivity) (by linarith) k (boxOf L k x) (boxOf L k (x + z))
    have h2 := GridUpper.rpow_boxDist_le_torusNorm (ν := lam / 2) (by positivity) (by linarith) hL0
      hs1 x z
    calc _ ≤ M * Z * (S * ((1 + 2 * s₁) * (1 + torusNorm L z) ^ (-(lam / 2)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hS.le)) (by positivity)
      _ = _ := by ring
  rw [GridUpper.sum_sum_ofReal fun c c' => by positivity]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl (hp₁ p hpp₁)).trans (le_of_eq ?_)
  rw [mul_assoc 2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  ring

end BoseGas2D.Gas
