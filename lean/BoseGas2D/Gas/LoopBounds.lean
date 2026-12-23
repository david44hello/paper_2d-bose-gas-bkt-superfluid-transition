-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs
import BoseGas2D.Gas.LoopBoundsContact

/-!
# Free loops on the torus

Weights of loops, and the probability that a free loop meets a given path or itself. A period `b` is
divided into `2 r` steps, and each half of it is treated separately.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace BoseGas2D.Gas

open LoopBounds

/-- The weight of the free loops of `k` legs. -/
theorem loopTrace_cellLegs {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (j k : ℕ) (hk : 1 ≤ k) :
    loopTrace (cellLegs L j) (legKernel (periodicHeat L (b / (j + 1)))) (fun _ => 1) k =
      ENNReal.ofReal (L ^ 2 * periodicHeat L (k * b) 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj : ((j + 1 : ℕ) : ℝ) * (b / (j + 1)) = b := by push_cast; field_simp
  rw [loopTrace_eq hL (by positivity) j k hk, hj, ENNReal.ofReal_mul (by positivity),
    ofReal_periodicHeat hL (by positivity)]

/-- Bounds for the periodic heat kernel at the origin. -/
theorem periodicHeat_zero_bounds {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (4 * Real.pi * t)⁻¹ ≤ periodicHeat L t 0 ∧
      periodicHeat L t 0 ≤ 100 * (t⁻¹ + (L ^ 2)⁻¹) ∧
      ∀ t', t ≤ t' → periodicHeat L t' 0 ≤ periodicHeat L t 0 :=
  periodicHeat_zero_bounds_aux hL ht

/-- The first moment of the contact area, from its exponential moment. -/
private theorem lintegral_area_le {L h ρ c : ℝ} (hL : 0 < L) (hc : 0 < c) {n : ℕ}
    (hs : ∀ x, ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      ENNReal.ofReal (Real.exp (c * (area L h ρ (Fin.cons x w : Fin (n + 1) → Plane)).toReal))
        ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤ 2)
    (htop : ∀ y : Fin (n + 1) → Plane, area L h ρ y ≠ ∞) :
    ∫⁻ y : Fin (n + 1) → Plane, inner L h y * area L h ρ y ∂(cellLegs L n) ≤
      ENNReal.ofReal (2 * L ^ 2 / c) := by
  have hma := measurable_area L h ρ (n := n)
  have hm : Measurable fun y : Fin (n + 1) → Plane => inner L h y * area L h ρ y := by fun_prop
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (by simp [hc]) (by simp), mul_comm,
    ← lintegral_const_mul _ hm]
  have h1 := lintegral_inner_mul_le hL (G := fun y : Fin (n + 1) → Plane =>
    ENNReal.ofReal (Real.exp (c * (area L h ρ y).toReal))) (by fun_prop) hs
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine le_trans (lintegral_mono fun y => ?_) h1
  rw [mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_toReal (htop y), ← ENNReal.ofReal_mul hc.le,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [Real.add_one_le_exp (c * (area L h ρ y).toReal)]

/-- **Contacts of free loops.** There are a function `A` of a leg and a contact function `d` such that
a free loop meets the leg `w'` with probability at most `A(w')`, a free loop of `k` legs meets itself
with probability at most `C k log k / log(1+b)`, and `A` has exponential moments on the scale
`b / (L² log(1+b))` in every free loop. The constants depend on the range `R` only. -/
theorem exists_contact_bounds (R : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (L b : ℝ) (r j : ℕ), 1 ≤ L → 0 < b → 1 ≤ r → j + 1 = 2 * r →
      ∃ (A : (Fin (j + 1) → Plane) → ℝ)
        (d : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞),
        Measurable A ∧ (∀ w, 0 ≤ A w) ∧ Measurable (Function.uncurry d) ∧
        (∀ w w', (∃ k, torusNorm L (w k - w' k) ≤ R) → 1 ≤ d w w') ∧
        (∀ k, 1 ≤ k → ∀ (a : Fin k) (w' : Fin (j + 1) → Plane),
          ∫⁻ w : Fin k → Fin (j + 1) → Plane,
              links (legKernel (periodicHeat L (b / (j + 1)))) (finRotate k) w * d (w a) w'
                ∂(Measure.pi fun _ => cellLegs L j) ≤
            loopTrace (cellLegs L j) (legKernel (periodicHeat L (b / (j + 1)))) (fun _ => 1) k *
              ENNReal.ofReal (A w')) ∧
        (∀ k : ℕ, 1 ≤ k → k * b ≤ L ^ 2 →
          ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
            ∫⁻ w : Fin k → Fin (j + 1) → Plane,
              links (legKernel (periodicHeat L (b / (j + 1)))) (finRotate k) w * d (w a) (w a')
                ∂(Measure.pi fun _ => cellLegs L j) ≤
            loopTrace (cellLegs L j) (legKernel (periodicHeat L (b / (j + 1)))) (fun _ => 1) k *
              ENNReal.ofReal (C * k * Real.log k / Real.log (1 + b))) ∧
        ∀ k, 1 ≤ k →
          loopTrace (cellLegs L j) (legKernel (periodicHeat L (b / (j + 1))))
              (fun w => ENNReal.ofReal (Real.exp (c * L ^ 2 * Real.log (1 + b) / b * A w))) k ≤
            ENNReal.ofReal C ^ k *
              loopTrace (cellLegs L j) (legKernel (periodicHeat L (b / (j + 1)))) (fun _ => 1) k := by
  have hpi := Real.pi_pos
  set ρ : ℝ := max R 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  obtain ⟨cs, hcs, hS⟩ := exists_sweptArea_exp_moment (R := ρ + 1) (by positivity)
  refine ⟨cs / 4, 4 + 6144 * Real.pi / cs, by positivity, by positivity, ?_⟩
  intro L b r j hL1 hb hr hjr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hj : j + 1 = 2 * (n + 1) := hjr
  have hL : 0 < L := by linarith
  set h : ℝ := b / (j + 1) with hh'
  have hh : 0 < h := by positivity
  have hbh : ((j + 1 : ℕ) : ℝ) * h = b := by rw [hh']; push_cast; field_simp
  have hjr' : ((j + 1 : ℕ) : ℝ) = 2 * (n + 1 : ℕ) := by exact_mod_cast hj
  have hbn : ((n + 1 : ℕ) : ℝ) * (h + h) = b := by rw [← hbh, hjr']; ring
  have hlog : 0 < Real.log (1 + b) := Real.log_pos (by linarith)
  set lam : ℝ := cs * (Real.log (1 + b) / b) with hlam
  have hlam0 : 0 < lam := by positivity
  have hsm : ∫⁻ ζ, ENNReal.ofReal (Real.exp (lam * (sweptArea (ρ + 1) ζ).toReal))
      ∂(stepLaw (h + h) (n + 1)) ≤ 2 := by
    have := hS (h + h) (n + 1) (by positivity) (by omega)
    rwa [hbn] at this
  have hexp := fun x => lintegral_exp_area_le (ρ := ρ) hL hh hlam0.le hsm x
  have htop : ∀ y : Fin (n + 1) → Plane, area L h ρ y ≠ ∞ := area_ne_top hL hh ρ
  have hma := measurable_area L h ρ (n := n)
  have hker : legKernel (periodicHeat L h) (j := j) = blockKernel (hop L h) :=
    legKernel_eq_blockKernel hL hh j
  have htr : ∀ k, 1 ≤ k → loopTrace (cellLegs L j) (blockKernel (hop L h)) (fun _ => 1) k =
      ENNReal.ofReal (L ^ 2) * pheat L (k * b) 0 := by
    intro k hk
    rw [← hker, loopTrace_eq hL hh j k hk, hbh]
  rw [hker]
  refine ⟨fun w => 2 / L ^ 2 * ∑ s, (area L h ρ (half hj s w)).toReal, contact hj L ρ, ?_, ?_,
    measurable_contact hj L ρ, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      (hma.comp (measurable_half hj s)).ennreal_toReal)
  · intro w
    positivity
  · rintro w w' ⟨l, hl⟩
    exact one_le_contact hj ⟨l, hl.trans (le_max_left _ _)⟩
  · intro k hk a w'
    refine (lintegral_contact_le hL hh ρ hj hk a w').trans (le_of_eq ?_)
    rw [htr k hk, hbh, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    simp_rw [ENNReal.ofReal_toReal (htop _)]
    have h1 : ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (2 / L ^ 2) = 2 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
      simp
    calc 2 * pheat L (k * b) 0 * ∑ s, area L h ρ (half hj s w')
        = (ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (2 / L ^ 2)) * pheat L (k * b) 0 *
            ∑ s, area L h ρ (half hj s w') := by rw [h1]
      _ = _ := by ring
  · intro k hk hkb
    have hJ := lintegral_area_le hL hlam0 hexp htop
    set J : ℝ := 2 * L ^ 2 / lam with hJdef
    have hJ0 : 0 ≤ J := by positivity
    set K₀ : ℝ := 512 * Real.pi * J / (L ^ 2 * b) with hK₀
    have hK₀0 : 0 ≤ K₀ := by positivity
    have he : ∀ a : Fin k, ∀ a' ∈ Finset.univ.filter (fun a' => a < a'),
        0 ≤ 1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a)) := by
      intro a a' ha'
      have h1 : (a : ℝ) < a' := by exact_mod_cast Fin.lt_def.1 (Finset.mem_filter.1 ha').2
      have h2 : (a' : ℝ) < k := by exact_mod_cast a'.isLt
      have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have h4 : 0 < (a' : ℝ) - a := by linarith
      have h5 : 0 < k - ((a' : ℝ) - a) := by linarith
      positivity
    rw [htr k hk]
    calc ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
          ∫⁻ w : Fin k → Fin (j + 1) → Plane, links (blockKernel (hop L h)) (finRotate k) w *
            contact hj L ρ (w a) (w a') ∂(Measure.pi fun _ => cellLegs L j)
        ≤ ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
            ENNReal.ofReal (L ^ 2) * pheat L (k * b) 0 *
              ENNReal.ofReal (K₀ * (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a)))) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' ha' => ?_
          have := lintegral_contact_pair_le hL hh ρ hj (by rwa [hbh]) hJ0 hJ a a'
            (Finset.mem_filter.1 ha').2
          rwa [hbh] at this
      _ = ENNReal.ofReal (L ^ 2) * pheat L (k * b) 0 * ENNReal.ofReal (K₀ *
            ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
              (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a)))) := by
          simp_rw [Finset.mul_sum]
          rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun a' ha' =>
            mul_nonneg hK₀0 (he a a' ha'), Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun a' ha' => mul_nonneg hK₀0 (he a a' ha'),
            Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          have hk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
          have h1 : K₀ = 1024 * Real.pi / (cs * Real.log (1 + b)) := by
            rw [hK₀, hJdef, hlam]
            field_simp
            norm_num
          calc K₀ * ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
                (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a)))
              ≤ K₀ * (6 * k * Real.log k) :=
                mul_le_mul_of_nonneg_left (sum_pairs_le k hk) hK₀0
            _ = (6144 * Real.pi / cs) * k * Real.log k / Real.log (1 + b) := by
                rw [h1]; field_simp; ring
            _ ≤ (4 + 6144 * Real.pi / cs) * k * Real.log k / Real.log (1 + b) := by
                gcongr
                linarith
  · intro k hk
    set g : (Fin (n + 1) → Plane) → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (Real.exp (lam / 2 * (area L h ρ y).toReal)) with hg
    have hgm : Measurable g := by fun_prop
    have hgg : ∀ y, g y * g y = ENNReal.ofReal (Real.exp (lam * (area L h ρ y).toReal)) := by
      intro y
      simp only [hg]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    have hf : ∀ w : Fin (j + 1) → Plane, ENNReal.ofReal (Real.exp (cs / 4 * L ^ 2 *
        Real.log (1 + b) / b * (2 / L ^ 2 * ∑ s, (area L h ρ (half hj s w)).toReal))) =
        ∏ s, g (half hj s w) := by
      intro w
      simp only [hg]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
        ← Finset.mul_sum]
      congr 2
      rw [hlam]
      field_simp
      ring
    rw [htr k hk]
    unfold loopTrace
    simp_rw [hf]
    have h1 := lintegral_links_half hj L (hop L h) k fun y => ∏ a, ∏ s, g (y a s)
    refine (le_of_eq h1).trans ?_
    have h2 : ∀ y : Fin (k * 2) → Fin (n + 1) → Plane,
        ∏ a, ∏ s, g (y (finProdFinEquiv (a, s))) = ∏ i, g (y i) := by
      intro y
      rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp_rw [h2]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine (links_all_le hL hh hgm (by simpa only [hgg] using hexp) k' (by ring)).trans ?_
    have h3 : pheat L ((k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 ≤ 2 * pheat L ((k' + 1 : ℕ) * b) 0 := by
      refine pheat_zero_le_two_mul hL (by positivity) ?_
      have h4 : ((n + 1 : ℕ) : ℝ) * h = b / 2 := by rw [← hbn]; ring
      rw [h4]
      linarith
    have h5 : (2 : ℝ≥0∞) * 2 ^ (k' + 1) ≤ ENNReal.ofReal (4 + 6144 * Real.pi / cs) ^ (k' + 1) := by
      calc (2 : ℝ≥0∞) * 2 ^ (k' + 1) ≤ 2 ^ (k' + 1) * 2 ^ (k' + 1) := by
            gcongr
            exact le_self_pow₀ one_le_two (by omega)
        _ = 4 ^ (k' + 1) := by rw [← mul_pow]; norm_num
        _ ≤ _ := by
            gcongr
            rw [← ENNReal.ofReal_ofNat 4]
            refine ENNReal.ofReal_le_ofReal ?_
            have : 0 ≤ 6144 * Real.pi / cs := by positivity
            linarith
    calc pheat L ((k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 * 2 ^ (k' + 1) * ENNReal.ofReal (L ^ 2)
        ≤ 2 * pheat L ((k' + 1 : ℕ) * b) 0 * 2 ^ (k' + 1) * ENNReal.ofReal (L ^ 2) := by gcongr
      _ = 2 * 2 ^ (k' + 1) * (ENNReal.ofReal (L ^ 2) * pheat L ((k' + 1 : ℕ) * b) 0) := by ring
      _ ≤ _ := by gcongr

end BoseGas2D.Gas
