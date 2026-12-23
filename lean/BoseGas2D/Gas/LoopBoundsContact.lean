-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopBoundsWalk

/-!
# Contacts of the two halves of the legs of a loop

A leg of `2 (n + 1)` steps is cut into two halves, and a loop of `k` legs is a loop of `2 k` half
legs. The bounds for loops of blocks then apply to the contacts of a loop with a given leg, to the
contacts of two legs of a loop, and to the exponential moments of the contact area.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LoopBounds

/-! ### Weights of loops -/

theorem loopTrace_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j k : ℕ) (hk : 1 ≤ k) :
    loopTrace (cellLegs L j) (legKernel (periodicHeat L h)) (fun _ => 1) k =
      ENNReal.ofReal (L ^ 2) * pheat L (k * ((j + 1 : ℕ) * h)) 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = k * (j + 1) :=
    ⟨k * (j + 1) - 1, Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos j))⟩
  unfold loopTrace
  rw [legKernel_eq_blockKernel hL hh]
  have h1 := lintegral_links_blocks (ν := volume.restrict (cell L)) (hop L h) (m := j + 1) hN
    fun _ => 1
  have h2 := lintegral_loop (ν := volume.restrict (cell L)) (M := fun _ _ => hop L h)
    (fun _ => by fun_prop) (E := fun _ => 1) measurable_const N
  simp only [mul_one, one_mul] at h1 h2
  simp only [Finset.prod_const_one, mul_one]
  refine h1.trans (h2.trans ?_)
  simp_rw [steps_hop hL hh hh, hop_self]
  rw [setLIntegral_const, volume_cell hL, mul_comm]
  congr 2
  have h3 : ((N : ℝ) + 1) = k * (j + 1 : ℕ) := by exact_mod_cast hN
  calc (N : ℝ) * h + h = ((N : ℝ) + 1) * h := by ring
    _ = _ := by rw [h3]; ring

/-! ### Halves of legs -/

section Half

variable {j n : ℕ}

/-- The first and the second half of a leg. -/
def half (hj : j + 1 = 2 * (n + 1)) (s : Fin 2) (w : Fin (j + 1) → Plane) : Fin (n + 1) → Plane :=
  fun l => w ⟨l + (n + 1) * s, by
    have h1 : (n + 1) * (s : ℕ) ≤ (n + 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩

theorem measurable_half (hj : j + 1 = 2 * (n + 1)) (s : Fin 2) : Measurable (half hj s) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem half_blocks (hj : j + 1 = 2 * (n + 1)) {N k : ℕ} (hN : N = k * (j + 1))
    (hN' : N = k * 2 * (n + 1)) (x : Fin N → Plane) (a : Fin k) (s : Fin 2) :
    half hj s (blocks hN x a) = blocks hN' x (finProdFinEquiv (a, s)) := by
  funext l
  unfold half blocks
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val]
  rw [hj]
  ring

/-- A loop of legs is a loop of half legs. -/
theorem lintegral_links_half (hj : j + 1 = 2 * (n + 1)) (L : ℝ) (Q : Plane → Plane → ℝ≥0∞) (k : ℕ)
    (F : (Fin k → Fin 2 → Fin (n + 1) → Plane) → ℝ≥0∞) :
    ∫⁻ w : Fin k → Fin (j + 1) → Plane, links (blockKernel Q) (finRotate k) w *
        F (fun a s => half hj s (w a)) ∂(Measure.pi fun _ => cellLegs L j) =
      ∫⁻ y : Fin (k * 2) → Fin (n + 1) → Plane, links (blockKernel Q) (finRotate (k * 2)) y *
        F (fun a s => y (finProdFinEquiv (a, s))) ∂(Measure.pi fun _ => cellLegs L n) := by
  have hN' : k * (j + 1) = k * 2 * (n + 1) := by rw [hj]; ring
  have h1 := lintegral_links_blocks (ν := volume.restrict (cell L)) Q (m := j + 1)
    (rfl : k * (j + 1) = k * (j + 1)) fun w => F fun a s => half hj s (w a)
  have h2 := lintegral_links_blocks (ν := volume.restrict (cell L)) Q (m := n + 1) hN'
    fun y => F fun a s => y (finProdFinEquiv (a, s))
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp_rw [half_blocks hj rfl hN']

/-- The number of the halves in which two legs meet. -/
def contact (hj : j + 1 = 2 * (n + 1)) (L ρ : ℝ) (w w' : Fin (j + 1) → Plane) : ℝ≥0∞ :=
  ∑ s, meets L ρ (half hj s w) (half hj s w')

theorem measurable_contact (hj : j + 1 = 2 * (n + 1)) (L ρ : ℝ) :
    Measurable (Function.uncurry (contact hj L ρ)) := by
  unfold contact Function.uncurry
  exact Finset.measurable_sum _ fun s _ => measurable_kernel_comp (measurable_meets L ρ)
    ((measurable_half hj s).comp measurable_fst) ((measurable_half hj s).comp measurable_snd)

theorem one_le_contact (hj : j + 1 = 2 * (n + 1)) {L ρ : ℝ} {w w' : Fin (j + 1) → Plane}
    (h : ∃ l, torusNorm L (w l - w' l) ≤ ρ) : 1 ≤ contact hj L ρ w w' := by
  obtain ⟨l, hl⟩ := h
  have hs : (l : ℕ) / (n + 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos n)]
    have := l.isLt
    omega
  have hr : (l : ℕ) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  have h1 : 1 ≤ meets L ρ (half hj ⟨_, hs⟩ w) (half hj ⟨_, hs⟩ w') := by
    refine one_le_meets ⟨⟨_, hr⟩, ?_⟩
    unfold half
    have h2 : ∀ p, (⟨(l : ℕ) % (n + 1) + (n + 1) * ((l : ℕ) / (n + 1)), p⟩ : Fin (j + 1)) = l :=
      fun p => Fin.ext (Nat.mod_add_div _ _)
    simp only [h2]
    exact hl
  exact h1.trans (Finset.single_le_sum
    (f := fun s => meets L ρ (half hj s w) (half hj s w')) (fun _ _ => zero_le) (Finset.mem_univ _))

end Half

/-! ### Contacts with a given leg -/

theorem links_one_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n K k : ℕ} (hK : K = k + 1)
    {D : (Fin (n + 1) → Plane) → ℝ≥0∞} (hD : Measurable D) (m : Fin K) :
    ∫⁻ y : Fin K → Fin (n + 1) → Plane, links (blockKernel (hop L h)) (finRotate K) y * D (y m)
          ∂(Measure.pi fun _ => cellLegs L n) ≤
      pheat L (k * ((n + 1 : ℕ) * h) + h) 0 * ∫⁻ y, inner L h y * D y ∂(cellLegs L n) := by
  subst hK
  exact lintegral_links_one_le hL hh hD m

theorem measurable_links {S : Type*} [MeasurableSpace S] {M : S → S → ℝ≥0∞}
    (hM : Measurable (Function.uncurry M)) {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Measurable (links M π) := by
  unfold links
  exact Finset.measurable_prod _ fun i _ =>
    measurable_kernel_comp hM (measurable_pi_apply _) (measurable_pi_apply _)

theorem lintegral_contact_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (ρ : ℝ) {j n : ℕ}
    (hj : j + 1 = 2 * (n + 1)) {k : ℕ} (hk : 1 ≤ k) (a : Fin k) (w' : Fin (j + 1) → Plane) :
    ∫⁻ w : Fin k → Fin (j + 1) → Plane, links (blockKernel (hop L h)) (finRotate k) w *
        contact hj L ρ (w a) w' ∂(Measure.pi fun _ => cellLegs L j) ≤
      2 * pheat L (k * ((j + 1 : ℕ) * h)) 0 * ∑ s, area L h ρ (half hj s w') := by
  have h1 := lintegral_links_half hj L (hop L h) k
    fun y => ∑ s, meets L ρ (y a s) (half hj s w')
  have hmm : ∀ s, Measurable fun y => meets L ρ y (half hj s w') := fun s =>
    measurable_meets_left L ρ _
  have hlm : Measurable (links (blockKernel (hop L h) (m := n + 1)) (finRotate (k * 2))) :=
    measurable_links (measurable_blockKernel L h) _
  refine (le_of_eq h1).trans ?_
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum]
  · refine Finset.sum_le_sum fun s _ => ?_
    have hK : k * 2 = (2 * k - 1) + 1 := by omega
    refine (links_one_le hL hh hK (hmm s) (finProdFinEquiv (a, s))).trans ?_
    unfold area
    gcongr
    refine pheat_zero_le_two_mul hL (by positivity) ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : ((j + 1 : ℕ) : ℝ) = 2 * (n + 1 : ℕ) := by exact_mod_cast hj
    rw [h2, h3]
    have h4 : 0 < ((n + 1 : ℕ) : ℝ) * h := by positivity
    nlinarith
  · intro s _
    exact hlm.mul ((hmm s).comp (measurable_pi_apply _))

/-! ### Contacts of two legs -/

theorem links_two_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n K : ℕ} (l' b : ℕ)
    (hK : K = l' + 1 + (b + 1) + 1)
    {D : (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hD : Measurable (Function.uncurry D)) (m m' : Fin K) (hm : (m' : ℕ) = m + (l' + 1)) :
    ∫⁻ y : Fin K → Fin (n + 1) → Plane,
        links (blockKernel (hop L h)) (finRotate K) y * D (y m) (y m')
          ∂(Measure.pi fun _ => cellLegs L n) ≤
      pheat L (l' * ((n + 1 : ℕ) * h) + h) 0 * pheat L ((b + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 *
        ∫⁻ y', inner L h y' * ∫⁻ y, inner L h y * D y y' ∂(cellLegs L n) ∂(cellLegs L n) := by
  subst hK
  have hle : m ≤ m' := Fin.le_def.2 (by omega)
  have hl : ((m' - m : Fin (l' + 1 + (b + 1) + 1)) : ℕ) = l' + 1 := by
    rw [Fin.sub_val_of_le hle]; omega
  have h1 := lintegral_links_rotate (ν := cellLegs L n) (blockKernel (hop L h)) m
    fun y => D (y 0) (y (m' - m))
  simp only [zero_add, sub_add_cancel] at h1
  rw [h1]
  exact lintegral_links_two_le hL hh l' b hD _ hl

theorem lintegral_contact_pair_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (ρ : ℝ) {j n : ℕ}
    (hj : j + 1 = 2 * (n + 1)) {k : ℕ} (hk : k * ((j + 1 : ℕ) * h) ≤ L ^ 2) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∫⁻ y : Fin (n + 1) → Plane, inner L h y * area L h ρ y ∂(cellLegs L n) ≤
      ENNReal.ofReal J) (a a' : Fin k) (haa : a < a') :
    ∫⁻ w : Fin k → Fin (j + 1) → Plane, links (blockKernel (hop L h)) (finRotate k) w *
        contact hj L ρ (w a) (w a') ∂(Measure.pi fun _ => cellLegs L j) ≤
      ENNReal.ofReal (L ^ 2) * pheat L (k * ((j + 1 : ℕ) * h)) 0 *
        ENNReal.ofReal (512 * Real.pi * J / (L ^ 2 * ((j + 1 : ℕ) * h)) *
          (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a)))) := by
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ1, hδ⟩ : ∃ δ : ℕ, 1 ≤ δ ∧ (a' : ℕ) = a + δ := ⟨a' - a, by omega, by omega⟩
  have hδk : δ < k := by have := a'.isLt; omega
  have hδr : (a' : ℝ) - a = δ := by rw [show (a' : ℝ) = ((a' : ℕ) : ℝ) from rfl, hδ]; push_cast; ring
  rw [hδr]
  set b : ℝ := (j + 1 : ℕ) * h with hbdef
  have hb : 0 < b := by positivity
  have h3 : ((j + 1 : ℕ) : ℝ) = 2 * (n + 1 : ℕ) := by exact_mod_cast hj
  have hb2 : ((n + 1 : ℕ) : ℝ) * h = b / 2 := by rw [hbdef, h3]; ring
  have hδ0 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have hkδ : (1 : ℝ) ≤ k - δ := by
    have : ((δ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hδk
    push_cast at this
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 := lintegral_links_half hj L (hop L h) k fun y => ∑ s, meets L ρ (y a s) (y a' s)
  have hlm : Measurable (links (blockKernel (hop L h) (m := n + 1)) (finRotate (k * 2))) :=
    measurable_links (measurable_blockKernel L h) _
  have hone : ∀ s : Fin 2, ∫⁻ y : Fin (k * 2) → Fin (n + 1) → Plane,
      links (blockKernel (hop L h)) (finRotate (k * 2)) y *
        meets L ρ (y (finProdFinEquiv (a, s))) (y (finProdFinEquiv (a', s)))
          ∂(Measure.pi fun _ => cellLegs L n) ≤
      ENNReal.ofReal (8 / (δ * b)) * ENNReal.ofReal (8 / ((k - δ) * b)) * ENNReal.ofReal J := by
    intro s
    refine (links_two_le hL hh (2 * δ - 1) (2 * (k - δ) - 2) (by omega) (measurable_meets L ρ)
      (finProdFinEquiv (a, s)) (finProdFinEquiv (a', s)) ?_).trans ?_
    · simp only [finProdFinEquiv_apply_val]
      omega
    · have hbd : ∀ (x : ℝ), 1 ≤ x → x ≤ k → ∀ t, x * (b / 2) ≤ t →
          pheat L t 0 ≤ ENNReal.ofReal (8 / (x * b)) := by
        intro x hx1 hxk t ht
        have hx : 0 < x * (b / 2) := by positivity
        have hxL : x * (b / 2) ≤ L ^ 2 := by
          have : x * b ≤ k * b := by gcongr
          nlinarith
        refine ((pheat_zero_anti hL hx ht).trans (pheat_zero_le hL hx hxL)).trans (le_of_eq ?_)
        congr 1
        field_simp
        norm_num
      gcongr
      · refine hbd δ hδ0 (by linarith) _ ?_
        have : ((2 * δ - 1 : ℕ) : ℝ) = 2 * δ - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this, hb2]
        nlinarith
      · refine hbd (k - δ) hkδ (by linarith) _ ?_
        have : ((2 * (k - δ) - 2 + 1 : ℕ) : ℝ) = 2 * (k - δ) - 1 := by
          have h5 : 2 * (k - δ) - 2 + 1 + 1 = 2 * (k - δ) := by omega
          have h6 : ((2 * (k - δ) - 2 + 1 : ℕ) : ℝ) + 1 = 2 * ((k - δ : ℕ) : ℝ) := by
            exact_mod_cast h5
          rw [Nat.cast_sub hδk.le] at h6
          linarith
        rw [this, hb2]
        nlinarith
      · exact hJ
  refine (le_of_eq h1).trans ?_
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum]
  · refine (Finset.sum_le_sum fun s _ => hone s).trans ?_
    have h7 : ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (4 * Real.pi * (k * b))⁻¹ ≤
        ENNReal.ofReal (L ^ 2) * pheat L (k * b) 0 := by
      gcongr; exact le_pheat_zero
    refine le_trans (le_of_eq ?_) (mul_le_mul_left h7 _)
    rw [Fin.sum_univ_two, ← two_mul, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · intro s _
    exact hlm.mul (measurable_kernel_comp (measurable_meets L ρ) (measurable_pi_apply _)
      (measurable_pi_apply _))

theorem sum_Ico_inv_le (k : ℕ) : ∑ δ ∈ Finset.Ico 1 k, 1 / (δ : ℝ) ≤ 1 + Real.log k := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · have h1 := harmonic_le_one_add_log (k - 1)
    have h2 : ∑ δ ∈ Finset.Ico 1 k, 1 / (δ : ℝ) = (harmonic (k - 1) : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      unfold harmonic
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_div, add_comm]
    rw [h2]
    refine h1.trans ?_
    have h3 : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
    have h4 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have := Real.log_le_log h3 h4
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have := Real.log_natCast_nonneg k
    linarith

/-- The sum over all pairs of legs. -/
theorem sum_pairs_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
      (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a))) ≤ 6 * k * Real.log k := by
  rcases hk.eq_or_lt with rfl | hk2
  · have : ∀ a : Fin 1, Finset.univ.filter (fun a' => a < a') = ∅ := by
      intro a
      ext a'
      simp [Subsingleton.elim a a']
    simp [this]
  have hlog : (1 : ℝ) / 2 ≤ Real.log k := by
    have h1 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
    have h2 := Real.log_two_gt_d9
    linarith
  have key : ∀ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
      (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a))) ≤ 6 * Real.log k := by
    intro a
    set g : ℕ → ℝ := fun δ => 1 / (δ : ℝ) + 1 / (k - (δ : ℝ)) with hg
    have h1 : ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
        (1 / ((a' : ℝ) - a) + 1 / (k - ((a' : ℝ) - a))) =
        ∑ δ ∈ (Finset.univ.filter (fun a' => a < a')).image (fun a' : Fin k => (a' : ℕ) - a),
          g δ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a' ha' => ?_
        have h2 : a < a' := (Finset.mem_filter.1 ha').2
        have h3 : (a : ℕ) ≤ a' := (Fin.lt_def.1 h2).le
        simp only [hg]
        rw [Nat.cast_sub h3]
      · intro x hx y hy hxy
        have h2 : a < x := (Finset.mem_filter.1 hx).2
        have h3 : a < y := (Finset.mem_filter.1 hy).2
        have h4 := Fin.lt_def.1 h2
        have h5 := Fin.lt_def.1 h3
        simp only at hxy
        exact Fin.ext (by omega)
    have h2 : ∀ δ ∈ Finset.Ico 1 k, 0 ≤ g δ := by
      intro δ hδ
      have h3 := Finset.mem_Ico.1 hδ
      have h4 : (δ : ℝ) < k := by exact_mod_cast h3.2
      have h5 : (0 : ℝ) < k - δ := by linarith
      simp only [hg]
      positivity
    have h3 : ∑ δ ∈ Finset.Ico 1 k, 1 / ((k : ℝ) - δ) = ∑ δ ∈ Finset.Ico 1 k, 1 / (δ : ℝ) := by
      refine Finset.sum_nbij' (fun δ => k - δ) (fun δ => k - δ) ?_ ?_ ?_ ?_ ?_
      · intro δ hδ; have := Finset.mem_Ico.1 hδ; exact Finset.mem_Ico.2 (by omega)
      · intro δ hδ; have := Finset.mem_Ico.1 hδ; exact Finset.mem_Ico.2 (by omega)
      · intro δ hδ; have := Finset.mem_Ico.1 hδ; omega
      · intro δ hδ; have := Finset.mem_Ico.1 hδ; omega
      · intro δ hδ
        have := Finset.mem_Ico.1 hδ
        rw [Nat.cast_sub this.2.le]
    rw [h1]
    calc ∑ δ ∈ (Finset.univ.filter (fun a' => a < a')).image (fun a' : Fin k => (a' : ℕ) - a), g δ
        ≤ ∑ δ ∈ Finset.Ico 1 k, g δ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun δ hδ _ => h2 δ hδ
          intro δ hδ
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hδ
          have h4 := Fin.lt_def.1 (Finset.mem_filter.1 ha').2
          have h5 := a'.isLt
          exact Finset.mem_Ico.2 (by omega)
      _ = 2 * ∑ δ ∈ Finset.Ico 1 k, 1 / (δ : ℝ) := by
          simp only [hg]
          rw [Finset.sum_add_distrib, h3]
          ring
      _ ≤ 6 * Real.log k := by
          have := sum_Ico_inv_le k
          linarith
  refine (Finset.sum_le_sum fun a _ => key a).trans (le_of_eq ?_)
  simp
  ring

/-! ### Exponential moments -/

theorem prod_le_half_sum {k' : ℕ} (g : Fin (k' + 1 + k' + 1) → ℝ≥0∞) :
    2 * ∏ i, g i ≤ (∏ i : Fin (k' + 1 + k' + 1), if (i : ℕ) < k' + 1 then g i * g i else 1) +
      ∏ i : Fin (k' + 1 + k' + 1), if (i : ℕ) < k' + 1 then 1 else g i * g i := by
  have h1 : ∏ i, g i = (∏ i : Fin (k' + 1 + k' + 1), if (i : ℕ) < k' + 1 then g i else 1) *
      ∏ i : Fin (k' + 1 + k' + 1), if (i : ℕ) < k' + 1 then 1 else g i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine (two_mul_le_sq_add_sq _ _).trans (le_of_eq ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> split_ifs <;> simp

/-- Factors for all blocks of a loop. -/
theorem links_all_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ}
    {g : (Fin (n + 1) → Plane) → ℝ≥0∞} (hg : Measurable g)
    (hg2 : ∀ x, ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      (g (Fin.cons x w) * g (Fin.cons x w)) ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤ 2)
    {K : ℕ} (k' : ℕ) (hK : K = k' + 1 + k' + 1) :
    ∫⁻ y : Fin K → Fin (n + 1) → Plane, links (blockKernel (hop L h)) (finRotate K) y *
        ∏ i, g (y i) ∂(Measure.pi fun _ => cellLegs L n) ≤
      pheat L ((k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 * 2 ^ (k' + 1) * ENNReal.ofReal (L ^ 2) := by
  subst hK
  set G : (Fin (n + 1) → Plane) → ℝ≥0∞ := fun y => g y * g y with hG
  have hGm : Measurable G := hg.mul hg
  set B := pheat L ((k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 * 2 ^ (k' + 1) *
    ENNReal.ofReal (L ^ 2) with hB
  set F : (Fin (k' + 1 + k' + 1) → Fin (n + 1) → Plane) → ℝ≥0∞ := fun y =>
    ∏ i : Fin (k' + 1 + k' + 1), if (i : ℕ) < k' + 1 then G (y i) else 1 with hF
  set F' : (Fin (k' + 1 + k' + 1) → Fin (n + 1) → Plane) → ℝ≥0∞ := fun y =>
    ∏ i : Fin (k' + 1 + k' + 1), if (i : ℕ) < k' + 1 then 1 else G (y i) with hF'
  have hlm : Measurable (links (blockKernel (hop L h) (m := n + 1))
      (finRotate (k' + 1 + k' + 1))) := measurable_links (measurable_blockKernel L h) _
  have hFm : Measurable F := by
    refine Finset.measurable_prod _ fun i _ => ?_
    split_ifs
    · exact hGm.comp (measurable_pi_apply i)
    · exact measurable_const
  have h1 : ∫⁻ y, links (blockKernel (hop L h)) (finRotate _) y * F y
      ∂(Measure.pi fun _ => cellLegs L n) ≤ B := lintegral_links_half_le hL hh hGm hg2 k'
  set m : Fin (k' + 1 + k' + 1) := ⟨k' + 1, by omega⟩ with hm
  have h2 : ∀ y, F (fun i => y (i + m)) = F' y := by
    intro y
    simp only [hF, hF']
    rw [← Equiv.prod_comp (Equiv.addRight m)
      fun i : Fin (k' + 1 + k' + 1) => if (i : ℕ) < k' + 1 then 1 else G (y i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight]
    have h3 : ((i + m : Fin (k' + 1 + k' + 1)) : ℕ) =
        if (i : ℕ) < k' + 1 then (i : ℕ) + (k' + 1) else i - (k' + 1) := by
      rw [Fin.val_add]
      have := i.isLt
      simp only [hm]
      split_ifs with h4
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have h6 := i.isLt
    by_cases h4 : (i : ℕ) < k' + 1
    · rw [ite_eq_left h4] at h3
      have h7 : ¬((i + m : Fin (k' + 1 + k' + 1)) : ℕ) < k' + 1 := by rw [h3]; omega
      rw [ite_eq_left h4]
      exact (ite_eq_right h7).symm
    · rw [ite_eq_right h4] at h3
      have h7 : ((i + m : Fin (k' + 1 + k' + 1)) : ℕ) < k' + 1 := by rw [h3]; omega
      rw [ite_eq_right h4]
      exact (ite_eq_left h7).symm
  have h5 : ∫⁻ y, links (blockKernel (hop L h)) (finRotate _) y * F' y
      ∂(Measure.pi fun _ => cellLegs L n) ≤ B := by
    simp_rw [← h2]
    rw [lintegral_links_rotate (ν := cellLegs L n) (blockKernel (hop L h)) m F]
    exact h1
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  calc ∫⁻ y, 2 * (links (blockKernel (hop L h)) (finRotate _) y * ∏ i, g (y i))
        ∂(Measure.pi fun _ => cellLegs L n)
      ≤ ∫⁻ y, (links (blockKernel (hop L h)) (finRotate _) y * F y +
          links (blockKernel (hop L h)) (finRotate _) y * F' y)
            ∂(Measure.pi fun _ => cellLegs L n) := by
        refine lintegral_mono fun y => ?_
        rw [← mul_add, mul_left_comm]
        gcongr
        exact prod_le_half_sum fun i => g (y i)
    _ ≤ B + B := by
        have hm1 : Measurable fun y => links (blockKernel (hop L h)) (finRotate _) y * F y :=
          hlm.mul hFm
        rw [lintegral_add_left hm1]
        exact add_le_add h1 h5
    _ = 2 * B := (two_mul B).symm

end BoseGas2D.Gas.LoopBounds
