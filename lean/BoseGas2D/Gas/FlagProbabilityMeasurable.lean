-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Environment
public import BoseGas2D.Gas.RemovalBoxes
public import BoseGas2D.Gas.LegsBasic

/-!
# The condition on a box is measurable

The tests of the middle points, strongly good legs, and boxes with enough strongly good legs are
measurable conditions on the paths. So mean values of finite sums can be computed term by term.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.FlagProbability

variable {γ : Type*} [MeasurableSpace γ] {ι : Type} {j : ℕ} {v : ℝ → ℝ≥0∞}

/-! ### The kernel of an arm -/

theorem measurableSet_confined (R : ℝ) {w : γ → Fin (j + 1) → Plane} (hw : Measurable w) :
    MeasurableSet {g | Confined R (w g)} := by
  have h : {g | Confined R (w g)} = ⋂ k, {g | ‖w g k - w g 0‖ ≤ R} := by
    ext g; simp [Confined]
  rw [h]
  exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const

theorem measurable_mul_fun {f g : γ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x := hf.mul hg

theorem measurable_boltzmann {f : γ → ℝ} (hf : Measurable f) :
    Measurable fun g => ENNReal.ofReal (Real.exp (-f g)) := hf.neg.exp.ennreal_ofReal

theorem measurable_legEnergy_comp (hv : Measurable v) (L h : ℝ) (m : ℕ)
    {c : γ → ι → Fin (j + 1) → Plane} {w : γ → Fin (j + 1) → Plane} (hc : Measurable c)
    (hw : Measurable w) (i : ι) : Measurable fun g => legEnergy v L h m (w g) (c g i) := by
  have h0 : Measurable fun g => (w g, c g i) := hw.prodMk ((measurable_pi_apply i).comp hc)
  have h1 := (measurable_legEnergy hv L h m j).comp h0
  exact h1

open Classical in
theorem measurable_armWeight (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset ι)
    {c : γ → ι → Fin (j + 1) → Plane} {z : γ → Plane} {w : γ → Fin (j + 1) → Plane}
    (hc : Measurable c) (hz : Measurable z) (hw : Measurable w) :
    Measurable fun g => legKernel (heat h) (w g) (fun _ => z g) * if Confined (10 * s) (w g) then
      ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w g) (c g i))) else 0 := by
  have h1 : Measurable fun g => legKernel (heat h) (w g) (fun _ => z g) :=
    Unfold.measurable_legKernel_heat h hw (measurable_pi_iff.2 fun _ => hz)
  have h3 : Measurable fun g =>
      ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w g) (c g i))) :=
    Finset.measurable_fun_prod _ fun i _ =>
      measurable_boltzmann (measurable_legEnergy_comp hv L h m hc hw i)
  have h4 : Measurable fun g => if Confined (10 * s) (w g) then
      ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w g) (c g i))) else 0 :=
    Measurable.ite (measurableSet_confined _ hw) h3 measurable_const
  exact measurable_mul_fun h1 h4

theorem measurable_armKernel (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset ι)
    {c : γ → ι → Fin (j + 1) → Plane} {a z : γ → Plane}
    (hc : Measurable c) (ha : Measurable a) (hz : Measurable z) :
    Measurable fun g => armKernel v L h m s O (c g) (a g) (z g) := by
  classical
  have h1 : (fun g => armKernel v L h m s O (c g) (a g) (z g)) = fun g => ∫⁻ Q : Fin j → Plane,
      legKernel (heat h) (Fin.cons (a g) Q : Fin (j + 1) → Plane) (fun _ => z g) *
        if Confined (10 * s) (Fin.cons (a g) Q : Fin (j + 1) → Plane) then ∏ i ∈ O, ENNReal.ofReal
          (Real.exp (-legEnergy v L h m (Fin.cons (a g) Q : Fin (j + 1) → Plane) (c g i))) else 0 := by
    funext g
    unfold armKernel armIntegral
    rw [Unfold.lintegral_startLegs (a g) j]
    exact measurable_armWeight hv L h m s O (c := fun _ => c g) (z := fun _ => z g) (w := fun w => w)
      measurable_const measurable_const measurable_id
  rw [h1]
  exact (measurable_armWeight (γ := γ × (Fin j → Plane)) hv L h m s O (c := fun p => c p.1)
    (z := fun p => z p.1) (w := fun p => Fin.cons (a p.1) p.2) (hc.comp measurable_fst)
    (hz.comp measurable_fst) (Unfold.measurable_cons (ha.comp measurable_fst)
      measurable_snd)).lintegral_prod_right'

/-! ### The tests -/

theorem measurableSet_passesTests (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (O : Finset ι)
    (i : ι) {P Q : γ → ι → Fin (j + 1) → Plane} {b : γ → ι → Plane} {z : γ → Plane}
    (hP : Measurable P) (hQ : Measurable Q) (hb : Measurable b) (hz : Measurable z) :
    MeasurableSet {g | PassesTests v L h m s r₀ (P g) (Q g) (b g) O i (z g)} := by
  have heq : {g | PassesTests v L h m s r₀ (P g) (Q g) (b g) O i (z g)} =
      {g | ‖z g - P g i 0‖ ≤ 6 * s} ∩ {g | ‖b g i - z g‖ ≤ 6 * s} ∩
        (⋂ i' ∈ O, {g | r₀ < torusNorm L (z g - Q g i' 0)}) ∩
        {g | ENNReal.ofReal (heat ((j + 1) * h) (z g - P g i 0) / 2) ≤
          armKernel v L h m s O (P g) (P g i 0) (z g)} ∩
        {g | ENNReal.ofReal (heat ((j + 1) * h) (b g i - z g) / 2) ≤
          armKernel v L h m s O (Q g) (z g) (b g i)} := by
    ext g
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  have hP' : ∀ i' k, Measurable fun g => P g i' k := fun i' k => by fun_prop
  have hQ' : ∀ i' k, Measurable fun g => Q g i' k := fun i' k => by fun_prop
  have hb' : ∀ i', Measurable fun g => b g i' := fun i' => by fun_prop
  have hheat := measurable_heat ((j + 1) * h)
  rw [heq]
  refine (((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact measurableSet_le (hz.sub (hP' i 0)).norm measurable_const
  · exact measurableSet_le ((hb' i).sub hz).norm measurable_const
  · exact MeasurableSet.biInter (Finset.countable_toSet O) fun i' _ =>
      measurableSet_lt measurable_const ((measurable_torusNorm L).comp (hz.sub (hQ' i' 0)))
  · exact measurableSet_le (ENNReal.measurable_ofReal.comp
      ((hheat.comp (hz.sub (hP' i 0))).div_const _)) (measurable_armKernel hv L h m s O hP (hP' i 0) hz)
  · exact measurableSet_le (ENNReal.measurable_ofReal.comp
      ((hheat.comp ((hb' i).sub hz)).div_const _)) (measurable_armKernel hv L h m s O hQ hz (hb' i))

theorem measurableSet_planeBox (s : ℝ) (e : Fin 2 → ℤ) {x z : γ → Plane} (hx : Measurable x)
    (hz : Measurable z) : MeasurableSet {g | z g ∈ planeBox s (squareOf s (x g) + e)} := by
  have h : {g | z g ∈ planeBox s (squareOf s (x g) + e)} =
      ⋂ l, {g | s * ((⌊x g l / s⌋ + e l : ℤ) : ℝ) ≤ z g l} ∩
        {g | z g l < s * (((⌊x g l / s⌋ + e l : ℤ) : ℝ) + 1)} := by
    ext g
    simp only [planeBox, squareOf, mem_ofPred_eq, Pi.add_apply, mem_Ico, mem_iInter, mem_inter_iff]
  have hx' : ∀ l, Measurable fun g => ((⌊x g l / s⌋ + e l : ℤ) : ℝ) := fun l => by
    have h1 : Measurable fun g => ⌊x g l / s⌋ := Int.measurable_floor.comp (by fun_prop)
    exact (measurable_from_top (f := fun a : ℤ => ((a + e l : ℤ) : ℝ))).comp h1
  have hz' : ∀ l, Measurable fun g => z g l := fun l => by fun_prop
  rw [h]
  refine MeasurableSet.iInter fun l => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le ((hx' l).const_mul s) (hz' l)
  · exact measurableSet_lt (hz' l) (((hx' l).add_const 1).const_mul s)

/-! ### Strongly good legs -/

variable [Fintype ι] [DecidableEq ι]

theorem measurableSet_isStrong (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ ν : ℝ) (i : ι)
    {P Q : γ → ι → Fin (j + 1) → Plane} {b : γ → ι → Plane}
    (hP : Measurable P) (hQ : Measurable Q) (hb : Measurable b) :
    MeasurableSet {g | IsStrong v L h m s r₀ ν (P g) (Q g) (b g) i} := by
  have heq : {g | IsStrong v L h m s r₀ ν (P g) (Q g) (b g) i} =
      ({g | Confined (10 * s) (P g i)} ∩ {g | Confined (10 * s) (Q g i)}) ∩
        (⋂ i', ⋂ _ : i' ≠ i, {g | r₀ < torusNorm L (P g i 0 - P g i' 0)} ∩
          {g | r₀ < torusNorm L (b g i - b g i')}) ∩
        {g | PassesTests v L h m s r₀ (P g) (Q g) (b g) (Finset.univ.erase i) i (Q g i 0)} ∩
        (⋂ d : Planar.Dir, ⋂ e : Bool, {g | ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
          volume {z | z ∈ planeBox s (squareOf s (P g i 0) + cellStep d e) ∧
            PassesTests v L h m s r₀ (P g) (Q g) (b g) (Finset.univ.erase i) i z}}) := by
    ext g
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  have hP' : ∀ i', Measurable fun g => P g i' := fun i' => by fun_prop
  have hQ' : ∀ i', Measurable fun g => Q g i' := fun i' => by fun_prop
  have hP0 : ∀ i' k, Measurable fun g => P g i' k := fun i' k => by fun_prop
  have hQ0 : ∀ i' k, Measurable fun g => Q g i' k := fun i' k => by fun_prop
  have hb' : ∀ i', Measurable fun g => b g i' := fun i' => by fun_prop
  have hn := measurable_torusNorm L
  rw [heq]
  refine ((((measurableSet_confined _ (hP' i)).inter (measurableSet_confined _ (hQ' i))).inter
    (.iInter fun i' => .iInter fun _ => ?_)).inter ?_).inter (.iInter fun d => .iInter fun e => ?_)
  · exact (measurableSet_lt measurable_const (hn.comp ((hP0 i 0).sub (hP0 i' 0)))).inter
      (measurableSet_lt measurable_const (hn.comp ((hb' i).sub (hb' i'))))
  · exact measurableSet_passesTests hv L h m s r₀ _ i hP hQ hb (hQ0 i 0)
  · refine measurableSet_le measurable_const ?_
    have h1 : MeasurableSet {p : γ × Plane |
        p.2 ∈ planeBox s (squareOf s (P p.1 i 0) + cellStep d e) ∧
          PassesTests v L h m s r₀ (P p.1) (Q p.1) (b p.1) (Finset.univ.erase i) i p.2} :=
      (measurableSet_planeBox s (cellStep d e) ((hP0 i 0).comp measurable_fst) measurable_snd).inter
        (measurableSet_passesTests hv L h m s r₀ _ i (hP.comp measurable_fst)
          (hQ.comp measurable_fst) (hb.comp measurable_fst) measurable_snd)
    exact measurable_measure_prodMk_left h1

omit [DecidableEq ι] in
/-- The number of indices with a measurable condition is measurable. -/
theorem measurable_card_filter {p : γ → ι → Prop} [∀ g, DecidablePred (p g)]
    (hp : ∀ i, MeasurableSet {g | p g i}) :
    Measurable fun g => ((Finset.univ.filter (p g)).card : ℝ) := by
  have h : (fun g => ((Finset.univ.filter (p g)).card : ℝ)) =
      fun g => ∑ i, {g | p g i}.indicator (fun _ => (1 : ℝ)) g := by
    funext g
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : p g i <;> simp [hi]
  rw [h]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hp i)

open Classical in
theorem measurableSet_isReserved (hv : Measurable v) (ρ L h ν c₁ C₂ : ℝ) (m : ℕ) {k : ℕ} [NeZero k]
    {n : ℕ} (x : Fin 2 → ZMod k) {P Q : γ → Fin n → Fin (j + 1) → Plane} {b : γ → Fin n → Plane}
    (hP : Measurable P) (hQ : Measurable Q) (hb : Measurable b) :
    MeasurableSet {g | IsReserved v ρ L h ν c₁ C₂ m (P g) (Q g) (b g) x} := by
  have hP0 : ∀ i, Measurable fun g => P g i 0 := fun i => by fun_prop
  have hb' : ∀ i, Measurable fun g => b g i := fun i => by fun_prop
  have h1 := fun (i : Fin n) (S : Set (Fin 2 → ZMod k)) => hP0 i (Removal.measurableSet_boxOf L k S)
  have h2 := fun (i : Fin n) (S : Set (Fin 2 → ZMod k)) => hb' i (Removal.measurableSet_boxOf L k S)
  refine (measurableSet_le measurable_const (measurable_card_filter fun i => ?_)).inter
    ((measurableSet_le (measurable_card_filter fun i => ?_) measurable_const).inter
      (measurableSet_le (measurable_card_filter fun i => ?_) measurable_const))
  · exact (h1 i {x}).inter (measurableSet_isStrong hv L h m (L / k) (guardRadius ρ) ν i hP hQ hb)
  · exact h1 i (boxNear 60 {x} : Finset _)
  · exact h2 i (boxNear 60 {x} : Finset _)

/-! ### Mean values of sums -/

theorem measurable_link (L T : ℝ) (n j : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Measurable fun w : Legs n j => ∑' u, liftKernel L (1 / T / (j + 1)) u (w i) (w (π i)) := by
  have h0 : Measurable fun w : Legs n j => (w i, w (π i)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (π i))
  have h1 := (measurable_tsum_liftKernel L (1 / T / (j + 1)) j).comp h0
  exact h1

theorem measurable_legsWeight (hv : Measurable v) (L T : ℝ) (m n j : ℕ) :
    Measurable (legsWeight v L T m : Legs n j → ℝ≥0∞) := by
  have h1 : Measurable fun w : Legs n j => pairSum (legEnergy v L (1 / T / (j + 1)) m) w :=
    Unfold.measurable_pairSum hv L _ m
  have h2 : Measurable fun w : Legs n j => ∑ π : Equiv.Perm (Fin n),
      links (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') π w := by
    refine Finset.measurable_fun_sum _ fun π _ => ?_
    unfold links
    exact Finset.measurable_fun_prod _ fun i _ => measurable_link L T n j π i
  have h3 := measurable_boltzmann h1
  unfold legsWeight
  exact measurable_mul_fun h2 h3

theorem gridMean_mono (v : ℝ → ℝ≥0∞) (L T : ℝ) (m : ℕ) {n j : ℕ} {F G : Legs n j → ℝ≥0∞}
    (h : ∀ w, F w ≤ G w) : gridMean v L T m F ≤ gridMean v L T m G := by
  unfold gridMean
  gcongr with w
  exact h w

/-- The mean value of a finite sum of measurable functions. -/
theorem gridMean_sum (hv : Measurable v) (L T : ℝ) (m : ℕ) {n j : ℕ} {κ : Type*} (S : Finset κ)
    (c : κ → ℝ≥0∞) {F : κ → Legs n j → ℝ≥0∞} (hF : ∀ a ∈ S, Measurable (F a)) :
    gridMean v L T m (fun w => ∑ a ∈ S, c a * F a w) = ∑ a ∈ S, c a * gridMean v L T m (F a) := by
  have hw := measurable_legsWeight hv L T m n j
  unfold gridMean
  simp_rw [Finset.mul_sum, mul_left_comm _ (c _)]
  have h1 : ∫⁻ w : Legs n j, ∑ a ∈ S, c a * (legsWeight v L T m w * F a w)
      ∂Measure.pi (fun _ => planeLegs L j) = ∑ a ∈ S, ∫⁻ w : Legs n j,
        c a * (legsWeight v L T m w * F a w) ∂Measure.pi (fun _ => planeLegs L j) :=
    lintegral_finsetSum _ fun a ha => (measurable_mul_fun hw (hF a ha)).const_mul _
  have h2 : ∀ a ∈ S, ∫⁻ w : Legs n j, c a * (legsWeight v L T m w * F a w)
      ∂Measure.pi (fun _ => planeLegs L j) = c a * ∫⁻ w : Legs n j, legsWeight v L T m w * F a w
        ∂Measure.pi (fun _ => planeLegs L j) := fun a ha =>
    lintegral_const_mul _ (measurable_mul_fun hw (hF a ha))
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h2 a ha, mul_left_comm]

end BoseGas2D.Gas.FlagProbability
