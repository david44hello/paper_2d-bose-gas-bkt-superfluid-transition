-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveIntegral
public import BoseGas2D.Gas.FieldBoundBoxes

/-!
# The pieces: definitions, measurability and dependence on the spectators

A piece belongs to a set `σ` of marks, the greatest good set `G`, two subsets `S₁, S₂` of `G` from the
expansions of the first and of the second arms, and the inner points `ω` of the arms outside `G`. The
free points are the middle points of the legs in `G` outside `T = S₁ ∪ S₂`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Planar (Vertex Dir)

/-- The parameters of the construction. -/
structure Par where
  /-- the interaction -/
  v : ℝ → ℝ≥0∞
  /-- the number of cells in each direction -/
  N : ℕ
  /-- the side of the cells -/
  s : ℝ
  /-- the time step -/
  h : ℝ
  /-- the distance to be kept -/
  r₀ : ℝ
  /-- the part of a cell without a lower bound -/
  ν : ℝ
  /-- the lower bound -/
  lam : ℝ
  /-- the probability of a mark -/
  α : ℝ
  /-- the truncation -/
  m : ℕ
  /-- the cap -/
  K : ℕ
  /-- the number of choices -/
  M₁ : ℕ

/-- The side of the torus. -/
abbrev Par.L (X : Par) : ℝ := X.N * X.s

variable {n j : ℕ}

/-- The first arms. -/
def fstArm (A : Fin n → Plane) (ω : Inner (Fin n) j) : Fin n → Fin (j + 1) → Plane :=
  Cut.consPath A fun i => (ω i).1

/-- The second arms. -/
def sndArm (y : Fin n → Plane) (ω : Inner (Fin n) j) : Fin n → Fin (j + 1) → Plane :=
  Cut.consPath y fun i => (ω i).2

variable (X : Par)

/-- The point `z` passes the tests for the leg `i` against the legs outside `G`. -/
def Tested (G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) (i : Fin n) (z : Plane) :
    Prop :=
  PassesTests X.v X.L X.h X.m X.s X.r₀ (fstArm A ω) (sndArm y ω) b Gᶜ i z

/-- The product of the kernels of the two arms of the leg `i` through the middle point `z`. -/
def armPair (G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) (i : Fin n) (z : Plane) :
    ℝ≥0∞ :=
  armKernel X.v X.L X.h X.m X.s Gᶜ (fstArm A ω) (A i) z *
    armKernel X.v X.L X.h X.m X.s Gᶜ (sndArm y ω) z (b i)

/-- The conditions on the anchors and on the legs outside `G`. -/
def OutsideOK (σ G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : Prop :=
  G ⊆ σ ∧ (∀ i ∈ G, AnchorOK X.L X.s X.r₀ X.K A b σ i) ∧
    IsClosed X.v X.L X.h X.m X.s X.r₀ X.K (fstArm A ω) (sndArm y ω) b σ G

/-- The weight of the marks and of the arms outside `G`. -/
def base (σ G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  ENNReal.ofReal (markWeight X.α σ) *
    (outWeight X.v X.L X.h X.m G (fstArm A ω) y * outWeight X.v X.L X.h X.m G (sndArm y ω) b)

/-- The unit `4πδ` of the densities. -/
def unit (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (4 * Real.pi * ((j + 1) * X.h))

open Classical in
/-- The density of the free point `i`. -/
def law (G T : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) (i : Fin n) (z : Plane) :
    ℝ≥0∞ :=
  if Tested X G A b y ω i z ∧ ∀ i' ∈ T, X.r₀ < torusNorm X.L (z - y i') then
    unit X j * armPair X G A b y ω i z else 0

/-- The weights of the two expansions. -/
abbrev Weights (n j : ℕ) : Type := Finset (Fin n) → (Fin n → Fin (j + 1) → Plane) →
  (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞

open Classical in
/-- The weight of the spectators. -/
def weight (U : Weights n j) (σ G S₁ S₂ : Finset (Fin n)) (A b y : Fin n → Plane)
    (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  if OutsideOK X σ G A b y ω ∧ (∀ i ∈ S₁ ∪ S₂, Tested X G A b y ω i (y i)) ∧
      Sep X.L X.r₀ y (S₁ ∪ S₂) then
    base X σ G A b y ω * (∏ i ∈ S₁ ∪ S₂, armPair X G A b y ω i (y i)) *
      (unit X j)⁻¹ ^ (G \ (S₁ ∪ S₂)).card * (U S₁ (fstArm A ω) A y * U S₂ (sndArm y ω) y b)
  else 0

/-- The density of the point `i` is bounded below on most of the three squares. -/
def Supplied (G T : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) (i : Fin n) : Prop :=
  ∀ (d : Dir) (c : Bool), ENNReal.ofReal ((1 - X.ν) * X.s ^ 2) ≤
    volume {z | z ∈ planeBox X.s (squareOf X.s (A i) + cellStep d c) ∧
      ENNReal.ofReal (X.lam / X.s ^ 2) ≤ law X G T A b y ω i z}

open Classical in
/-- The free points that can choose at the vertex `x`. -/
def suppliers (G T : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) (x : Vertex X.N) :
    Finset (Fin n) :=
  (G \ T).filter fun i => (fun l => (squareOf X.s (A i) l : ZMod X.N)) = vertexBox x ∧
    Supplied X G T A b y ω i

/-- The flagged vertices. -/
def flag [NeZero X.N] (G T : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) :
    Finset (Vertex X.N) :=
  Finset.univ.filter fun x => (suppliers X G T A b y ω x).card < 2 * X.M₁

/-- **The pieces.** -/
def piece [NeZero X.N] (U : Weights n j) (σ G S₁ S₂ : Finset (Fin n)) (A b : Fin n → Plane)
    (ω : Inner (Fin n) j) : Piece (Fin n) X.N where
  free := G \ (S₁ ∪ S₂)
  weight y := weight X U σ G S₁ S₂ A b y ω
  law y := law X G (S₁ ∪ S₂) A b y ω
  flag y := flag X G (S₁ ∪ S₂) A b y ω

/-! ### Dependence on the spectators -/

section Congr

variable {X} {G T σ : Finset (Fin n)} {A b y y' : Fin n → Plane} {ω ω' : Inner (Fin n) j}

theorem fstArm_zero (A : Fin n → Plane) (ω : Inner (Fin n) j) (i : Fin n) : fstArm A ω i 0 = A i := rfl

theorem sndArm_zero (y : Fin n → Plane) (ω : Inner (Fin n) j) (i : Fin n) : sndArm y ω i 0 = y i := rfl

theorem fstArm_congr {i : Fin n} (hω : ω i = ω' i) : fstArm A ω i = fstArm A ω' i := by
  simp only [fstArm, Cut.consPath, hω]

theorem sndArm_congr {i : Fin n} (hy : y i = y' i) (hω : ω i = ω' i) :
    sndArm y ω i = sndArm y' ω' i := by
  simp only [sndArm, Cut.consPath, hy, hω]

variable (hy : ∀ i ∉ G, y i = y' i) (hω : ∀ i ∉ G, ω i = ω' i)

include hy hω

theorem tested_congr (i : Fin n) (z : Plane) : Tested X G A b y ω i z ↔ Tested X G A b y' ω' i z :=
  passesTests_congr (fun i hi => fstArm_congr (hω i (Finset.mem_compl.1 hi)))
    (fun i hi => sndArm_congr (hy i (Finset.mem_compl.1 hi)) (hω i (Finset.mem_compl.1 hi))) rfl z

theorem armPair_congr (i : Fin n) (z : Plane) : armPair X G A b y ω i z = armPair X G A b y' ω' i z := by
  unfold armPair
  rw [armKernel_congr Gᶜ fun i hi => fstArm_congr (hω i (Finset.mem_compl.1 hi)),
    armKernel_congr Gᶜ fun i hi => sndArm_congr (hy i (Finset.mem_compl.1 hi))
      (hω i (Finset.mem_compl.1 hi))]

theorem outsideOK_congr : OutsideOK X σ G A b y ω ↔ OutsideOK X σ G A b y' ω' := by
  unfold OutsideOK
  rw [isClosed_congr (P := fstArm A ω) (P' := fstArm A ω') (fun i hi => fstArm_congr (hω i hi))
    (fun i hi => sndArm_congr (hy i hi) (hω i hi)) fun i => rfl]

theorem base_congr : base X σ G A b y ω = base X σ G A b y' ω' := by
  unfold base
  rw [outWeight_congr (fun i hi => fstArm_congr (hω i hi)) hy,
    outWeight_congr (w := sndArm y ω) (fun i hi => sndArm_congr (hy i hi) (hω i hi)) fun _ _ => rfl]

omit hω in
theorem law_congr (hT : ∀ i ∈ T, y i = y' i) : law X G T A b y ω = law X G T A b y' ω := by
  funext i z
  have h1 : (∀ i' ∈ T, X.r₀ < torusNorm X.L (z - y i')) ↔ ∀ i' ∈ T, X.r₀ < torusNorm X.L (z - y' i') :=
    forall₂_congr fun i' hi' => by rw [hT i' hi']
  unfold law
  classical
  exact if_congr (and_congr (tested_congr hy (fun _ _ => rfl) i z) h1)
    (by rw [armPair_congr hy (fun _ _ => rfl) i z]) rfl

omit hω in
theorem weight_congr {U : Weights n j} {q : ℝ}
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) {S₁ S₂ : Finset (Fin n)}
    (hT : ∀ i ∈ S₁ ∪ S₂, y i = y' i) :
    weight X U σ G S₁ S₂ A b y ω = weight X U σ G S₁ S₂ A b y' ω := by
  have h1 : (∀ i ∈ S₁ ∪ S₂, Tested X G A b y ω i (y i)) ↔
      ∀ i ∈ S₁ ∪ S₂, Tested X G A b y' ω i (y' i) :=
    forall₂_congr fun i hi => by rw [hT i hi, tested_congr hy (fun _ _ => rfl)]
  have h2 : Sep X.L X.r₀ y (S₁ ∪ S₂) ↔ Sep X.L X.r₀ y' (S₁ ∪ S₂) :=
    forall₂_congr fun i hi => forall₂_congr fun i' hi' => by rw [hT i hi, hT i' hi']
  have h3 : ∏ i ∈ S₁ ∪ S₂, armPair X G A b y ω i (y i) = ∏ i ∈ S₁ ∪ S₂, armPair X G A b y' ω i (y' i) :=
    Finset.prod_congr rfl fun i hi => by rw [hT i hi, armPair_congr hy (fun _ _ => rfl)]
  have h4 : U S₁ (fstArm A ω) A y = U S₁ (fstArm A ω) A y' :=
    hU.dep S₁ _ _ _ _ _ _ (fun _ _ => rfl) fun i hi => ⟨rfl, hT i (Finset.mem_union_left _ hi)⟩
  have h5 : U S₂ (sndArm y ω) y b = U S₂ (sndArm y' ω) y' b :=
    hU.dep S₂ _ _ _ _ _ _ (fun i hi => sndArm_congr (hy i hi) rfl)
      fun i hi => ⟨hT i (Finset.mem_union_right _ hi), rfl⟩
  unfold weight
  classical
  exact if_congr (and_congr (outsideOK_congr hy fun _ _ => rfl) (and_congr h1 h2))
    (by rw [h3, h4, h5, base_congr hy fun _ _ => rfl]) rfl

omit hω in
theorem flag_congr [NeZero X.N] (hT : ∀ i ∈ T, y i = y' i) :
    flag X G T A b y ω = flag X G T A b y' ω := by
  unfold flag suppliers Supplied
  rw [law_congr hy hT]

end Congr

/-! ### Measurability -/

section Measurability

variable {X} {γ : Type*} [MeasurableSpace γ] {A b y : γ → Fin n → Plane} {ω : γ → Inner (Fin n) j}
  {z : γ → Plane}

theorem measurable_fstArm (hA : Measurable A) (hω : Measurable ω) :
    Measurable fun x => fstArm (A x) (ω x) :=
  (Cut.measurable_consPath j).comp (hA.prodMk (by fun_prop : Measurable fun x i => (ω x i).1))

theorem measurable_sndArm (hy : Measurable y) (hω : Measurable ω) :
    Measurable fun x => sndArm (y x) (ω x) :=
  (Cut.measurable_consPath j).comp (hy.prodMk (by fun_prop : Measurable fun x i => (ω x i).2))

theorem measurable_card_filter {ι : Type*} (σ : Finset ι) {p : ι → γ → Prop}
    [∀ x, DecidablePred fun i => p i x] (hp : ∀ i, MeasurableSet {x | p i x}) :
    Measurable fun x => (σ.filter fun i => p i x).card := by
  simp_rw [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hp i) measurable_const measurable_const

theorem measurableSet_far (L r : ℝ) {f g : γ → Plane} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | r < torusNorm L (f x - g x)} :=
  measurableSet_lt measurable_const ((Unfold.measurable_torusNorm L).comp (hf.sub hg))

theorem measurableSet_near (L r : ℝ) {f g : γ → Plane} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | torusNorm L (f x - g x) ≤ r} :=
  measurableSet_le ((Unfold.measurable_torusNorm L).comp (hf.sub hg)) measurable_const

theorem measurableSet_imp {p : Prop} {q : γ → Prop} (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p → q x} := by
  by_cases hp : p
  · simpa [hp] using hq
  · simp [hp]

theorem measurableSet_isCapped (L s : ℝ) (K : ℕ) (hA : Measurable A) (hb : Measurable b)
    (σ : Finset (Fin n)) (i : Fin n) : MeasurableSet {x | IsCapped L s K (A x) (b x) σ i} := by
  classical
  unfold IsCapped
  refine MeasurableSet.inter ?_ ?_
  · exact measurable_card_filter σ (fun i' => measurableSet_near L _
      (measurable_pi_iff.1 hA i) (measurable_pi_iff.1 hA i')) (measurableSet_Iic (a := K))
  · exact measurable_card_filter σ (fun i' => measurableSet_near L _
      (measurable_pi_iff.1 hb i) (measurable_pi_iff.1 hb i')) (measurableSet_Iic (a := K))

theorem measurableSet_anchorOK (L s r₀ : ℝ) (K : ℕ) (hA : Measurable A) (hb : Measurable b)
    (σ : Finset (Fin n)) (i : Fin n) : MeasurableSet {x | AnchorOK L s r₀ K (A x) (b x) σ i} :=
  (measurableSet_isCapped L s K hA hb σ i).inter (measurableSet_forall_fin fun i' => measurableSet_imp
    ((measurableSet_far L r₀ (measurable_pi_iff.1 hA i) (measurable_pi_iff.1 hA i')).inter
      (measurableSet_far L r₀ (measurable_pi_iff.1 hb i) (measurable_pi_iff.1 hb i'))))

theorem measurableSet_sep (L r₀ : ℝ) (hy : Measurable y) (G : Finset (Fin n)) :
    MeasurableSet {x | Sep L r₀ (y x) G} :=
  measurableSet_forall_mem G fun i => measurableSet_forall_mem G fun i' => measurableSet_imp
    (measurableSet_far L r₀ (measurable_pi_iff.1 hy i) (measurable_pi_iff.1 hy i'))

theorem measurableSet_legal {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ)
    {P Q : γ → Fin n → Fin (j + 1) → Plane} (hP : Measurable P) (hQ : Measurable Q)
    (hb : Measurable b) (σ O : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {x | Legal v L h m s r₀ K (P x) (Q x) (b x) σ O i} := by
  have h1 : {x | Legal v L h m s r₀ K (P x) (Q x) (b x) σ O i} =
      {x | AnchorOK L s r₀ K (fun i => P x i 0) (b x) σ i} ∩
        (({x | Confined (10 * s) (P x i)} ∩ {x | Confined (10 * s) (Q x i)}) ∩
          {x | PassesTests v L h m s r₀ (P x) (Q x) (b x) O i (Q x i 0)}) := by
    ext x
    exact ⟨fun H => ⟨H.1, H.2, H.3⟩, fun H => ⟨H.1, H.2.1, H.2.2⟩⟩
  rw [h1]
  exact (measurableSet_anchorOK L s r₀ K (by fun_prop) hb σ i).inter
    (((measurableSet_confined _ (by fun_prop)).inter (measurableSet_confined _ (by fun_prop))).inter
      (measurableSet_passesTests hv L h m s r₀ hP hQ hb O i (by fun_prop)))

theorem measurableSet_isGood {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ)
    {P Q : γ → Fin n → Fin (j + 1) → Plane} (hP : Measurable P) (hQ : Measurable Q)
    (hb : Measurable b) (σ G : Finset (Fin n)) :
    MeasurableSet {x | IsGood v L h m s r₀ K (P x) (Q x) (b x) σ G} := by
  have h1 : {x | IsGood v L h m s r₀ K (P x) (Q x) (b x) σ G} = {_x | G ⊆ σ} ∩
      ({x | ∀ i ∈ G, Legal v L h m s r₀ K (P x) (Q x) (b x) σ Gᶜ i} ∩
        {x | Sep L r₀ (fun i => Q x i 0) G}) := by
    ext x
    exact ⟨fun H => ⟨H.1, H.2, H.3⟩, fun H => ⟨H.1, H.2.1, H.2.2⟩⟩
  rw [h1]
  exact (MeasurableSet.const _).inter
    ((measurableSet_forall_mem G fun i => measurableSet_legal hv L h m s r₀ K hP hQ hb σ Gᶜ i).inter
      (measurableSet_sep L r₀ (by fun_prop) G))

theorem measurableSet_isClosed {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ)
    {P Q : γ → Fin n → Fin (j + 1) → Plane} (hP : Measurable P) (hQ : Measurable Q)
    (hb : Measurable b) (σ G : Finset (Fin n)) :
    MeasurableSet {x | IsClosed v L h m s r₀ K (P x) (Q x) (b x) σ G} := by
  refine measurableSet_forall_fin fun E => MeasurableSet.compl ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_forall_mem E fun i => measurableSet_legal hv L h m s r₀ K hP hQ hb σ _ i).inter
      (measurableSet_sep L r₀ (by fun_prop) E)))

variable (hv : Measurable X.v) (hA : Measurable A) (hb : Measurable b) (hy : Measurable y)
  (hω : Measurable ω)

include hv hA hb hy hω

theorem measurableSet_tested (hz : Measurable z) (G : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {x | Tested X G (A x) (b x) (y x) (ω x) i (z x)} :=
  measurableSet_passesTests hv _ _ _ _ _ (measurable_fstArm hA hω) (measurable_sndArm hy hω) hb Gᶜ i hz

theorem measurable_armPair (hz : Measurable z) (G : Finset (Fin n)) (i : Fin n) :
    Measurable fun x => armPair X G (A x) (b x) (y x) (ω x) i (z x) :=
  (measurable_armKernel hv _ _ _ _ _ (measurable_fstArm hA hω) (measurable_pi_iff.1 hA i) hz).mul
    (measurable_armKernel hv _ _ _ _ _ (measurable_sndArm hy hω) hz (measurable_pi_iff.1 hb i))

theorem measurableSet_outsideOK (σ G : Finset (Fin n)) :
    MeasurableSet {x | OutsideOK X σ G (A x) (b x) (y x) (ω x)} :=
  (MeasurableSet.const _).inter ((measurableSet_forall_mem G fun i =>
    measurableSet_anchorOK _ _ _ _ hA hb σ i).inter
      (measurableSet_isClosed hv _ _ _ _ _ _ (measurable_fstArm hA hω) (measurable_sndArm hy hω) hb σ G))

theorem measurable_base (σ G : Finset (Fin n)) :
    Measurable fun x => base X σ G (A x) (b x) (y x) (ω x) :=
  ((measurable_outWeight hv _ _ _ G (measurable_fstArm hA hω) hy).mul
    (measurable_outWeight hv _ _ _ G (measurable_sndArm hy hω) hb)).const_mul _

theorem measurable_law (hz : Measurable z) (G T : Finset (Fin n)) (i : Fin n) :
    Measurable fun x => law X G T (A x) (b x) (y x) (ω x) i (z x) := by
  classical
  unfold law
  exact Measurable.ite ((measurableSet_tested hv hA hb hy hω hz G i).inter
    (measurableSet_forall_mem T fun i' => measurableSet_far _ _ hz (measurable_pi_iff.1 hy i')))
    ((measurable_armPair hv hA hb hy hω hz G i).const_mul _) measurable_const

theorem measurable_weight {U : Weights n j} {q : ℝ} {G : Finset (Fin n)}
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (σ S₁ S₂ : Finset (Fin n)) :
    Measurable fun x => weight X U σ G S₁ S₂ (A x) (b x) (y x) (ω x) := by
  classical
  unfold weight
  refine Measurable.ite ((measurableSet_outsideOK hv hA hb hy hω σ G).inter
    ((measurableSet_forall_mem _ fun i => measurableSet_tested hv hA hb hy hω
      (measurable_pi_iff.1 hy i) G i).inter (measurableSet_sep _ _ hy _))) ?_ measurable_const
  refine (((measurable_base hv hA hb hy hω σ G).mul (Finset.measurable_fun_prod _ fun i _ =>
    measurable_armPair hv hA hb hy hω (measurable_pi_iff.1 hy i) G i)).mul_const _).mul ?_
  exact ((hU.measurable S₁).comp ((measurable_fstArm hA hω).prodMk (hA.prodMk hy))).mul
    ((hU.measurable S₂).comp ((measurable_sndArm hy hω).prodMk (hy.prodMk hb)))

omit hv hA hb hy hω in
theorem measurableSet_planeBox (s : ℝ) (k : Fin 2 → ℤ) :
    MeasurableSet {p : Plane × Plane | p.2 ∈ planeBox s (squareOf s p.1 + k)} := by
  have h1 : ∀ l : Fin 2, Measurable fun p : Plane × Plane => ((squareOf s p.1 + k) l : ℝ) := by
    intro l
    have h2 : Measurable fun p : Plane × Plane => ⌊p.1 l / s⌋ + k l :=
      (Int.measurable_floor.comp (by fun_prop)).add_const _
    exact (measurable_from_top (f := fun a : ℤ => (a : ℝ))).comp h2
  refine measurableSet_forall_fin fun l => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le ((h1 l).const_mul s) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (((h1 l).add_const 1).const_mul s)

omit hv hA hb hy hω in
/-- A lower bound for the volume of a part of a square. -/
theorem measurableSet_squares (s : ℝ) (a : ℝ≥0∞) {f : γ → Plane} (hf : Measurable f)
    {p : γ → Plane → Prop} (hp : MeasurableSet {q : γ × Plane | p q.1 q.2}) :
    MeasurableSet {x | ∀ (d : Dir) (c : Bool),
      a ≤ volume {z | z ∈ planeBox s (squareOf s (f x) + cellStep d c) ∧ p x z}} := by
  refine measurableSet_forall_fin fun d => measurableSet_forall_fin fun c =>
    measurableSet_le measurable_const ?_
  have h1 : MeasurableSet {q : γ × Plane | q.2 ∈ planeBox s (squareOf s (f q.1) + cellStep d c) ∧
      p q.1 q.2} :=
    ((measurableSet_planeBox s (cellStep d c)).preimage
      ((hf.comp measurable_fst).prodMk measurable_snd)).inter hp
  exact measurable_measure_prodMk_left h1

theorem measurableSet_supplied (G T : Finset (Fin n)) (i : Fin n) :
    MeasurableSet {x | Supplied X G T (A x) (b x) (y x) (ω x) i} := by
  refine measurableSet_squares X.s _ (measurable_pi_iff.1 hA i)
    (p := fun x z => ENNReal.ofReal (X.lam / X.s ^ 2) ≤ law X G T (A x) (b x) (y x) (ω x) i z) ?_
  exact measurableSet_le measurable_const (measurable_law hv (hA.comp measurable_fst)
    (hb.comp measurable_fst) (hy.comp measurable_fst) (hω.comp measurable_fst) measurable_snd G T i)

omit hv hA hb hy hω in
theorem measurableSet_square (s : ℝ) (N : ℕ) (x : Vertex N) {f : γ → Plane} (hf : Measurable f) :
    MeasurableSet {p | (fun l => (squareOf s (f p) l : ZMod N)) = vertexBox x} := by
  have h1 : Measurable fun p => squareOf s (f p) :=
    measurable_pi_iff.2 fun l => Int.measurable_floor.comp (by fun_prop)
  exact h1 (MeasurableSet.of_discrete
    (s := {a : Fin 2 → ℤ | (fun l => (a l : ZMod N)) = vertexBox x}))

theorem measurableSet_flag [NeZero X.N] (G T : Finset (Fin n)) (F : Finset (Vertex X.N)) :
    MeasurableSet {x | flag X G T (A x) (b x) (y x) (ω x) = F} := by
  classical
  have h1 : {x | flag X G T (A x) (b x) (y x) (ω x) = F} = {p | ∀ x : Vertex X.N,
      (suppliers X G T (A p) (b p) (y p) (ω p) x).card ∈ {k | k < 2 * X.M₁ ↔ x ∈ F}} := by
    ext p
    simp [flag, Finset.ext_iff]
  rw [h1]
  refine measurableSet_forall_fin fun x => ?_
  unfold suppliers
  have h2 := measurable_card_filter (G \ T)
    (p := fun i p => (fun l => (squareOf X.s (A p i) l : ZMod X.N)) = vertexBox x ∧
      Supplied X G T (A p) (b p) (y p) (ω p) i) fun i => (measurableSet_square X.s X.N x
        (measurable_pi_iff.1 hA i)).inter (measurableSet_supplied hv hA hb hy hω G T i)
  exact h2 (MeasurableSet.of_discrete (s := {k : ℕ | k < 2 * X.M₁ ↔ x ∈ F}))

end Measurability

end BoseGas2D.Gas.Survive
