module

public import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceSingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingularDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Category
public import StableAdams.Topology.Category.CGWH.MapsIntoCoproduct
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The k-native May Γ-space of continuous fixed-smash action data, graded over `𝒩`, and its grading fibers

For continuous fixed-smash action data `P` (no separation, HEP, unit or inversion hypothesis), the special
singular-nerve May Γ-space `maySingGamma P.toKPermCat` is graded by the singleton ranks
`rank(a)_t = grade(a_{0,t})` of its vertex objects:

* `gRank` (generic): a continuous, arrow-invariant, discrete-valued invariant is constant on singular simplices;
* `rank_reindex`: `rank(d^𝒜 a) = d_* rank(a)` (`grade a_T = μ_{rank a}(T)` by `gradeI_iff`, and
  `mu_pullback`);
* **`mayGradedK P : GradedGamma`**, so `B_sing 𝒜 → 𝒩`;
* the forward coherent-family topology of `FwdOb P I` and the May object topology agree on maps out of
  compactly generated spaces (`toFwdOb_continuous`, `ofFwdOb_continuous`, `toFwdMor_continuous`,
  `ofFwdMor_continuous`);
* **`fiberIso P I : (mayGradedK P).fiber n I ≅ ForwardMay.fullSing P I`**, the grade-`I` fiber is the forward
  model's singular diagonal `diag Sing N 𝓜_I(𝐧)`, with `fiberIso_act`, `fiberIso_inv_act` (compatibility with every
  pointed map, `d^𝒜` against `reindexK`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

/-- Continuity can be tested after lifting the domain to any universe. -/
theorem continuous_of_ulift {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    (h : Continuous fun x : ULift.{u} X => g x.down) : Continuous g :=
  h.comp (Homeomorph.ulift.{u} (X := X)).symm.continuous

theorem firstCountableTopology_ulift_stdSimplex (k : ℕ) :
    FirstCountableTopology (ULift.{u} (Convexity.StdSimplex ℝ (Fin (k + 1)))) :=
  ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).comp
    Homeomorph.ulift.isEmbedding).firstCountableTopology

/-! ### Fibres of sigma types -/

section Fib

variable {ι : Type} {Y : ι → Type u}

theorem fib_congr {p q : Σ i, Y i} (hpq : p = q) {i : ι} (hp : p.1 = i) (hq : q.1 = i) :
    Sigma.fib p hp = Sigma.fib q hq := by subst hpq; rfl

theorem continuous_fib [TopologicalSpace ι] [∀ i, TopologicalSpace (Y i)] {Z : Type*}
    [TopologicalSpace Z] {F : Z → Σ i, Y i} (hF : Continuous F) {i : ι} (h : ∀ z, (F z).1 = i) :
    Continuous fun z => Sigma.fib (F z) (h z) := by
  rw [Topology.IsEmbedding.sigmaMk.continuous_iff]
  exact hF.congr fun z => Sigma.eq_mk_fib _ _

end Fib

section Generic

variable {C D : KArrowCat.{u}} {R R' : Type} [TopologicalSpace R] [DiscreteTopology R] (ρ : C.Ob → R)

/-- A singular simplex of `B_sing C` as a continuous map from the standard simplex. -/
def gsx {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) :
    C(stdSimplex ℝ (Fin (K.unop.len + 1)), C.internalNerve.obj K) :=
  TopCat.toSSetObjEquivSet (C.internalNerve.obj K) K σ

/-- The string of a point of a singular simplex. -/
abbrev gsxAt {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) (w : stdSimplex ℝ (Fin (K.unop.len + 1))) :
    C.Level K.unop.len := gsx σ w

/-- The invariant of a simplex, at an arbitrary point and its first vertex. -/
def gRank {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) : R := ρ ((gsxAt σ (Classical.arbitrary _)).obj 0)

variable {ρ}

theorem gRank_string (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m)) {k : ℕ} (F : C.Level k) (j : Fin (k + 1)) :
    ρ (F.obj j) = ρ (F.obj 0) := by
  let f := ((F.map (homOfLE (Fin.zero_le j)) : _ ⟶ _) : ArrowCat.Hom _ _ _)
  exact (congrArg ρ f.tgt_eq).symm.trans ((harr f.val).symm.trans (congrArg ρ f.src_eq))

theorem gRank_simplex (hρ : Continuous ρ) (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m)) {K : SimplexCategoryᵒᵖ}
    (σ : C.singNerve.obj K) (w : stdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    ρ ((gsxAt σ w).obj j) = gRank ρ σ := by
  refine (gRank_string harr (gsxAt σ w) j).trans ?_
  exact PreconnectedSpace.constant (α := stdSimplex ℝ (Fin (K.unop.len + 1))) inferInstance
    (f := fun w => ρ ((gsxAt σ w).obj 0)) (hρ.comp ((KArrowCat.continuous_obj (A := C) 0).comp (gsx σ).continuous))

theorem gRank_map (hρ : Continuous ρ) (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m)) {K L : SimplexCategoryᵒᵖ}
    (θ : K ⟶ L) (σ : C.singNerve.obj K) : gRank ρ (C.singNerve.map θ σ) = gRank ρ σ := by
  obtain ⟨w', j, h⟩ : ∃ w' j, (gsxAt (C.singNerve.map θ σ) (Classical.arbitrary _)).obj 0 = (gsxAt σ w').obj j :=
    ⟨stdSimplex.map θ.unop (Classical.arbitrary _), _, congrArg (fun F : C.Level L.unop.len => F.obj 0)
      (TopCat.toSSetObjEquivSet_naturality_apply (X := C.internalNerve.obj L) θ.unop
        ((TopCat.toSSet.map (C.internalNerve.map θ)).app K σ) (Classical.arbitrary _))⟩
  exact (congrArg ρ h).trans (gRank_simplex hρ harr σ w' j)

theorem gRank_singNerveMap (hρ : Continuous ρ) (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m))
    (Φ : KArrowFunctor C D) (ρ' : D.Ob → R') (f : R → R') (hΦ : ∀ a, ρ' (Φ.obMap a) = f (ρ a))
    {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) : gRank ρ' (Φ.singNerveMap.app K σ) = f (gRank ρ σ) := by
  obtain ⟨w, h⟩ : ∃ w, (gsxAt (Φ.singNerveMap.app K σ) (Classical.arbitrary _)).obj 0 = Φ.obMap ((gsxAt σ w).obj 0) :=
    ⟨_, rfl⟩
  rw [gRank, h, hΦ, gRank_simplex hρ harr σ w 0]

end Generic

/-! ### Ranks of May objects -/

variable (P : FixedSmashData.{u})

/-- The May category `𝒜(𝐧)` of `P`, as an internal category in k-spaces. -/
abbrev mayCatAt (n : ℕ) : KArrowCat.{u} := mayK P.toKPermCat (Fin (n + 1)) 0

/-- The singleton rank of a May object. -/
def rank (n : ℕ) (a : KMayTop P.toKPermCat (Fin (n + 1)) 0) : {t : Fin (n + 1) // t ≠ 0} → ℕ :=
  fun t => P.grade ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single t))

variable {P} in
lemma continuous_rank {n : ℕ} : Continuous (rank P n) :=
  continuous_pi fun t => (continuous_sigma_iff.2 fun _ => continuous_const :
      Continuous (Sigma.fst : (Σ i, P.V i) → ℕ)).comp
    (P.obEquiv.continuous.comp (continuous_ob (P := P.toKPermCat) (single t)))

theorem grade_src_eq_tgt (m : P.Mor) : P.grade (P.src m) = P.grade (P.tgt m) :=
  (congrArg Sigma.fst (P.src_eq m)).trans (congrArg Sigma.fst (P.tgt_eq m)).symm

theorem rank_src_tgt {n : ℕ} (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    rank P n (show KMayTop P.toKPermCat _ _ from f.src) = rank P n (show KMayTop P.toKPermCat _ _ from f.tgt) := by
  funext t
  change P.grade (f.src.ob (single t)) = P.grade (f.tgt.ob (single t))
  rw [← MayArr.src_cv, ← MayArr.tgt_cv]
  exact grade_src_eq_tgt P _

theorem rank_arr (n : ℕ) (m : (mayCatAt P n).Mor) :
    rank P n ((mayCatAt P n).src m) = rank P n ((mayCatAt P n).tgt m) :=
  rank_src_tgt P (show MayArr P.toPermCat (Fin (n + 1)) 0 from m)

/-- The rank of a singular simplex of `B_sing 𝒜(𝐧)`. -/
def simplexRank {n : ℕ} {K : SimplexCategoryᵒᵖ} (σ : (mayCatAt P n).singNerve.obj K) :
    {t : Fin (n + 1) // t ≠ 0} → ℕ :=
  gRank (C := mayCatAt P n) (rank P n) σ

/-- The rank as a grade vector. -/
def objGrade {n : ℕ} (r : {t : Fin (n + 1) // t ≠ 0} → ℕ) : Vec n := extGrade r

theorem extGrade_push {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (J : NatGrade (Fin (m + 1)) 0) :
    objGrade (fun s : {t : Fin (n + 1) // t ≠ 0} => NatGrade.push d.toFun 0 J s.1) =
      MonoidGamma.push d (show Vec m from J) := by
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · subst ht
    simp [objGrade, extGrade, MonoidGamma.push]
  · simp only [objGrade, extGrade, ht, dite_false]
    rw [NatGrade.push_apply_of_ne _ _ ht]
    simp [MonoidGamma.push, ht]

/-- **A May object of singleton rank `r` has grade `μ_r(T)` at every pointed subset.** -/
theorem gradeI_of_rank {n : ℕ} (r : {t : Fin (n + 1) // t ≠ 0} → ℕ)
    (a : MayObj P.toPermCat (Fin (n + 1)) 0) (ha : ∀ t, P.grade (a.ob (single t)) = r t) :
    GradeI P (extGrade r) a :=
  (gradeI_iff a).2 fun t => (ha t).trans (extGrade_coe r t).symm

/-- **Ranks of reindexed objects are pushed forward**: `rank(d^𝒜 a) = d_* rank(a)`. -/
theorem rank_reindex {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1)) (a : KMayTop P.toKPermCat (Fin (m + 1)) 0) :
    rank P n (show KMayTop P.toKPermCat (Fin (n + 1)) 0 from
      MayObj.reindexObj d 0 (show MayObj P.toPermCat (Fin (m + 1)) 0 from a)) =
      fun s => NatGrade.push d 0 (extGrade (rank P m a)) s.1 := by
  funext s
  change P.grade ((show MayObj P.toPermCat (Fin (m + 1)) 0 from a).ob (pullback d 0 (single s))) = _
  rw [gradeI_of_rank P (rank P m a) _ (fun _ => rfl) (pullback d 0 (single s)), mu_pullback d 0 _ (single s)]
  exact mu_single' (I := NatGrade.push d 0 (extGrade (rank P m a))) s

/-- **The k-native May Γ-space of `P`, graded over `𝒩` by the singleton ranks.** -/
def mayGradedK : GradedGamma.{u} where
  E := maySingGamma P.toKPermCat
  grade n K σ := objGrade (simplexRank P (n := n) σ)
  grade_map n K L θ σ := congrArg objGrade
    (gRank_map (C := mayCatAt P n) (continuous_rank (P := P) (n := n)) (rank_arr P n) θ σ)
  grade_act {m n} d K σ := by
    change objGrade (gRank (C := mayCatAt P n) (rank P n)
      ((mayMapAt P.toKPermCat d).singNerveMap.app K σ)) = _
    exact (congrArg objGrade (gRank_singNerveMap (C := mayCatAt P m) (D := mayCatAt P n)
      (continuous_rank (P := P) (n := m)) (rank_arr P m) _ (rank P n)
      (fun r s => NatGrade.push d.toFun 0 (extGrade r) s.1)
      (fun a => rank_reindex P d.toFun a) σ)).trans (extGrade_push d _)

/-! ### The forward topology versus the May object topology, in grade `I` -/

section Compare

variable {P}

theorem ptAt_eq_fib (a : P.Ob) {k : ℕ} (e : P.grade a = k) :
    P.ptAt a e = Sigma.fib (P.obEquiv a) e := rfl

/-- A pair read into a k-product, continuously. -/
theorem continuous_toKSpace_pair {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : T → X} {g : T → Y} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => (show StableAdams.SectionedFibrationClassification.KSpace (X × Y) from (f t, g t)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (X × Y) _).1 (hf.prodMk hg)

theorem labelAt_eq_fib (m : P.Mor) {k : ℕ} (e : P.morGrade m = k) :
    P.labelAt m e = (show P.V k × P.M k from Sigma.fib (P.morEquiv m) e).2 := by
  obtain ⟨i, x, g, hm⟩ := P.exists_coords m
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e
  subst hi
  rw [P.labelAt_eq m hm, fib_congr hm e rfl]
  rfl

/-- **Labels read in a fixed grade are continuous.** -/
theorem continuous_labelAt {T : Type u} [TopologicalSpace T] {m : T → P.Mor} (hm : Continuous m) {k : ℕ}
    (e : ∀ t, P.morGrade (m t) = k) : Continuous fun t => P.labelAt (m t) (e t) := by
  simp only [labelAt_eq_fib]
  exact (continuous_snd.comp continuous_kspace_val).comp
    (continuous_fib (P.morEquiv.continuous.comp hm) e)

/-- **Points read in a fixed grade are continuous.** -/
theorem continuous_ptAt {T : Type u} [TopologicalSpace T] {a : T → P.Ob} (ha : Continuous a) {k : ℕ}
    (e : ∀ t, P.grade (a t) = k) : Continuous fun t => P.ptAt (a t) (e t) :=
  continuous_fib (P.obEquiv.continuous.comp ha) e

/-- An arrow is its source point and label, read in its grade. -/
theorem morEquiv_eq_coords (m : P.Mor) {k : ℕ} (e : P.morGrade m = k)
    (es : P.grade (P.src m) = k) :
    P.morEquiv m = ⟨k, show StableAdams.SectionedFibrationClassification.KSpace (P.V k × P.M k) from
      (P.ptAt (P.src m) es, P.labelAt m e)⟩ := by
  obtain ⟨i, x, g, hm⟩ := P.exists_coords m
  have hi : i = k := (congrArg Sigma.fst hm).symm.trans e
  subst hi
  rw [P.labelAt_eq m hm]
  have hs := P.obEquiv_src' m hm
  have hx : P.ptAt (P.src m) es = x :=
    (ptAt_eq_fib _ es).trans (fib_congr hs es rfl)
  rw [hm, hx]

theorem ptAt_congr' {x y : P.Ob} (h : x = y) {k : ℕ} (e : P.grade x = k)
    (e' : P.grade y = k) : P.ptAt x e = P.ptAt y e' := by
  subst h; rfl

variable {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

/-! ### Objects -/

/-- **Grade-`I` May objects to the forward model, continuously.** -/
theorem toFwdOb_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g : T → KMayTop P.toKPermCat A a₀} (hg : Continuous g) (h : ∀ t, GradeI P I (g t)) :
    Continuous fun t => (⟨g t, h t⟩ : FwdOb P I) := by
  refine continuous_to_fwdOb ((continuous_pi fun S => ?_).prodMk (continuous_pi fun p => ?_))
  · exact continuous_ptAt ((continuous_ob S).comp hg) (fun t => h t S)
  · exact continuous_labelAt ((continuous_cmpVal p.1.1 p.1.2 p.2).comp hg) _

/-- The subset object read from the forward coordinates. -/
theorem ob_eq_symm (a : FwdOb P I) (S : RigidSubset A a₀) :
    a.1.ob S = P.obEquiv.symm ⟨mu I S, (fwdRec a).1 S⟩ := by
  apply P.obEquiv.injective
  rw [Homeomorph.apply_symm_apply]
  exact Sigma.eq_mk_fib _ (a.2 S)

theorem continuous_ob_fwd {T : Type u} [TopologicalSpace T] {b : T → FwdOb P I} (hb : Continuous b)
    (S : RigidSubset A a₀) : Continuous fun t => (b t).1.ob S := by
  simp only [ob_eq_symm]
  exact P.obEquiv.symm.continuous.comp (continuous_sigmaMk.comp
    ((continuous_apply S).comp (continuous_fst.comp (continuous_fwdRec.comp hb))))

/-- **Forward objects to May objects, continuously.** -/
theorem ofFwdOb_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {b : T → FwdOb P I} (hb : Continuous b) :
    Continuous fun t => (show KMayTop P.toKPermCat A a₀ from (b t).1) := by
  refine continuous_toMayTop _ (fun S => continuous_ob_fwd hb S) (fun S S' hSS' => ?_)
  have e : ∀ t, (b t).1.cmpVal S S' hSS' = P.morEquiv.symm ⟨mu I (S ⊔ S'), show StableAdams.SectionedFibrationClassification.KSpace (P.V _ × P.M _) from
      ((fwdRec (b t)).1 (S ⊔ S'), cmpLabel (b t) ⟨(S, S'), hSS'⟩)⟩ := fun t => by
    apply P.morEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    have es : P.grade (P.src ((b t).1.cmpVal S S' hSS')) = mu I (S ⊔ S') := by
      rw [MayObj.src_cmpVal]; exact (b t).2 _
    refine (morEquiv_eq_coords _ (cmp_grade (b t) ⟨(S, S'), hSS'⟩) es).trans ?_
    congr 2
    exact Prod.ext (ptAt_congr' (MayObj.src_cmpVal (a := (b t).1) S S' hSS') _ _) rfl
  refine (continuous_congr e).mpr ?_
  exact P.morEquiv.symm.continuous.comp (continuous_sigmaMk.comp (continuous_toKSpace_pair
    ((continuous_apply (S ⊔ S')).comp (continuous_fst.comp (continuous_fwdRec.comp hb)))
    ((continuous_cmpLabel ⟨(S, S'), hSS'⟩).comp hb)))

/-! ### Total arrows -/

/-- **Grade-`I` total arrows to the forward model, continuously.** -/
theorem toFwdMor_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g : T → KMayArrTop P.toKPermCat A a₀} (hg : Continuous g)
    (hs : ∀ t, GradeI P I (show MayArr P.toPermCat A a₀ from g t).src)
    (ht : ∀ t, GradeI P I (show MayArr P.toPermCat A a₀ from g t).tgt) :
    Continuous fun t => (⟨g t, hs t, ht t⟩ : FwdMor P I) := by
  refine continuous_to_fwdMor ((toFwdOb_continuous (continuous_arrSrc.comp hg) hs).prodMk
    ((toFwdOb_continuous (continuous_arrTgt.comp hg) ht).prodMk (continuous_pi fun S => ?_)))
  exact continuous_labelAt ((continuous_cv S).comp hg) _

/-- **Forward total arrows to May total arrows, continuously.** -/
theorem ofFwdMor_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {b : T → FwdMor P I} (hb : Continuous b) :
    Continuous fun t => (show KMayArrTop P.toKPermCat A a₀ from (b t).1) := by
  refine continuous_toMayArrTop _ (ofFwdOb_continuous (continuous_srcOb.comp hb))
    (ofFwdOb_continuous (continuous_tgtOb.comp hb)) fun S => ?_
  have e : ∀ t, (b t).1.cv S = P.morEquiv.symm ⟨mu I S, show StableAdams.SectionedFibrationClassification.KSpace (P.V _ × P.M _) from
      ((fwdRec (b t).srcOb).1 S, (b t).compLabel S)⟩ := fun t => by
    apply P.morEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    have es : P.grade (P.src ((b t).1.cv S)) = mu I S := by
      rw [MayArr.src_cv]; exact (b t).2.1 S
    refine (morEquiv_eq_coords _ ((b t).comp_grade S) es).trans ?_
    congr 2
    exact Prod.ext (ptAt_congr' (MayArr.src_cv (b t).1 S) _ _) rfl
  refine (continuous_congr e).mpr ?_
  exact P.morEquiv.symm.continuous.comp (continuous_sigmaMk.comp (continuous_toKSpace_pair
    ((continuous_apply S).comp (continuous_fst.comp (continuous_fwdRec.comp (continuous_srcOb.comp hb))))
    ((continuous_compLabel S).comp hb)))


end Compare

/-! ### Grading fibers -/

section FiberIso

variable {P} {n : ℕ} (I : Vec n)

/-- A grade vector as a forward grade (the same subtype). -/
abbrev toNG {n : ℕ} (I : Vec n) : NatGrade (Fin (n + 1)) 0 := I

instance instTopLevelMay (k : ℕ) : TopologicalSpace ((mayCatAt P n).Level k) :=
  KArrowCat.instTopologicalSpaceLevel _ k


theorem gradeI_of_grade {a : KMayTop P.toKPermCat (Fin (n + 1)) 0} (h : objGrade (rank P n a) = I) :
    GradeI P (toNG I) a := by
  have := gradeI_of_rank P (rank P n a) a (fun _ => rfl)
  rw [show (extGrade (rank P n a) : NatGrade (Fin (n + 1)) 0) = I from h] at this
  exact this

theorem grade_of_gradeI {a : KMayTop P.toKPermCat (Fin (n + 1)) 0}
    (h : GradeI P (toNG I) a) : objGrade (rank P n a) = I := by
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · subst ht; simp [objGrade, extGrade, I.2]
  · simp only [objGrade, extGrade, ht, dite_false]
    exact (h (single ⟨t, ht⟩)).trans (mu_single' (I := toNG I) ⟨t, ht⟩)

/-! ### Strings -/

variable {I} {k : ℕ}

theorem arr_src_gradeI (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (rank P n (F.obj j)) = I) {i j : Fin (k + 1)}
    (φ : i ⟶ j) : GradeI P (toNG I)
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).src := by
  have e : (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).src =
    F.obj i := ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
  rw [e]; exact gradeI_of_grade I (h i)

theorem arr_tgt_gradeI (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (rank P n (F.obj j)) = I) {i j : Fin (k + 1)}
    (φ : i ⟶ j) : GradeI P (toNG I)
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).tgt := by
  have e : (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).tgt =
    F.obj j := ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq
  rw [e]; exact gradeI_of_grade I (h j)

/-- A string of `𝒜(𝐧)` with rank-`I` vertices, as a string of `𝓜_I(𝐧)` (the same records). -/
def toFwdLevel (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (rank P n (F.obj j)) = I) : (fwdK P (toNG I)).Level k where
  obj j := (⟨F.obj j, gradeI_of_grade I (h j)⟩ : FwdOb P _)
  map φ := ⟨⟨((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val, arr_src_gradeI F h φ,
      arr_tgt_gradeI F h φ⟩,
    Subtype.ext ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    Subtype.ext ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id j := ArrowCat.hom_ext (Subtype.ext
    ((congrArg (fun f : F.obj j ⟶ F.obj j => ((f : ArrowCat.Hom _ _ _).val)) (F.map_id j)).trans rfl))
  map_comp {i _ l} φ ψ := ArrowCat.hom_ext (Subtype.ext
    ((congrArg (fun f : F.obj i ⟶ F.obj l => ((f : ArrowCat.Hom _ _ _).val)) (F.map_comp φ ψ)).trans rfl))

/-- A string of `𝓜_I(𝐧)` as a string of `𝒜(𝐧)` (the same records). -/
def ofFwdLevel (G : (fwdK P (toNG I)).Level k) : (mayCatAt P n).Level k where
  obj j := (G.obj j).1
  map φ := ⟨((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val.1,
    congrArg Subtype.val ((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    congrArg Subtype.val ((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id j := ArrowCat.hom_ext (by rw [G.map_id]; rfl)
  map_comp φ ψ := ArrowCat.hom_ext (by rw [G.map_comp]; rfl)

theorem ofFwdLevel_grade (G : (fwdK P (toNG I)).Level k) (j : Fin (k + 1)) :
    objGrade (rank P n ((ofFwdLevel G).obj j)) = I :=
  grade_of_gradeI I (G.obj j).2

theorem ofFwdLevel_toFwdLevel (F : (mayCatAt P n).Level k) (h : ∀ j, objGrade (rank P n (F.obj j)) = I) :
    ofFwdLevel (toFwdLevel F h) = F :=
  KArrowCat.coords_injective (A := mayCatAt P n) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem toFwdLevel_ofFwdLevel (G : (fwdK P (toNG I)).Level k) :
    toFwdLevel (ofFwdLevel G) (ofFwdLevel_grade G) = G :=
  KBar.KArrowCat.coords_injective (A := fwdK P (toNG I)) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

/-! ### Continuity on singular simplices -/

theorem continuous_toFwdLevel {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g : T → (mayCatAt P n).Level k} (hg : Continuous g) (h : ∀ t j, objGrade (rank P n ((g t).obj j)) = I) :
    Continuous fun t => toFwdLevel (g t) (h t) := by
  rw [KBar.KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact toFwdOb_continuous ((KArrowCat.continuous_obj (A := mayCatAt P n) j).comp hg)
      (fun t => gradeI_of_grade I (h t j))
  · exact toFwdMor_continuous ((KArrowCat.continuous_arr_succ (A := mayCatAt P n) j j.2).comp hg)
      (fun t => arr_src_gradeI (g t) (h t) _) (fun t => arr_tgt_gradeI (g t) (h t) _)

theorem continuous_ofFwdLevel {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {G : T → (fwdK P (toNG I)).Level k} (hG : Continuous G) : Continuous fun t => ofFwdLevel (G t) := by
  rw [KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact ofFwdOb_continuous ((KBar.KArrowCat.continuous_obj (A := fwdK P (toNG I)) j).comp hG)
  · exact ofFwdMor_continuous ((KBar.KArrowCat.continuous_arr_succ (A := fwdK P (toNG I)) j j.2).comp hG)

/-! ### The isomorphism of grading fibers -/

variable (P I) in
/-- The forward model's singular diagonal in grade `I`. -/
abbrev fwdSing : SSet.{u} := ForwardMay.fullSing P (toNG I)

theorem fiber_vertex_grade {K : SimplexCategoryᵒᵖ} (x : ((mayGradedK P).fiber n I).obj K)
    (w : stdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    objGrade (rank P n ((gsxAt (C := mayCatAt P n) x.1 w).obj j)) = I :=
  (congrArg objGrade (gRank_simplex (C := mayCatAt P n) (continuous_rank (P := P) (n := n))
    (rank_arr P n) x.1 w j)).trans x.2

theorem fiber_vertex_grade_toSSetObjEquiv {K : SimplexCategoryᵒᵖ} (x : ((mayGradedK P).fiber n I).obj K)
    (w : Convexity.StdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    objGrade (rank P n ((TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K x.1 w).obj j)) = I :=
  (congrArg (fun F : (mayCatAt P n).Level K.unop.len => objGrade (rank P n (F.obj j)))
    (TopCat.toSSetObjEquiv_apply_eq ((mayCatAt P n).internalNerve.obj K) K x.1 w)).trans (fiber_vertex_grade x _ j)

variable (P I) in
/-- `E_I(𝐧) → diag Sing N 𝓜_I(𝐧)`. -/
def fiberToFwd : (mayGradedK P).fiber n I ⟶ fwdSing P I where
  app K := TypeCat.ofHom fun x => (TopCat.toSSetObjEquiv ((fwdK P (toNG I)).internalNerve.obj K) K).symm
    ⟨fun w => toFwdLevel (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K x.1 w)
        (fun j => fiber_vertex_grade_toSSetObjEquiv x w j),
      have := firstCountableTopology_ulift_stdSimplex.{u} K.unop.len
      continuous_of_ulift (continuous_toFwdLevel
        ((TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K x.1).continuous.comp continuous_uliftDown)
        (fun t j => fiber_vertex_grade_toSSetObjEquiv x t.down j))⟩
  naturality K L θ := by
    ext x
    apply (TopCat.toSSetObjEquiv ((fwdK P (toNG I)).internalNerve.obj L) L).injective
    ext w
    rfl

variable (P I) in
/-- `diag Sing N 𝓜_I(𝐧) → E_I(𝐧)`. -/
def fwdToFiber : fwdSing P I ⟶ (mayGradedK P).fiber n I where
  app K := TypeCat.ofHom fun τ =>
    ⟨(TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K).symm
      ⟨fun w => ofFwdLevel (TopCat.toSSetObjEquiv ((fwdK P (toNG I)).internalNerve.obj K) K τ w),
        have := firstCountableTopology_ulift_stdSimplex.{u} K.unop.len
        continuous_of_ulift (continuous_ofFwdLevel ((TopCat.toSSetObjEquiv _ K τ).continuous.comp continuous_uliftDown))⟩,
      ofFwdLevel_grade _ 0⟩
  naturality K L θ := by
    ext τ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj L) L).injective
    ext w
    rfl

variable (P I) in
/-- **The grade-`I` fiber of the May Γ-space is the forward model's singular diagonal.** -/
def fiberIso : (mayGradedK P).fiber n I ≅ fwdSing P I where
  hom := fiberToFwd P I
  inv := fwdToFiber P I
  hom_inv_id := by
    ext K x
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv ((mayCatAt P n).internalNerve.obj K) K).injective
    ext w
    exact ofFwdLevel_toFwdLevel _ (fun j => fiber_vertex_grade_toSSetObjEquiv x _ j)
  inv_hom_id := by
    ext K τ
    apply (TopCat.toSSetObjEquiv ((fwdK P (toNG I)).internalNerve.obj K) K).injective
    ext w
    exact toFwdLevel_ofFwdLevel _

/-! ### Compatibility with pointed maps -/

/-- **`fiberIso` intertwines `d^𝒜` with the forward reindexing `reindexK`**, for every pointed `d`. -/
theorem fiberIso_act {m n' : ℕ} (d : FinPt.of m ⟶ FinPt.of n') (J : Vec m) :
    (mayGradedK P).fiberAct d J ≫ (fiberIso P (MonoidGamma.push d J)).hom =
      (fiberIso P J).hom ≫ ForwardMay.sdiag.map (reindexK (P := P) d.toFun 0 rfl).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((fwdK P (toNG (MonoidGamma.push d J))).internalNerve.obj K) K).injective
  ext w
  exact KBar.KArrowCat.coords_injective (A := fwdK P (toNG (MonoidGamma.push d J))) _
    (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem fiberIso_inv_act {m n' : ℕ} (d : FinPt.of m ⟶ FinPt.of n') (J : Vec m) :
    (fiberIso P J).inv ≫ (mayGradedK P).fiberAct d J =
      ForwardMay.sdiag.map (reindexK (P := P) d.toFun 0 rfl).nerveMap ≫
        (fiberIso P (MonoidGamma.push d J)).inv := by
  refine (Iso.eq_comp_inv (fiberIso P (MonoidGamma.push d J))).2 ?_
  rw [Category.assoc, fiberIso_act]
  exact Iso.inv_hom_id_assoc (fiberIso P J) _


end FiberIso

end StableAdams.ConnectiveComplexKTheory.MayGamma
