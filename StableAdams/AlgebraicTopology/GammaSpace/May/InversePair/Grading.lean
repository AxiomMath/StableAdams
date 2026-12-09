module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.KSpaceGrading
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.SingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inverse-pair May Γ-space of continuous fixed-smash action data: grading and grading fibers

For continuous fixed-smash action data `P`, the inverse-pair singular May Γ-space `maySingGammaE P.toKPermCat` (all
grades, inverse-pair topology) is graded by the singleton ranks:

* **`mayGradedE P : GradedGamma`**, and **`gradedW P : GradedHom (mayGradedE P) (mayGradedK P)`**, the forgetful map
  over `𝒩`;
* the inverse-pair topology of `EnrOb P I` and of `KMayEnrTop` agree on maps out of compactly generated
  spaces (`toEnrOb_continuous`, `ofEnrOb_continuous`, `toEnrMor_continuous`, `ofEnrMor_continuous`; the inverse comparison
  is read in its grade as `(point of a_S ⊗ a_T, invLabel)`);
* **`fiberIsoE P I : (mayGradedE P).fiber n I ≅ diag Sing N 𝓜_I^±(𝐧)`** with reindexing compatibility
  (`reindexEnrK`), and `fiberIso_W`: under the two fiber isomorphisms the forgetful map is `WFunctor`.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

variable (P : FixedSmashData.{u})

/-- The inverse-pair May category `𝒜^±(𝐧)` of `P`. -/
abbrev mayECatAt (n : ℕ) : KArrowCat.{u} := mayEnrK P.toKPermCat (Fin (n + 1)) 0

/-- The singleton rank of a May object (inverse-pair topology). -/
def rankE (n : ℕ) (a : KMayEnrTop P.toKPermCat (Fin (n + 1)) 0) : {t : Fin (n + 1) // t ≠ 0} → ℕ :=
  rank P n (show KMayTop P.toKPermCat (Fin (n + 1)) 0 from a)

variable {P} in
lemma continuous_rankE {n : ℕ} : Continuous (rankE P n) :=
  (continuous_rank (P := P) (n := n)).comp continuous_enrToFwd

theorem rank_arrE (n : ℕ) (m : (mayECatAt P n).Mor) :
    rankE P n ((mayECatAt P n).src m) = rankE P n ((mayECatAt P n).tgt m) :=
  rank_src_tgt P (show MayArr P.toPermCat (Fin (n + 1)) 0 from m)

/-- **The inverse-pair May Γ-space of `P`, graded over `𝒩`.** -/
def mayGradedE : GradedGamma.{u} where
  E := maySingGammaE P.toKPermCat
  grade n K σ := objGrade (gRank (C := mayECatAt P n) (rankE P n) σ)
  grade_map n K L θ σ := congrArg objGrade
    (gRank_map (C := mayECatAt P n) (continuous_rankE (P := P) (n := n)) (rank_arrE P n) θ σ)
  grade_act {m n} d K σ := by
    change objGrade (gRank (C := mayECatAt P n) (rankE P n)
      ((mayEMapAt P.toKPermCat d).singNerveMap.app K σ)) = _
    exact (congrArg objGrade (gRank_singNerveMap (C := mayECatAt P m) (D := mayECatAt P n)
      (continuous_rankE (P := P) (n := m)) (rank_arrE P m) (mayEMapAt P.toKPermCat d) (rankE P n)
      (fun r s => NatGrade.push d.toFun 0 (extGrade r) s.1)
      (fun a => rank_reindex P d.toFun a) σ)).trans (extGrade_push d _)

/-- **The forgetful map over `𝒩`.** -/
def gradedW : GradedHom (mayGradedE P) (mayGradedK P) where
  f := singW P.toKPermCat
  grade_f n K σ := congrArg objGrade (gRank_singNerveMap (C := mayECatAt P n) (D := mayCatAt P n)
    (continuous_rankE (P := P) (n := n)) (rank_arrE P n) (WMay _ _ _) (rank P n) id (fun _ => rfl) σ)

/-! ### The inverse-pair topology versus the May object topology, in grade `I` -/

section Compare

variable {P} {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

/-- **Grade-`I` inverse-pair May objects to the enriched records, continuously.** -/
theorem toEnrOb_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g : T → KMayEnrTop P.toKPermCat A a₀} (hg : Continuous g) (h : ∀ t, GradeI P I (g t)) :
    Continuous fun t => (show EnrOb P I from (⟨g t, h t⟩ : FwdOb P I)) := by
  have hf : Continuous fun t => (⟨g t, h t⟩ : FwdOb P I) := toFwdOb_continuous (continuous_enrToFwd.comp hg) h
  refine continuous_to_enrOb ((continuous_fwdRec.comp hf).prodMk (continuous_pi fun p => ?_))
  rw [continuous_unitsP_iff]
  refine ⟨(continuous_cmpLabel p).comp hf, ?_⟩
  exact continuous_labelAt ((continuous_invCmpVal p.1.1 p.1.2 p.2).comp hg)
    (fun t => inv_grade (⟨g t, h t⟩ : FwdOb P I) p)

lemma continuous_invLabelE (p : DisjPair A a₀) : Continuous fun a : EnrOb P I => invLabel (show FwdOb P I from a) p :=
  continuous_inv_val_unitsP.comp ((continuous_apply p).comp (continuous_snd.comp continuous_enrRec))

/-- The inverse comparison read in its grade: the point of `a_S ⊗ a_T` and the inverse label. -/
theorem invCmpVal_eq (b : FwdOb P I) (p : DisjPair A a₀) :
    invCmpVal b.1 p.1.1 p.1.2 p.2 = P.morEquiv.symm ⟨mu I (p.1.1 ⊔ p.1.2), show StableAdams.SectionedFibrationClassification.KSpace (P.V _ × P.M _) from
      (P.ptAt (P.tgt (b.1.cmpVal p.1.1 p.1.2 p.2)) ((P.grade_tgt _).trans (cmp_grade b p)), invLabel b p)⟩ := by
  apply P.morEquiv.injective
  rw [Homeomorph.apply_symm_apply]
  obtain ⟨h₁, -, -, -⟩ := cmp_inv_facts b.1 p.1.1 p.1.2 p.2
  have es : P.grade (P.src (invCmpVal b.1 p.1.1 p.1.2 p.2)) = mu I (p.1.1 ⊔ p.1.2) :=
    (congrArg P.grade h₁.symm).trans ((P.grade_tgt _).trans (cmp_grade b p))
  refine (morEquiv_eq_coords _ (inv_grade b p) es).trans ?_
  congr 2
  exact Prod.ext (ptAt_congr' h₁.symm _ _) rfl

/-- **Enriched records to inverse-pair May objects, continuously.** -/
theorem ofEnrOb_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {b : T → EnrOb P I} (hb : Continuous b) :
    Continuous fun t => (show KMayEnrTop P.toKPermCat A a₀ from (show FwdOb P I from b t).1) := by
  have hf := ofFwdOb_continuous (continuous_W.comp hb)
  refine continuous_toMayEnrTop _ (fun S => (continuous_ob S).comp hf) (fun S S' h => (continuous_cmpVal S S' h).comp hf)
    (fun S S' h => ?_)
  refine (continuous_congr fun t => (invCmpVal_eq (show FwdOb P I from b t) ⟨(S, S'), h⟩).symm).mp ?_
  have htg : Continuous fun t => P.tgt ((show FwdOb P I from b t).1.cmpVal S S' h) :=
    P.continuous_tgt.comp ((continuous_cmpVal S S' h).comp hf)
  exact P.morEquiv.symm.continuous.comp (continuous_sigmaMk.comp (continuous_toKSpace_pair
    (continuous_ptAt htg _) ((continuous_invLabelE ⟨(S, S'), h⟩).comp hb)))

/-- **Grade-`I` inverse-pair total arrows to enriched total arrows, continuously.** -/
theorem toEnrMor_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g : T → KMayEnrArrTop P.toKPermCat A a₀} (hg : Continuous g)
    (hs : ∀ t, GradeI P I (show MayArr P.toPermCat A a₀ from g t).src)
    (ht : ∀ t, GradeI P I (show MayArr P.toPermCat A a₀ from g t).tgt) :
    Continuous fun t => (show EnrMor P I from (⟨g t, hs t, ht t⟩ : FwdMor P I)) := by
  refine continuous_to_enrMor ((toEnrOb_continuous (continuous_enrArrSrc.comp hg) hs).prodMk
    ((toEnrOb_continuous (continuous_enrArrTgt.comp hg) ht).prodMk (continuous_pi fun S => ?_)))
  exact continuous_labelAt ((continuous_enrCv S).comp hg) _

/-- **Enriched total arrows to inverse-pair May total arrows, continuously.** -/
theorem ofEnrMor_continuous {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {b : T → EnrMor P I} (hb : Continuous b) :
    Continuous fun t => (show KMayEnrArrTop P.toKPermCat A a₀ from (show FwdMor P I from b t).1) := by
  have hf := ofFwdMor_continuous (continuous_WMor.comp hb)
  refine continuous_toMayEnrArrTop _ (ofEnrOb_continuous (continuous_enrSrc.comp hb))
    (ofEnrOb_continuous (continuous_enrTgt.comp hb)) fun S => (continuous_cv S).comp hf

end Compare

/-! ### Grading fibers -/

section FiberIso

variable {P} {n : ℕ} (I : Vec n)

theorem gradeI_of_gradeE {a : KMayEnrTop P.toKPermCat (Fin (n + 1)) 0} (h : objGrade (rankE P n a) = I) :
    GradeI P (toNG I) a :=
  gradeI_of_grade I h

theorem grade_of_gradeIE {a : KMayEnrTop P.toKPermCat (Fin (n + 1)) 0}
    (h : GradeI P (toNG I) a) : objGrade (rankE P n a) = I :=
  grade_of_gradeI I h

/-! ### Strings -/

variable {I} {k : ℕ}

theorem arr_src_gradeIE (F : (mayECatAt P n).Level k) (h : ∀ j, objGrade (rankE P n (F.obj j)) = I) {i j : Fin (k + 1)}
    (φ : i ⟶ j) : GradeI P (toNG I)
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).src := by
  have e : (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).src =
    F.obj i := ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq
  rw [e]; exact gradeI_of_gradeE I (h i)

theorem arr_tgt_gradeIE (F : (mayECatAt P n).Level k) (h : ∀ j, objGrade (rankE P n (F.obj j)) = I) {i j : Fin (k + 1)}
    (φ : i ⟶ j) : GradeI P (toNG I)
      (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).tgt := by
  have e : (show MayArr P.toPermCat (Fin (n + 1)) 0 from ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val).tgt =
    F.obj j := ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq
  rw [e]; exact gradeI_of_gradeE I (h j)

/-- A string of `𝒜(𝐧)` with rank-`I` vertices, as a string of `𝓜_I(𝐧)` (the same records). -/
def toEnrLevel (F : (mayECatAt P n).Level k) (h : ∀ j, objGrade (rankE P n (F.obj j)) = I) : (enrK P (toNG I)).Level k where
  obj j := (⟨F.obj j, gradeI_of_gradeE I (h j)⟩ : EnrOb P _)
  map φ := ⟨⟨((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val, arr_src_gradeIE F h φ,
      arr_tgt_gradeIE F h φ⟩,
    Subtype.ext ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    Subtype.ext ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id j := ArrowCat.hom_ext (Subtype.ext
    ((congrArg (fun f : F.obj j ⟶ F.obj j => ((f : ArrowCat.Hom _ _ _).val)) (F.map_id j)).trans rfl))
  map_comp {i _ l} φ ψ := ArrowCat.hom_ext (Subtype.ext
    ((congrArg (fun f : F.obj i ⟶ F.obj l => ((f : ArrowCat.Hom _ _ _).val)) (F.map_comp φ ψ)).trans rfl))

/-- A string of `𝓜_I(𝐧)` as a string of `𝒜(𝐧)` (the same records). -/
def ofEnrLevel (G : (enrK P (toNG I)).Level k) : (mayECatAt P n).Level k where
  obj j := (G.obj j).1
  map φ := ⟨((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val.1,
    congrArg Subtype.val ((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq,
    congrArg Subtype.val ((G.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id j := ArrowCat.hom_ext (by rw [G.map_id]; rfl)
  map_comp φ ψ := ArrowCat.hom_ext (by rw [G.map_comp]; rfl)

theorem ofEnrLevel_grade (G : (enrK P (toNG I)).Level k) (j : Fin (k + 1)) :
    objGrade (rankE P n ((ofEnrLevel G).obj j)) = I :=
  grade_of_gradeIE I (G.obj j).2

theorem ofEnrLevel_toEnrLevel (F : (mayECatAt P n).Level k) (h : ∀ j, objGrade (rankE P n (F.obj j)) = I) :
    ofEnrLevel (toEnrLevel F h) = F :=
  KArrowCat.coords_injective (A := mayECatAt P n) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem toEnrLevel_ofEnrLevel (G : (enrK P (toNG I)).Level k) :
    toEnrLevel (ofEnrLevel G) (ofEnrLevel_grade G) = G :=
  KBar.KArrowCat.coords_injective (A := enrK P (toNG I)) k (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

/-! ### Continuity on singular simplices -/

theorem continuous_toEnrLevel {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g : T → (mayECatAt P n).Level k} (hg : Continuous g) (h : ∀ t j, objGrade (rankE P n ((g t).obj j)) = I) :
    Continuous fun t => toEnrLevel (g t) (h t) := by
  rw [KBar.KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact toEnrOb_continuous ((KArrowCat.continuous_obj (A := mayECatAt P n) j).comp hg)
      (fun t => gradeI_of_gradeE I (h t j))
  · exact toEnrMor_continuous ((KArrowCat.continuous_arr_succ (A := mayECatAt P n) j j.2).comp hg)
      (fun t => arr_src_gradeIE (g t) (h t) _) (fun t => arr_tgt_gradeIE (g t) (h t) _)

theorem continuous_ofEnrLevel {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {G : T → (enrK P (toNG I)).Level k} (hG : Continuous G) : Continuous fun t => ofEnrLevel (G t) := by
  rw [KArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_)
  · exact ofEnrOb_continuous ((KBar.KArrowCat.continuous_obj (A := enrK P (toNG I)) j).comp hG)
  · exact ofEnrMor_continuous ((KBar.KArrowCat.continuous_arr_succ (A := enrK P (toNG I)) j j.2).comp hG)

/-! ### The isomorphism of grading fibers -/

variable (P I) in
/-- The forward model's singular diagonal in grade `I`. -/
abbrev enrSing : SSet.{u} := ForwardMay.sdiag.obj (enrK P (toNG I)).internalNerve

theorem fiber_vertex_gradeE {K : SimplexCategoryᵒᵖ} (x : ((mayGradedE P).fiber n I).obj K)
    (w : stdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    objGrade (rankE P n ((gsxAt (C := mayECatAt P n) x.1 w).obj j)) = I :=
  (congrArg objGrade (gRank_simplex (C := mayECatAt P n) (continuous_rankE (P := P) (n := n))
    (rank_arrE P n) x.1 w j)).trans x.2

theorem fiber_vertex_gradeE_toSSetObjEquiv {K : SimplexCategoryᵒᵖ} (x : ((mayGradedE P).fiber n I).obj K)
    (w : Convexity.StdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    objGrade (rankE P n ((TopCat.toSSetObjEquiv ((mayECatAt P n).internalNerve.obj K) K x.1 w).obj j)) = I :=
  (congrArg (fun F : (mayECatAt P n).Level K.unop.len => objGrade (rankE P n (F.obj j)))
    (TopCat.toSSetObjEquiv_apply_eq ((mayECatAt P n).internalNerve.obj K) K x.1 w)).trans
      (fiber_vertex_gradeE x _ j)

variable (P I) in
/-- `E_I(𝐧) → diag Sing N 𝓜_I(𝐧)`. -/
def fiberToEnr : (mayGradedE P).fiber n I ⟶ enrSing P I where
  app K := TypeCat.ofHom fun x => (TopCat.toSSetObjEquiv ((enrK P (toNG I)).internalNerve.obj K) K).symm
    ⟨fun w => toEnrLevel (TopCat.toSSetObjEquiv ((mayECatAt P n).internalNerve.obj K) K x.1 w)
        (fun j => fiber_vertex_gradeE_toSSetObjEquiv x w j),
      have := firstCountableTopology_ulift_stdSimplex.{u} K.unop.len
      continuous_of_ulift (continuous_toEnrLevel
        ((TopCat.toSSetObjEquiv ((mayECatAt P n).internalNerve.obj K) K x.1).continuous.comp continuous_uliftDown)
        (fun t j => fiber_vertex_gradeE_toSSetObjEquiv x t.down j))⟩
  naturality K L θ := by
    ext x
    apply (TopCat.toSSetObjEquiv ((enrK P (toNG I)).internalNerve.obj L) L).injective
    ext w
    rfl

variable (P I) in
/-- `diag Sing N 𝓜_I(𝐧) → E_I(𝐧)`. -/
def enrToFiber : enrSing P I ⟶ (mayGradedE P).fiber n I where
  app K := TypeCat.ofHom fun τ =>
    ⟨(TopCat.toSSetObjEquiv ((mayECatAt P n).internalNerve.obj K) K).symm
      ⟨fun w => ofEnrLevel (TopCat.toSSetObjEquiv ((enrK P (toNG I)).internalNerve.obj K) K τ w),
        have := firstCountableTopology_ulift_stdSimplex.{u} K.unop.len
        continuous_of_ulift (continuous_ofEnrLevel ((TopCat.toSSetObjEquiv _ K τ).continuous.comp continuous_uliftDown))⟩,
      ofEnrLevel_grade _ 0⟩
  naturality K L θ := by
    ext τ
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv ((mayECatAt P n).internalNerve.obj L) L).injective
    ext w
    rfl

variable (P I) in
/-- **The grade-`I` fiber of the May Γ-space is the forward model's singular diagonal.** -/
def fiberIsoE : (mayGradedE P).fiber n I ≅ enrSing P I where
  hom := fiberToEnr P I
  inv := enrToFiber P I
  hom_inv_id := by
    ext K x
    apply Subtype.ext
    apply (TopCat.toSSetObjEquiv ((mayECatAt P n).internalNerve.obj K) K).injective
    ext w
    exact ofEnrLevel_toEnrLevel _ (fun j => fiber_vertex_gradeE_toSSetObjEquiv x _ j)
  inv_hom_id := by
    ext K τ
    apply (TopCat.toSSetObjEquiv ((enrK P (toNG I)).internalNerve.obj K) K).injective
    ext w
    exact toEnrLevel_ofEnrLevel _

/-! ### Compatibility with pointed maps -/

/-- **`fiberIso` intertwines `d^𝒜` with the forward reindexing `reindexK`**, for every pointed `d`. -/
theorem fiberIsoE_act {m n' : ℕ} (d : FinPt.of m ⟶ FinPt.of n') (J : Vec m) :
    (mayGradedE P).fiberAct d J ≫ (fiberIsoE P (MonoidGamma.push d J)).hom =
      (fiberIsoE P J).hom ≫ ForwardMay.sdiag.map (reindexEnrK (P := P) d.toFun 0 rfl).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((enrK P (toNG (MonoidGamma.push d J))).internalNerve.obj K) K).injective
  ext w
  exact KBar.KArrowCat.coords_injective (A := enrK P (toNG (MonoidGamma.push d J))) _
    (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem fiberIsoE_inv_act {m n' : ℕ} (d : FinPt.of m ⟶ FinPt.of n') (J : Vec m) :
    (fiberIsoE P J).inv ≫ (mayGradedE P).fiberAct d J =
      ForwardMay.sdiag.map (reindexEnrK (P := P) d.toFun 0 rfl).nerveMap ≫
        (fiberIsoE P (MonoidGamma.push d J)).inv := by
  refine (Iso.eq_comp_inv (fiberIsoE P (MonoidGamma.push d J))).2 ?_
  rw [Category.assoc, fiberIsoE_act]
  exact Iso.inv_hom_id_assoc (fiberIsoE P J) _



/-! ### The forgetful map on grading fibers -/

/-- **Under the fiber isomorphisms the forgetful map is `WFunctor`.** -/
theorem fiberIso_W (J : Vec n) :
    (gradedW P).fiberMap n J ≫ (fiberIso P J).hom = (fiberIsoE P J).hom ≫ ForwardMay.sdiag.map (WFunctor P (toNG J)).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((fwdK P (toNG J)).internalNerve.obj K) K).injective
  ext w
  exact KBar.KArrowCat.coords_injective (A := fwdK P (toNG J)) _ (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

end FiberIso

end StableAdams.ConnectiveComplexKTheory.MayGamma
