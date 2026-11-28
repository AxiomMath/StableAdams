module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.RestrictionTrivialFibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.RowEvaluationWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From the normalized standard localization to the hammock universal property

For a relative category `(C, W)` with `C : Cat.{u, u}` (the universe convention of the
standard localization `S(C, W)`, the hammock resolution `D(C, W)` and the maps `a, b`):

* `uH_eq_ell`: the source map `u_H` is literally the hammock source map `ℓ_C`;
* **`StdLocUniversalityAt`/`StdLocUniversality`**: for every quasicategory `E`,
  restriction along `u_S : N C ⟶ N_hc Q S(C, W)` lands in `E^{NC}_W` and is a categorical equivalence
  `Fun(N_hc Q S(C, W), E) ≃ Fun_W(N C, E)` of full functor quasicategories (`CET.T2`);
* `qa_isDK`, `qb_isDK`: `Q a`, `Q b` are Dwyer–Kan equivalences (homwise weak, identity on objects);
* `hca_t2`, `hcb_t2`: `N_hc(Q a)`, `N_hc(Q b)` are categorical equivalences;
* `uD_marked`: `u_D` sends `W` to equivalence edges;
* **`hammock_localization_universal_property`**: `StdLocUniversality (C, W)` implies the hammock
  universal property `HammockUP W`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty SimplicialCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun
  StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

lemma eHomEquiv_fwdFun {x y : ConstSC (X : Type u)} (f : x ⟶ y) :
    eHomEquiv SSet.{u} f ≫ (fwdFun X W).map x y =
      eHomEquiv SSet.{u} ((toH0 W).map (f : (x : (X : Type u)) ⟶ y)) := by
  ext n t
  change cfw X W n.unop.len f = RWord.restrict (SimplexCategory.const n.unop ⦋0⦌ 0) ((toH0 W).map f)
  exact (cfw_restrict X W (SimplexCategory.const n.unop ⦋0⦌ 0) (x := (x : (X : Type u)))
    (y := (y : (X : Type u))) f).symm

/-- **`u_H = ℓ_C`.** -/
theorem uH_eq_ell : uH X W = LocalizedFunctorJHomotopy.ell.{u, u} (C := (X : Type u)) W := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  by_cases h : i.as ≤ j.as
  · change MappingComplexComponents.chainMap (C := ConstSC (X : Type u)) (MappingComplexComponents.uliftChain x) i j ≫
        ((fwdFun X W).map _ _ ≫ η.app _) ≫ 𝟙 _ =
      (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain (x ⋙ toH0 W)) i j ≫ η.app _) ≫ 𝟙 _
    rw [MappingComplexComponents.chainMap_of_le _ h, MappingComplexComponents.chainMap_of_le _ h, Category.comp_id, Category.comp_id,
      Category.assoc, Category.assoc, ← Category.assoc (eHomEquiv _ _)]
    exact congrArg (fun t => toUnit _ ≫ t ≫ η.app _)
      (eHomEquiv_fwdFun X W ((MappingComplexComponents.uliftChain x).map (homOfLE h)))
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

/-! ### The two comparison maps -/

open StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK in
/-- `Q a : Q D(C, W) ⥤ Q H(C, W)` is a Dwyer–Kan equivalence. -/
theorem qa_isDK : IsDKEquivalence (qMap (aFun X W)) :=
  isDKEquivalence_of_weak (fun a b => qo_weak' _ (FreeResolutionHammockComparison.AugW.weak_aFun X W (ofQ a) (ofQ b)))
    fun y => ⟨toQ (C := DC X W) (ofQ (C := HCat W) y), rfl⟩

open StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK in
/-- `Q b : Q D(C, W) ⥤ Q S(C, W)` is a Dwyer–Kan equivalence. -/
theorem qb_isDK : IsDKEquivalence (qMap (bFun (markR X W))) :=
  isDKEquivalence_of_weak (fun a b => qo_weak' _ (FreeResolutionHammockComparison.BW.weak_bFun X W (ofQ a) (ofQ b)))
    fun y => ⟨toQ (C := DC X W) (ofQ (C := SC X W) y), rfl⟩

/-- `N_hc(Q a)`. -/
abbrev hca : SimplicialNerve (QCat (DC X W)) ⟶ SimplicialNerve (QCat (HCat W)) :=
  CoherentNerveDwyerKanRecognition.hcF (qMap (aFun X W))

/-- `N_hc(Q b)`. -/
abbrev hcb : SimplicialNerve (QCat (DC X W)) ⟶ SimplicialNerve (QCat (SC X W)) :=
  CoherentNerveDwyerKanRecognition.hcF (qMap (bFun (markR X W)))

/-- **`N_hc(Q a)` is a categorical equivalence.** -/
theorem hca_t2 : CET.T2 (hca X W) :=
  (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ (qa_isDK X W)).2

/-- **`N_hc(Q b)` is a categorical equivalence.** -/
theorem hcb_t2 : CET.T2 (hcb X W) :=
  (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ (qb_isDK X W)).2

/-- The exact source triangle `u_D ≫ N_hc(Q a) = ℓ_C`. -/
theorem uD_hca : uD X W ≫ hca X W = LocalizedFunctorJHomotopy.ell.{u, u} (C := (X : Type u)) W :=
  (uD_qa X W).trans (uH_eq_ell X W)

/-- The exact source triangle `u_D ≫ N_hc(Q b) = u_S`. -/
theorem uD_hcb : uD X W ≫ hcb X W = uS X W := uD_qb X W

/-! ### Marked maps -/

section Marked

variable {A B Y : SSet.{u}} [B.Quasicategory] [Y.Quasicategory]

omit [B.Quasicategory] in
lemma pre_toV (E : SSet.{u}) (f : A ⟶ B) (a : B ⟶ E) :
    (JInv.pre E f).app _ (CTest.toV a) = CTest.toV (f ≫ a) := by
  change (f ▷ _) ≫ fst _ _ ≫ a = fst _ _ ≫ f ≫ a
  rw [whiskerRight_fst_assoc]

lemma isMarked_toV_iff (S : Set (A _⦋1⦌)) (u : A ⟶ B) :
    IsMarked A S B (CTest.toV u) ↔ ∀ w ∈ S, IsEquivEdge (SSet.Edge.mk' (u.app _ w)) := by
  unfold IsMarked
  refine forall₂_congr fun w _ => ?_
  rw [MarkedCoreRestriction.toV_onEdge]

/-- **A lift of `u^*` into the marked subobject (at the target `B`) forces `u` to be marked.** -/
lemma marked_of_lift (S : Set (A _⦋1⦌)) (u : A ⟶ B) (r : Fun B B ⟶ (markedFun A S B : SSet.{u}))
    (hr : r ≫ (markedFun A S B).ι = JInv.pre B u) :
    ∀ w ∈ S, IsEquivEdge (SSet.Edge.mk' (u.app _ w)) := by
  have h := (r.app _ (CTest.toV (𝟙 B))).2 0
  rw [vertexAt_zero] at h
  have e : (markedFun A S B).ι.app _ (r.app _ (CTest.toV (𝟙 B))) = CTest.toV u := by
    rw [← NatTrans.comp_app_apply, hr, pre_toV, Category.comp_id]
  change IsMarked A S B ((markedFun A S B).ι.app _ (r.app _ (CTest.toV (𝟙 B)))) at h
  rw [e] at h
  exact (isMarked_toV_iff S u).1 h

/-- **Marking along a `J`-retraction**: if `f ≫ g ≃ 1` and `u ≫ f` is marked, so is `u`. -/
lemma marked_of_jRetract (S : Set (A _⦋1⦌)) (u : A ⟶ B) (f : B ⟶ Y) (g : Y ⟶ B)
    (H : JHomotopy (f ≫ g) (𝟙 B)) (hS : ∀ w ∈ S, IsEquivEdge (SSet.Edge.mk' ((u ≫ f).app _ w))) :
    ∀ w ∈ S, IsEquivEdge (SSet.Edge.mk' (u.app _ w)) := by
  obtain ⟨ed, hed⟩ := CTest.eqRel_map (JInv.pre B u) (CTest.eqRel_of_jHomotopy H)
  have hΦ : IsEquivEdge (SSet.Edge.mk' ed.edge) := (isEquivEdge_congr ed (SSet.Edge.mk' ed.edge) rfl).1 hed
  have hrep := (replete A S B ed.edge hΦ).1
  rw [ed.src_eq, ed.tgt_eq, pre_toV, pre_toV, Category.comp_id] at hrep
  refine (isMarked_toV_iff S u).1 (hrep ((isMarked_toV_iff S _).2 fun w hw => ?_))
  have := isEquivEdge_map g (hS w hw)
  exact (isEquivEdge_congr ((SSet.Edge.mk' _).map g) (SSet.Edge.mk' _) rfl).1 this

end Marked

/-! ### The standard-localization universality and the hammock universal property -/

/-- **Standard-localization universality at the target `E`**: restriction
along the specified source map `u_S : N C ⟶ N_hc Q S(C, W)` lands in the full marked subquasicategory
`E^{NC}_W` (functors inverting `W`, no saturation) and is a categorical equivalence
`Fun(N_hc Q S(C, W), E) ≃ Fun_W(N C, E)` of full functor quasicategories (an actual inverse up to
`J`-homotopies, `CET.T2`). -/
def StdLocUniversalityAt (E : SSet.{u}) [E.Quasicategory] : Prop :=
  ∃ r : Fun (SimplicialNerve (QCat (SC X W))) E ⟶
      (markedFun (nerve X) (markN.{u, u} (A := (X : Type u)) W) E : SSet.{u}),
    r ≫ (markedFun (nerve X) (markN.{u, u} (A := (X : Type u)) W) E).ι = JInv.pre E (uS X W) ∧
      CET.T2 r

/-- **Standard-localization universality**: the derived universal property
of `u_S` for every quasicategory `E` (in the universe of the model). -/
def StdLocUniversality : Prop := ∀ (E : SSet.{u}) [E.Quasicategory], StdLocUniversalityAt X W E

/-- `u_S` inverts `W` (read off the universality at `E = N_hc Q S(C, W)`). -/
theorem uS_marked (h : StdLocUniversalityAt X W (SimplicialNerve (QCat (SC X W)))) :
    ∀ w ∈ markN.{u, u} (A := (X : Type u)) W, IsEquivEdge (SSet.Edge.mk' ((uS X W).app _ w)) := by
  obtain ⟨r, hr, -⟩ := h
  exact marked_of_lift _ _ r hr

/-- **`u_D` inverts `W`**: `u_D ≫ N_hc(Q b) = u_S` inverts `W` and `N_hc(Q b)` has a `J`-retraction. -/
theorem uD_marked
    (hS : ∀ w ∈ markN.{u, u} (A := (X : Type u)) W, IsEquivEdge (SSet.Edge.mk' ((uS X W).app _ w))) :
    ∀ w ∈ markN.{u, u} (A := (X : Type u)) W, IsEquivEdge (SSet.Edge.mk' ((uD X W).app _ w)) := by
  obtain ⟨g, ⟨B⟩, -⟩ := hcb_t2 X W
  exact marked_of_jRetract _ (uD X W) (hcb X W) g B (by rw [uD_hcb]; exact hS)

/-- **The hammock universal property at `E` from the standard-localization universality at `E`.** -/
theorem hammockUPAt_of_stdLoc (E : SSet.{u}) [E.Quasicategory] (h : StdLocUniversalityAt X W E)
    (hD : ∀ w ∈ markN.{u, u} (A := (X : Type u)) W, IsEquivEdge (SSet.Edge.mk' ((uD X W).app _ w))) :
    HammockUPAt.{u, u} (A := (X : Type u)) W E := by
  obtain ⟨r, hr, hT⟩ := h
  let rD := CTest.resW (uD X W) (markN.{u, u} (A := (X : Type u)) W) hD E
  have e1 : JInv.pre E (hcb X W) ≫ rD = r := by
    refine (cancel_mono (markedFun (nerve X) (markN.{u, u} (A := (X : Type u)) W) E).ι).1 ?_
    rw [Category.assoc, CTest.resW_ι, hr, ← uD_hcb]
    exact (restr_comp3 E _ _).symm
  have hD2 : CET.T2 rD := t2_of_comp_left (t2_pre (hcb_t2 X W) E) (e1 ▸ hT)
  have e2 : resL.{u, u} (A := (X : Type u)) W E = JInv.pre E (hca X W) ≫ rD := by
    refine (cancel_mono (markedFun (nerve X) (markN.{u, u} (A := (X : Type u)) W) E).ι).1 ?_
    rw [Category.assoc, CTest.resW_ι, CTest.resW_ι, ← uD_hca]
    exact restr_comp3 E _ _
  unfold HammockUPAt
  rw [e2]
  exact t2_comp (t2_pre (hca_t2 X W) E) hD2

/-- **The hammock universal property** (for `C : Cat.{u, u}`), conditional on
`StdLocUniversality`: if restriction along `u_S` is a
categorical equivalence `Fun(N_hc Q S(C, W), E) ≃ Fun_W(N C, E)` for every quasicategory `E`, then so
is restriction along the hammock source map `ℓ_C : N C ⟶ L(C, W) = N_hc Q H(C, W)`. -/
theorem hammock_localization_universal_property (h : StdLocUniversality X W) :
    HammockUP.{u, u} (A := (X : Type u)) W := fun E _ =>
  hammockUPAt_of_stdLoc X W E (h E) (uD_marked X W (uS_marked X W (h _)))

end StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty
