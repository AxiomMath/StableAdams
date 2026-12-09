module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.ComponentRank
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.MayLeftTensor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fold action in the k-native May construction

The ordered singleton section lifts insertion of a vertex through the
Segal map. Folding this lift tensors by the corresponding object.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
  StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

open StableAdams.McDuffSegalGroupCompletion

variable (P : KPermCat.{u})

/-- Left tensor by an object as an internal functor. -/
def tensorLeftK (a : P.Ob) : KArrowFunctor P.toKArrowCat P.toKArrowCat where
  obMap x := P.tensorOb a x
  morMap f := P.tensorMor (P.ident a) f
  continuous_obMap := by
    have := P.cgOb
    exact KPC.continuous_tensorOb_fam continuous_const continuous_id
  continuous_morMap := by
    have := P.cgMor
    exact KPC.continuous_tensorMor_fam continuous_const continuous_id
  src_morMap f := by
    change P.src (P.tensorMor (P.ident a) f) = _
    rw [P.src_tensor, P.src_ident]
  tgt_morMap f := by
    change P.tgt (P.tensorMor (P.ident a) f) = _
    rw [P.tgt_tensor, P.tgt_ident]
  morMap_ident x := P.tensor_ident a x
  morMap_comp f g h := by
    have ha : P.tgt (P.ident a) = P.src (P.ident a) :=
      (P.tgt_ident a).trans (P.src_ident a).symm
    have he := P.tensor_comp (P.ident a) (P.ident a) f g ha h
    have hi : P.comp (P.ident a) (P.ident a) ha = P.ident a :=
      ArrowCat.comp_ident' _ _ _ _
    rw [hi] at he
    exact he

/-- Right tensor by an object as an internal functor. -/
def tensorRightK (a : P.Ob) : KArrowFunctor P.toKArrowCat P.toKArrowCat where
  obMap x := P.tensorOb x a
  morMap f := P.tensorMor f (P.ident a)
  continuous_obMap := by
    have := P.cgOb
    exact KPC.continuous_tensorOb_fam continuous_id continuous_const
  continuous_morMap := by
    have := P.cgMor
    exact KPC.continuous_tensorMor_fam continuous_id continuous_const
  src_morMap f := by
    change P.src (P.tensorMor f (P.ident a)) = _
    rw [P.src_tensor, P.src_ident]
  tgt_morMap f := by
    change P.tgt (P.tensorMor f (P.ident a)) = _
    rw [P.tgt_tensor, P.tgt_ident]
  morMap_ident x := P.tensor_ident x a
  morMap_comp f g h := by
    have ha : P.tgt (P.ident a) = P.src (P.ident a) :=
      (P.tgt_ident a).trans (P.src_ident a).symm
    have he := P.tensor_comp f g (P.ident a) (P.ident a) h ha
    have hi : P.comp (P.ident a) (P.ident a) ha = P.ident a :=
      ArrowCat.comp_ident' _ _ _ _
    rw [hi] at he
    exact he

/-- The given symmetry interchanges the two orders of tensoring. -/
def tensorOrderSymmetryK (a : P.Ob) :
    KArrowFunctor.ContNatTrans (tensorLeftK P a) (tensorRightK P a) where
  app b := P.sym a b
  continuous_app := by
    have := P.cgOb
    exact KPC.continuous_sym_fam continuous_const continuous_id
  src_app b := P.src_sym a b
  tgt_app b := P.tgt_sym a b
  naturality f := P.toPermCat.sym_natural' (P.ident a) f (P.src_ident a) (P.tgt_ident a) rfl rfl _ _

private def pairFamK (a : P.Ob) : KArrowFunctor P.toKArrowCat (prodCat P (Fin 3) 0) where
  obMap x := show {s : Fin 3 // s ≠ 0} → P.Ob from fun s => if s.1 = 1 then a else x
  morMap f := show {s : Fin 3 // s ≠ 0} → P.Mor from fun s => if s.1 = 1 then P.ident a else f
  continuous_obMap := by
    have := P.cgOb
    refine continuous_toKPi _ fun s => ?_
    by_cases h : s.1 = 1
    · simp only [h, ↓reduceIte]; exact continuous_const
    · simp only [h, ↓reduceIte]; exact continuous_id
  continuous_morMap := by
    have := P.cgMor
    refine continuous_toKPi _ fun s => ?_
    by_cases h : s.1 = 1
    · simp only [h, ↓reduceIte]; exact continuous_const
    · simp only [h, ↓reduceIte]; exact continuous_id
  src_morMap f := funext fun s => by
    change P.src (if s.1 = 1 then P.ident a else f) = if s.1 = 1 then a else P.src f
    split_ifs
    · exact P.src_ident a
    · rfl
  tgt_morMap f := funext fun s => by
    change P.tgt (if s.1 = 1 then P.ident a else f) = if s.1 = 1 then a else P.tgt f
    split_ifs
    · exact P.tgt_ident a
    · rfl
  morMap_ident x := funext fun s => by
    change (if s.1 = 1 then P.ident a else P.ident x) = P.ident (if s.1 = 1 then a else x)
    split_ifs <;> rfl
  morMap_comp f g h := funext fun s => by
    change (if s.1 = 1 then P.ident a else P.comp f g h) =
      P.comp (if s.1 = 1 then P.ident a else f) (if s.1 = 1 then P.ident a else g) _
    split_ifs
    · exact (ArrowCat.comp_ident' _ _ _ _).symm
    · rfl

private abbrev singletonLiftK (a : P.Ob) :
    KArrowFunctor (mayK P (Fin 2) 0) (mayK P (Fin 3) 0) :=
  (epsOne P).comp ((pairFamK P a).comp (sectionCont P (Fin 3) 0))

private theorem singletonLiftK_proj (a : P.Ob) (i : Fin 2) :
    ((singletonLiftK P a).comp (mayMapAt P (FinPt.proj 2 i))).comp (epsOne P) =
      (epsOne P).comp ((pairFamK P a).comp (piProj P.toKArrowCat _ (succS i))) := by
  have pj : (sectionCont P (Fin 3) 0).comp (restrictionCont P (Fin 3) 0) =
      KArrowFunctor.id _ :=
    kfunctor_ext (funext restriction_section_obMap) (funext restriction_section_morMap)
  calc
    _ = (singletonLiftK P a).comp ((mayMapAt P (FinPt.proj 2 i)).comp (epsOne P)) := rfl
    _ = (singletonLiftK P a).comp ((restrictionCont P (Fin 3) 0).comp
          (piProj P.toKArrowCat _ (succS i))) := by rw [reindex_proj_eps]
    _ = (epsOne P).comp ((pairFamK P a).comp (((sectionCont P (Fin 3) 0).comp
          (restrictionCont P (Fin 3) 0)).comp (piProj P.toKArrowCat _ (succS i)))) := rfl
    _ = _ := by rw [pj]; rfl

private theorem singNerveMap_constant {A B : KArrowCat.{u}} (F : KArrowFunctor A B) (a : B.Ob)
    (hob : ∀ x, F.obMap x = a) (hmor : ∀ f, F.morMap f = B.ident a) (K : SimplexCategoryᵒᵖ)
    (x : A.singNerve.obj K) : F.singNerveMap.app K x = B.singBase a K := by
  apply (TopCat.toSSetObjEquiv (B.internalNerve.obj K) K).injective
  rw [KArrowFunctor.singNerveMap_app]
  refine (KArrowFunctor.toSSetObjEquiv_map_app (F.nerveMap.app K) K x).trans ?_
  rw [KArrowCat.singBase, Equiv.apply_symm_apply]
  ext w
  apply KArrowCat.coords_injective
  exact Prod.ext (funext fun _ => hob _) (funext fun _ => hmor _)

/-- The May vertex of an object at arity one. -/
abbrev mayTensorVertex (a : P.Ob) : (maySingGamma P).level 1 _⦋0⦌ :=
  (mayK P (Fin 2) 0).singBase ((sigOne P).obMap a) (op ⦋0⦌)

private theorem singletonLiftK_segal (a : P.Ob) :
    (singletonLiftK P a).singNerveMap ≫ (maySingGamma P).segalMap 2 =
      inclV _ (mayTensorVertex P a) := by
  ext K x
  funext i
  change (mayMapAt P (FinPt.proj 2 i)).singNerveMap.app K
      ((singletonLiftK P a).singNerveMap.app K x) = (inclV _ (mayTensorVertex P a)).app K x i
  have h : (epsOne P).singNerveMap.app K
      ((mayMapAt P (FinPt.proj 2 i)).singNerveMap.app K ((singletonLiftK P a).singNerveMap.app K x)) =
      ((epsOne P).comp ((pairFamK P a).comp
        (piProj P.toKArrowCat _ (succS i)))).singNerveMap.app K x := by
    rw [← singNerveMap_comp_apply (singletonLiftK P a) (mayMapAt P (FinPt.proj 2 i)),
      ← singNerveMap_comp_apply _ (epsOne P), singletonLiftK_proj]
  refine (sig_eps_apply P K _).symm.trans ?_
  fin_cases i
  · have e := singNerveMap_constant
      ((epsOne P).comp ((pairFamK P a).comp (piProj P.toKArrowCat _ (succS (0 : Fin 2)))))
      a (fun _ => rfl) (fun _ => rfl) K x
    refine (congrArg ((sigOne P).singNerveMap.app K) (h.trans e)).trans ?_
    exact (KArrowFunctor.singNerveMap_base (sigOne P) a K).trans
      (singBase_map _ _ _).symm
  · have e : (pairFamK P a).comp (piProj P.toKArrowCat _ (succS (1 : Fin 2))) =
        KArrowFunctor.id _ := kfunctor_ext rfl rfl
    have e' : ((epsOne P).comp ((pairFamK P a).comp
          (piProj P.toKArrowCat _ (succS (1 : Fin 2))))).singNerveMap.app K x =
        (epsOne P).singNerveMap.app K x := by
      rw [e, singNerveMap_comp_apply, KArrowFunctor.singNerveMap_id]
      rfl
    exact (congrArg ((sigOne P).singNerveMap.app K) (h.trans e')).trans (sig_eps_apply P K x)

open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar (pullback_fold ordList_topR3 topR3)

private theorem singletonLiftK_fold (a : P.Ob) :
    ((singletonLiftK P a).comp (mayMapAt P (FinPt.fold 2))).comp (epsOne P) =
      (epsOne P).comp (tensorLeftK P a) := by
  refine kfunctor_ext (funext fun x => ?_) (funext fun f => ?_)
  · let fam : {s : Fin 3 // s ≠ 0} → P.Obj := (pairFamK P a).obMap ((epsOne P).obMap x)
    change (sectionObj (P := P.toPermCat) fam).ob
        (pullback (FinPt.fold 2).toFun 0 (single oneS)) = P.tensorOb a ((epsOne P).obMap x)
    refine (congrArg (sectionObj fam).ob pullback_fold).trans ?_
    change Shuffle.tensorFam fam (ordList topR3) = _
    rw [ordList_topR3]
    change P.tensorOb a (P.tensorOb ((epsOne P).obMap x) P.unit) = _
    rw [P.tensorOb_unit]
  · let fam : {s : Fin 3 // s ≠ 0} → P.Mor := (pairFamK P a).morMap ((epsOne P).morMap f)
    change (sectionArr (P := P) fam).cv
        (pullback (FinPt.fold 2).toFun 0 (single oneS)) = P.tensorMor (P.ident a) ((epsOne P).morMap f)
    refine (congrArg (sectionArr (P := P) fam).cv pullback_fold).trans ?_
    rw [sectionArr_cv, ordList_topR3, mapVal_cons, mapVal_cons, mapVal_nil]
    change P.tensorMor (P.ident a) (P.tensorMor ((epsOne P).morMap f) (P.ident P.unit)) = _
    rw [P.tensorMor_unit]

variable (R : Type u) [CommRing R]

theorem tensorLeftK_homology_eq_tensorRightK (a : P.Ob) (q : ℕ) :
    SSet.homologyMap (tensorLeftK P a).singNerveMap (ModuleCat.of R R) q =
      SSet.homologyMap (tensorRightK P a).singNerveMap (ModuleCat.of R R) q :=
  (tensorOrderSymmetryK P a).singHomotopy.congr_homologyMap _ q

/-- Under the unary singular-nerve isomorphism, the May fold action is
homology of left tensoring. -/
theorem mayActH_tensorLeftK (a : P.Ob) (q : ℕ) :
    actH R (maySingGamma P) (maySingGamma_isSpecial P) (mayTensorVertex P a) q ≫
      SSet.homologyMap (epsOne P).singNerveMap (ModuleCat.of R R) q =
    SSet.homologyMap (epsOne P).singNerveMap (ModuleCat.of R R) q ≫
      SSet.homologyMap (tensorLeftK P a).singNerveMap (ModuleCat.of R R) q := by
  let B := maySingGamma P
  let L : B.level 1 ⟶ B.level 2 := (singletonLiftK P a).singNerveMap
  let e : B.level 1 ⟶ P.toKArrowCat.singNerve := (epsOne P).singNerveMap
  let C := ModuleCat.of R R
  have hI : IsIso (SSet.homologyMap (B.segalMap 2) C q) :=
    isIso_homologyMap_of_weak R (B.segalMap 2) (maySingGamma_isSpecial P 2) q
  have hL : SSet.homologyMap (inclV _ (mayTensorVertex P a)) C q ≫
      inv (SSet.homologyMap (B.segalMap 2) C q) = SSet.homologyMap L C q := by
    have hl : L ≫ B.segalMap 2 = inclV _ (mayTensorVertex P a) :=
      singletonLiftK_segal P a
    rw [IsIso.comp_inv_eq, ← SSet.homologyMap_comp, hl]
  have hF : L ≫ foldB B ≫ e = e ≫ (tensorLeftK P a).singNerveMap := by
    change (singletonLiftK P a).singNerveMap ≫ (mayMapAt P (FinPt.fold 2)).singNerveMap ≫
      (epsOne P).singNerveMap = (epsOne P).singNerveMap ≫ (tensorLeftK P a).singNerveMap
    rw [← Category.assoc, ← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp,
      singletonLiftK_fold, KArrowFunctor.singNerveMap_comp]
  change (SSet.homologyMap (inclV _ (mayTensorVertex P a)) C q ≫
      inv (SSet.homologyMap (B.segalMap 2) C q) ≫ SSet.homologyMap (foldB B) C q) ≫
      SSet.homologyMap e C q = SSet.homologyMap e C q ≫
      SSet.homologyMap (tensorLeftK P a).singNerveMap C q
  calc
    _ = SSet.homologyMap L C q ≫ SSet.homologyMap (foldB B) C q ≫ SSet.homologyMap e C q := by
      simpa only [Category.assoc] using congrArg
        (fun g => g ≫ SSet.homologyMap (foldB B) C q ≫ SSet.homologyMap e C q) hL
    _ = _ := by
      rw [← SSet.homologyMap_comp _ _ _ (foldB B) e, ← SSet.homologyMap_comp _ _ _ L,
        hF, SSet.homologyMap_comp]

private theorem mayActH_tensorRightK_of_iso {A : GammaSpace.{u}} (hA : A.IsSpecial)
    (e : A ≅ maySingGamma P) (a : P.Ob) (q : ℕ) :
    let e₁ : A.level 1 ≅ (maySingGamma P).level 1 :=
      PtSSet.toSSet.mapIso ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso e)
    let b := e₁.inv.app (op ⦋0⦌) (mayTensorVertex P a)
    let eps : (maySingGamma P).level 1 ⟶ P.toKArrowCat.singNerve := (epsOne P).singNerveMap
    let C := ModuleCat.of R R
    actH R A hA b q ≫ SSet.homologyMap (e₁.hom ≫ eps) C q =
      SSet.homologyMap (e₁.hom ≫ eps) C q ≫ SSet.homologyMap (tensorRightK P a).singNerveMap C q := by
  let e₁ : A.level 1 ≅ (maySingGamma P).level 1 :=
    PtSSet.toSSet.mapIso ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso e)
  let v := mayTensorVertex P a
  let b := e₁.inv.app (op ⦋0⦌) v
  let eps : (maySingGamma P).level 1 ⟶ P.toKArrowCat.singNerve := (epsOne P).singNerveMap
  let C := ModuleCat.of R R
  have hv : e₁.hom.app (op ⦋0⦌) b = v :=
    ConcreteCategory.congr_hom (Iso.inv_hom_id_app e₁ (op ⦋0⦌)) v
  have h := actH_natural R hA (maySingGamma_isSpecial P) e.hom b q
  change actH R A hA b q ≫ SSet.homologyMap e₁.hom C q =
    SSet.homologyMap e₁.hom C q ≫
      actH R (maySingGamma P) (maySingGamma_isSpecial P) (e₁.hom.app (op ⦋0⦌) b) q at h
  rw [hv] at h
  have result : actH R A hA b q ≫ SSet.homologyMap (e₁.hom ≫ eps) C q =
      SSet.homologyMap (e₁.hom ≫ eps) C q ≫
        SSet.homologyMap (tensorRightK P a).singNerveMap C q := by
    have fold := mayActH_tensorLeftK P R a q
    change actH R (maySingGamma P) (maySingGamma_isSpecial P) v q ≫ SSet.homologyMap eps C q =
      SSet.homologyMap eps C q ≫ SSet.homologyMap (tensorLeftK P a).singNerveMap C q at fold
    rw [SSet.homologyMap_comp, ← Category.assoc, h, Category.assoc, fold,
      tensorLeftK_homology_eq_tensorRightK, Category.assoc]
  exact result

end StableAdams.ConnectiveComplexKTheory.MayGamma

namespace StableAdams.EvenPicardSpectrum

open StableAdams.McDuffSegalGroupCompletion StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

private abbrev perm (X : SmashPow.PtSSet.{1}) := (selfEqDiscreteFixedSmash X).toKPermCat

/-- The literal zero-section vertex for one copy of the 2-sphere. -/
def mayZeroSectionGammaRankOneVertex (X : SmashPow.PtSSet.{1}) : (mayZeroSectionGamma X).level 1 _⦋0⦌ :=
  (PtSSet.toSSet.map ((mayZeroSectionLabelIso X).inv.hom.app (FinPt.of 1))).app (op ⦋0⦌)
    (mayTensorVertex (perm X) ((selfEqDiscreteFixedSmash X).obEquiv.symm ⟨1, PUnit.unit⟩))

/-- The unary chart of the literal May zero section. -/
def mayZeroSectionGammaUnaryIso (X : SmashPow.PtSSet.{1}) :
    (mayZeroSectionGamma X).level 1 ≅ (perm X).toKArrowCat.singNerve :=
  PtSSet.toSSet.mapIso ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso
    (mayZeroSectionLabelIso X)) ≪≫ oneSingIso (perm X)

/-- The paper's source stabilization is tensoring with the rank-one object
in the literal unary chart. -/
theorem mayZeroSectionGamma_actH_rankOne_tensor (X : SmashPow.PtSSet.{1}) (q : ℕ) :
    actH (ULift.{1} ℤ) (mayZeroSectionGamma X) (mayZeroSectionGamma_isSpecial X) (mayZeroSectionGammaRankOneVertex X) q ≫
      SSet.homologyMap (mayZeroSectionGammaUnaryIso X).hom liftedIntegerCoefficient q =
    SSet.homologyMap (mayZeroSectionGammaUnaryIso X).hom liftedIntegerCoefficient q ≫
      SSet.homologyMap (tensorRightK (perm X)
        ((selfEqDiscreteFixedSmash X).obEquiv.symm ⟨1, PUnit.unit⟩)).singNerveMap
        liftedIntegerCoefficient q :=
  mayActH_tensorRightK_of_iso (perm X) (ULift.{1} ℤ) (mayZeroSectionGamma_isSpecial X)
    (mayZeroSectionLabelIso X) ((selfEqDiscreteFixedSmash X).obEquiv.symm ⟨1, PUnit.unit⟩) q

end StableAdams.EvenPicardSpectrum
