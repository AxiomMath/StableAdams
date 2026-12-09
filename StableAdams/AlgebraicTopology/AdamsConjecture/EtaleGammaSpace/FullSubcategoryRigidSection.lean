module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid sections of the full-domain algebraic Γ-space
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat

attribute [local irreducible] bisimplicialDiag

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (E0 : C.FullSubcategory ⥤ SSet.{v})

/-! ### Nerve-level identities of the rigid nerve functor -/

section nerve

variable {P} (hpt : P.BasepointFixed)

open StableAdams.SectionedFibrationClassification in
/-- `𝓕(𝐧)`-inclusions act by the rigid basepoint insertion. -/
theorem rigidNerve_incl {n : ℕ} (J : Fin n → ℕ) {S T : RigidSubset (Fin (n + 1)) 0} (h : S.carrier ⊆ T.carrier) :
    (rigidNerveFunctor P hpt J).map (RigidSubset.incl h) =
      (insSimpCoord P J hpt (nz S.carrier) (nz T.carrier)).diagHom := by
  show (rigCoord P hpt J _ _).diagHom = _
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · rw [rigCoord_F]; exact P.rigidMap_inclusion J s _
  · rw [rigCoord_L, insSimp_L]

open StableAdams.SectionedFibrationClassification in
/-- `𝓕(𝐧)`-retractions act by the rigid retraction. -/
theorem rigidNerve_retr {n : ℕ} (J : Fin n → ℕ) {S T : RigidSubset (Fin (n + 1)) 0} (h : T.carrier ⊆ S.carrier) :
    (rigidNerveFunctor P hpt J).map (RigidSubset.retr h) = (retrSimpCoord P J (nz_mono h)).diagHom := by
  show (rigCoord P hpt J _ _).diagHom = _
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · rw [rigCoord_F]; exact P.rigidMap_retraction J s _
  · rw [rigCoord_L, retrSimp_L]

/-- Insertions compose, on nerves. -/
theorem ins_comp_diag {n : ℕ} (J : Fin n → ℕ) {R S T : Finset (Fin n)} (hRS : R ⊆ S) :
    (insSimpCoord P J hpt R S).diagHom ≫ (insSimpCoord P J hpt S T).diagHom =
      (insSimpCoord P J hpt R T).diagHom := by
  rw [← SimplicialCoordFunctor.diagHom_comp]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · exact P.ins_comp J s hRS
  · show lift (fst _ _ ≫ _) ((insSimpCoord P J hpt R S).Φ s).L ≫ ((insSimpCoord P J hpt S T).Φ s).L = _
    rw [insSimp_L, insSimp_L, insSimp_L, lift_snd]

/-- The insertion of a subset into itself is the identity, on nerves. -/
theorem ins_self_diag {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    (insSimpCoord P J hpt R R).diagHom = 𝟙 _ := by
  rw [← SimplicialCoordFunctor.diagHom_id]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · exact P.ins_self J s R
  · rw [insSimp_L]; rfl

/-- Transport of an insertion along equalities of gradings and supports. -/
theorem ins_cast {n : ℕ} {J J' : Fin n → ℕ} (hJ : J = J') {R R' S S' : Finset (Fin n)} (hR : R = R')
    (hS : S = S') :
    (insSimpCoord P J hpt R S).diagHom ≫ eqToHom (by rw [hJ, hS] : rigN P J S = rigN P J' S') =
      eqToHom (by rw [hJ, hR] : rigN P J R = rigN P J' R') ≫ (insSimpCoord P J' hpt R' S').diagHom := by
  subst hJ hR hS
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end nerve

/-! ### Rigid sections on the full subcategory -/

section rigid

variable (hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))

/-- The rigid nerve `D_J^S` as an object of `C`. -/
noncomputable abbrev rigC {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : C.FullSubcategory := ⟨rigN P J S, hR J S⟩

/-- The retained support on nonzero parts is the nonzero part of the graded image. -/
lemma nz_imageRS {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    dI (vecI I) (toPtMap d) (nz U.carrier) = nz (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U).carrier :=
  (nz_rigidImage d I U.carrier).symm

/-- The transport of rigid nerves along the graded image. -/
lemma rigN_img {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    rigN P (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz U.carrier)) =
      rigN P (vecI (MonoidGamma.push d I)) (nz (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U).carrier) :=
  congrArg₂ (rigN P) (vecI_push d I) (nz_imageRS d I U)

variable {P} (hpt : P.BasepointFixed)

/-- The rigid nerve functor `S ↦ D_J^S` on `𝓕(𝐧)`, in `C`. -/
noncomputable abbrev rigidNerveC {n : ℕ} (J : Fin n → ℕ) :
    StableAdams.SectionedFibrationClassification.RigidSubset (Fin (n + 1)) 0 ⥤ C.FullSubcategory where
  obj S := rigC P C hR J (nz S.carrier)
  map f := ObjectProperty.homMk (X := rigC P C hR J (nz _)) (Y := rigC P C hR J (nz _))
    (rigCoord P hpt J (nz_mono f.le_src) (nz_mono f.le_tgt)).diagHom
  map_id S := ObjectProperty.hom_ext _ (rigCoord_diag_id hpt J _ _ _)
  map_comp f g := ObjectProperty.hom_ext _ (rigCoord_diag_comp hpt J _ _ _ _ (nz_inter f.supp g.supp) _ _)

/-- The rigid nerve functor on `C` is `rigidNerveFunctor`, on objects and on maps. -/
theorem rigidNerveC_obj {n : ℕ} (J : Fin n → ℕ) (S : StableAdams.SectionedFibrationClassification.RigidSubset (Fin (n + 1)) 0) :
    ((rigidNerveC C hR hpt J).obj S).obj = (rigidNerveFunctor P hpt J).obj S := rfl

theorem rigidNerveC_map {n : ℕ} (J : Fin n → ℕ) {S T : StableAdams.SectionedFibrationClassification.RigidSubset (Fin (n + 1)) 0} (f : S ⟶ T) :
    ((rigidNerveC C hR hpt J).map f).hom = (rigidNerveFunctor P hpt J).map f := rfl

theorem rigidNerveC_incl {n : ℕ} (J : Fin n → ℕ) {S T : StableAdams.SectionedFibrationClassification.RigidSubset (Fin (n + 1)) 0}
    (h : S.carrier ⊆ T.carrier) :
    ((rigidNerveC C hR hpt J).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl h)).hom =
      (insSimpCoord P J hpt (nz S.carrier) (nz T.carrier)).diagHom :=
  rigidNerve_incl hpt J h

theorem rigidNerveC_retr {n : ℕ} (J : Fin n → ℕ) {S T : StableAdams.SectionedFibrationClassification.RigidSubset (Fin (n + 1)) 0}
    (h : T.carrier ⊆ S.carrier) :
    ((rigidNerveC C hR hpt J).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr h)).hom =
      (retrSimpCoord P J (nz_mono h)).diagHom :=
  rigidNerve_retr hpt J h

/-- The rigid May lift `D_I^U ⟶ D_{d I}^{d_I(U)}`, transported to the graded image. -/
noncomputable def fdRigC {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    rigC P C hR (vecI I) (nz U.carrier) ⟶
      rigC P C hR (vecI (MonoidGamma.push d I)) (nz (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U).carrier) :=
  ObjectProperty.homMk (X := rigC P C hR (vecI I) (nz U.carrier))
    (Y := rigC P C hR (vecI (MonoidGamma.push d I)) (nz (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U).carrier))
    ((fdRigCoord P hpt (vecI I) (toPtMap d) (nz U.carrier)).diagHom ≫ eqToHom (rigN_img P d I U))

/-- Generic square manipulation (any category). -/
lemma sq_emb {𝒞 : Type*} [Category 𝒞] {a b c e' d x : 𝒞} {f : a ⟶ b} {t : b ⟶ c} {i' : c ⟶ e'}
    {i : a ⟶ d} {g : d ⟶ x} {j : b ⟶ x} {t' : x ⟶ e'}
    (h1 : f ≫ j = i ≫ g) (h2 : j ≫ t' = t ≫ i') : (f ≫ t) ≫ i' = i ≫ (g ≫ t') := by
  rw [Category.assoc, ← h2, ← Category.assoc, h1, Category.assoc]

/-- **The rigid sections** `E0(D_I^S)`, a functor on the whole rigid category `𝓕(𝐧)` (`rigidNerveFunctor`,
lifted to `C`, followed by `E0`). -/
noncomputable abbrev secC (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n ⥤ SSet.{v} where
  obj S := E0.obj (rigC P C hR (vecI I) (nz S.carrier))
  map f := E0.map ((rigidNerveC C hR hpt (vecI I)).map f)
  map_id S := (congrArg E0.map ((rigidNerveC C hR hpt (vecI I)).map_id S)).trans (E0.map_id _)
  map_comp f g := (congrArg E0.map ((rigidNerveC C hR hpt (vecI I)).map_comp f g)).trans (E0.map_comp _ _)

/-- The insertion of a rigid nerve into the full nerve, in `C`. -/
noncomputable def insCF {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) : rigC P C hR J R ⟶ fullC P C hD J :=
  ObjectProperty.homMk (insSimpCoord P J hpt R Finset.univ).diagHom

/-- The retraction of the full nerve onto a rigid nerve, in `C`. -/
noncomputable def retrCF {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) : fullC P C hD J ⟶ rigC P C hR J R :=
  ObjectProperty.homMk (retrSimpCoord P J (Finset.subset_univ R)).diagHom

lemma insCF_retrCF {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    insCF C hD hR hpt J R ≫ retrCF C hD hR J R = 𝟙 _ :=
  ObjectProperty.hom_ext _ (ins_retr_diag hpt J (Finset.subset_univ R))

lemma isIso_insCF {n : ℕ} (J : Fin n → ℕ) {R : Finset (Fin n)} (h : R = Finset.univ) :
    IsIso (insCF C hD hR hpt J R) := by
  subst h
  have e : insCF C hD hR hpt J Finset.univ = (ObjectProperty.isoMk _ (Iso.refl (rigN P J Finset.univ)) :
      rigC P C hR J Finset.univ ≅ fullC P C hD J).hom :=
    ObjectProperty.hom_ext _ (ins_self_diag hpt J Finset.univ)
  rw [e]; infer_instance

/-- The embedding `E0(D_I^S) ↪ E_I(𝐧)` into the unbased grading fiber. -/
noncomputable def embP (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) :
    (secC C E0 hR hpt n I).obj S ⟶ preFiber P C hD E0 n I :=
  E0.map (insCF C hD hR hpt (vecI I) (nz S.carrier)) ≫ (fiberIso P C hD E0 n I).hom

instance mono_embP (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) :
    Mono (embP C hD E0 hR hpt n I S) := by
  have : Mono (E0.map (insCF C hD hR hpt (vecI I) (nz S.carrier))) :=
    (SplitMono.mk _ (by rw [← E0.map_comp, insCF_retrCF, E0.map_id] :
      E0.map (insCF C hD hR hpt (vecI I) (nz S.carrier)) ≫ E0.map (retrCF C hD hR (vecI I) (nz S.carrier)) = 𝟙 _)).mono
  exact mono_comp' this inferInstance

instance isIso_embP_full (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    IsIso (embP C hD E0 hR hpt n I (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS n)) := by
  have : IsIso (insCF C hD hR hpt (vecI I) (nz (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS n).carrier)) :=
    isIso_insCF C hD hR hpt _ (by ext t; simp [nz, StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.fullRS])
  exact IsIso.comp_isIso' inferInstance inferInstance

theorem insCF_incl (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) {S T : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n}
    (h : S.carrier ⊆ T.carrier) :
    (rigidNerveC C hR hpt (vecI I)).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl h) ≫
      insCF C hD hR hpt (vecI I) (nz T.carrier) = insCF C hD hR hpt (vecI I) (nz S.carrier) := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, rigidNerveC_incl]
  exact ins_comp_diag hpt (vecI I) (nz_mono h)

theorem embP_incl (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) {S T : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n}
    (h : S.carrier ⊆ T.carrier) :
    (secC C E0 hR hpt n I).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl h) ≫ embP C hD E0 hR hpt n I T =
      embP C hD E0 hR hpt n I S :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fiberIso P C hD E0 n I).hom)
    ((E0.map_comp _ _).symm.trans (congrArg E0.map (insCF_incl C hD hR hpt n I h))))

/-- The rigid lift `d^E : E0(D_I^U) ⟶ E0(D_{d I}^{d_I(U)})`. -/
noncomputable def liftP {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    (secC C E0 hR hpt m I).obj U ⟶
      (secC C E0 hR hpt n (MonoidGamma.push d I)).obj (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U) :=
  E0.map (fdRigC C hR hpt d I U)

theorem fdRigC_ins {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    fdRigC C hR hpt d I U ≫ insCF C hD hR hpt (vecI (MonoidGamma.push d I))
        (nz (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U).carrier) =
      insCF C hD hR hpt (vecI I) (nz U.carrier) ≫ pieceC P C hD d I := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
  exact sq_emb (fdRig_incl hpt (toPtMap d) (nz U.carrier)) (ins_cast hpt (vecI_push d I) (nz_imageRS d I U) rfl)

/-- **The restricted lift and its inclusion square.** -/
theorem liftP_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    liftP C E0 hR hpt d I U ≫ embP C hD E0 hR hpt n _ (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U) =
      embP C hD E0 hR hpt m I U ≫ preFiberAct P C hD E0 d I := by
  rw [liftP, embP, embP, ← Category.assoc, ← E0.map_comp, fdRigC_ins, E0.map_comp, Category.assoc,
    ← fiberIso_act, Category.assoc]

omit hpt in
/-- Monotonicity of the graded image, with the subset types of `𝓕(𝐧)`. -/
lemma imageRS_mono {m n : ℕ} {d : FinPt.of m ⟶ FinPt.of n} {I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m}
    {U V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m} (h : U.carrier ⊆ V.carrier) :
    (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I U).carrier ⊆ (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I V).carrier :=
  StableAdams.SectionedFibrationClassification.rigidImage_mono h

include hD in
/-- **Direct/raising naturality of the lifts** (from the inclusion square, by monomorphism cancellation). -/
theorem liftP_raise {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    {U V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m} (h : U.carrier ⊆ V.carrier) :
    (secC C E0 hR hpt m I).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl h) ≫ liftP C E0 hR hpt d I V =
      liftP C E0 hR hpt d I U ≫
        (secC C E0 hR hpt n _).map (StableAdams.SectionedFibrationClassification.RigidSubset.incl (StableAdams.SectionedFibrationClassification.rigidImage_mono h)) := by
  refine (cancel_mono (embP C hD E0 hR hpt n _ (StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.imageRS d I V))).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (liftP_emb C hD E0 hR hpt d I V)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (embP_incl C hD E0 hR hpt m I h)).trans
      ((liftP_emb C hD E0 hR hpt d I U).symm.trans ((congrArg (_ ≫ ·)
        (embP_incl C hD E0 hR hpt n _ (imageRS_mono h))).symm.trans (Category.assoc _ _ _).symm)))))

/-- The lowering square of the nerve-level lifts, transported along the graded image. -/
theorem fdRig_lower_cast {m n : ℕ} {I : Fin m → ℕ} (d : PtMap m n) (hcs : ConstSymm P) {J' : Fin n → ℕ}
    (hJ : imgGrading I d = J') {R U : Finset (Fin m)} {R' U' : Finset (Fin n)}
    (hR' : dI I d R = R') (hU' : dI I d U = U') (hRU : R ⊆ U) (h' : R' ⊆ U')
    (eR : rigN P (imgGrading I d) (dI I d R) = rigN P J' R') (eU : rigN P (imgGrading I d) (dI I d U) = rigN P J' U') :
    (retrSimpCoord P I hRU).diagHom ≫ ((fdRigCoord P hpt I d R).diagHom ≫ eqToHom eR) =
      ((fdRigCoord P hpt I d U).diagHom ≫ eqToHom eU) ≫ (retrSimpCoord P J' h').diagHom := by
  subst hJ hR' hU'
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((fdRig_lower hpt d hcs hRU).trans
    (congrArg (· ≫ _) (Category.comp_id _).symm))

theorem fdRigC_hom {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    (U : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m) :
    (fdRigC C hR hpt d I U).hom = (fdRigCoord P hpt (vecI I) (toPtMap d) (nz U.carrier)).diagHom ≫
      eqToHom (rigN_img P d I U) := rfl

theorem fdRigC_lower (hcs : ConstSymm P) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    {U V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m} (h : V.carrier ⊆ U.carrier) :
    (rigidNerveC C hR hpt (vecI I)).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr h) ≫ fdRigC C hR hpt d I V =
      fdRigC C hR hpt d I U ≫ (rigidNerveC C hR hpt (vecI (MonoidGamma.push d I))).map
        (StableAdams.SectionedFibrationClassification.RigidSubset.retr (imageRS_mono h)) := by
  have e1 := rigidNerveC_retr C hR hpt (vecI I) h
  have e3 := rigidNerveC_retr C hR hpt (vecI (MonoidGamma.push d I)) (imageRS_mono (d := d) (I := I) h)
  have e2 := fdRig_lower_cast hpt (toPtMap d) hcs (vecI_push d I) (nz_imageRS d I V) (nz_imageRS d I U)
    (nz_mono h) (nz_mono (imageRS_mono h)) (rigN_img P d I V) (rigN_img P d I U)
  refine ObjectProperty.hom_ext _ ?_
  exact (congrArg (· ≫ (fdRigC C hR hpt d I V).hom) e1).trans
    (e2.trans (congrArg ((fdRigC C hR hpt d I U).hom ≫ ·) e3).symm)

/-- **Inverse/lowering naturality of the lifts** (grade-constant symmetry labels). -/
theorem liftP_lower (hcs : ConstSymm P) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec m)
    {U V : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS m} (h : V.carrier ⊆ U.carrier) :
    (secC C E0 hR hpt m I).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr h) ≫ liftP C E0 hR hpt d I V =
      liftP C E0 hR hpt d I U ≫
        (secC C E0 hR hpt n _).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr (StableAdams.SectionedFibrationClassification.rigidImage_mono h)) :=
  (E0.map_comp _ _).symm.trans ((congrArg E0.map (fdRigC_lower C hR hpt hcs d I h)).trans (E0.map_comp _ _))

/-! #### The compound result: rigid sections of the algebraic Γ-space -/

variable (hT : C ptSimp) (hE : ∀ k, Unique ((E0.obj (termC C hT)).obj k)) (hcs : ConstSymm P)

end rigid

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
