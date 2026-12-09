module

public import Mathlib.CategoryTheory.Monoidal.DayConvolution.Closed
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Closed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SymmetricSequence
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Braided

@[expose] public section

/-!
# Day convolution of symmetric sequences is closed
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor DayConvolution

local notation "𝔽" => FiniteBijection


instance : HasLimits PointedSSet.{u} := inferInstance

instance : HasLimitsOfSize.{0, 0} PointedSSet.{u} := hasLimitsOfSizeShrink.{0, 0, u, u} _

variable (X : SymmetricSequence.{u})

/-- The end diagram `c ↦ (j, j') ↦ Map_*(X_j, G_{j' ⊗ c})`. -/
noncomputable abbrev ihomDiag : (𝔽 ⥤ PointedSSet.{u}) ⥤ 𝔽 ⥤ 𝔽ᵒᵖ ⥤ 𝔽 ⥤ PointedSSet.{u} :=
  dayConvolutionInternalHomDiagramFunctor X.functor

/-- The internal hom functor on underlying functors: `G ↦ (c ↦ end of the diagram)`. -/
noncomputable def ihomFun : (𝔽 ⥤ PointedSSet.{u}) ⥤ (𝔽 ⥤ PointedSSet.{u}) :=
  ihomDiag X ⋙ (Functor.whiskeringRight _ _ _).obj (endFunctor _ _)

/-- The end data exhibiting `ihomFun X G` as the Day internal hom. -/
noncomputable def ihomData (G : 𝔽 ⥤ PointedSSet.{u}) :
    DayConvolutionInternalHom X.functor G ((ihomFun X).obj G) where
  π c j := end_.π _ j
  hπ c i j f := end_.condition _ f
  isLimitWedge c := Multifork.IsLimit.mk _
    (fun E => end_.lift (fun (j : 𝔽) => E.ι j) (fun (i j : 𝔽) g => Wedge.condition E g))
    (fun E (j : 𝔽) => end_.lift_π _ _ j)
    (fun E m hm => end_.hom_ext (fun (j : 𝔽) => by
      erw [end_.lift_π]; exact hm j))
  map_comp_π f j := end_.map_π _ j

lemma ihomData_map {G G' : 𝔽 ⥤ PointedSSet.{u}} (f : G ⟶ G') :
    (ihomData X G).map f (ihomData X G') = (ihomFun X).map f := by
  ext c : 2
  apply end_.hom_ext
  intro j
  exact (DayConvolutionInternalHom.map_app_comp_π (ihomData X G) f (ihomData X G') c j).trans
    (end_.map_π (((ihomDiag X).map f).app c) j).symm

/-- The Day convolution data of `X ⊗ G` on underlying functors. -/
@[reducible]
noncomputable def conv (G : 𝔽 ⥤ PointedSSet.{u}) : DayConvolution X.functor G :=
  LawfulDayConvolutionMonoidalCategoryStruct.convolution 𝔽 PointedSSet.{u}
    (𝔽 ⊛⥤ PointedSSet.{u}) X (DayFunctor.mk G)

lemma conv_unit (D : SymmetricSequence.{u}) :
    (conv X D.functor).unit = DayFunctor.η X D := rfl

lemma conv_convolution (D : SymmetricSequence.{u}) :
    (conv X D.functor).convolution = (X ⊗ D).functor := rfl

lemma whiskerLeft_natTrans_eq {D D' : SymmetricSequence.{u}} (f : D ⟶ D') :
    letI := conv X D.functor; letI := conv X D'.functor
    (X ◁ f).natTrans = DayConvolution.map (𝟙 X.functor) f.natTrans := by
  letI := conv X D.functor; letI := conv X D'.functor
  apply Functor.hom_ext_of_isLeftKanExtension (X ⊗ D).functor (DayFunctor.η X D)
  refine NatTrans.ext (funext fun ⟨x, y⟩ => ?_)
  have h := DayConvolution.unit_app_map_app (F := X.functor) (G := D.functor)
    (𝟙 X.functor) f.natTrans x y
  rw [conv_unit, conv_unit] at h
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj]
  erw [DayFunctor.η_app_comp_whiskerLeft_natTrans_app, h]
  simp only [NatTrans.id_app, id_tensorHom]
  rfl

/-- The internal hom of symmetric sequences. -/
noncomputable def ihomSeq : SymmetricSequence.{u} ⥤ SymmetricSequence.{u} :=
  (DayFunctor.equiv 𝔽 PointedSSet.{u}).functor ⋙ ihomFun X ⋙
    (DayFunctor.equiv 𝔽 PointedSSet.{u}).inverse

lemma ihomSeq_obj_functor (G : SymmetricSequence.{u}) :
    ((ihomSeq X).obj G).functor = (ihomFun X).obj G.functor := rfl

lemma ihomSeq_map_natTrans {G G' : SymmetricSequence.{u}} (f : G ⟶ G') :
    ((ihomSeq X).map f).natTrans = (ihomFun X).map f.natTrans := rfl

/-- Unit component: coevaluation `D ⟶ [X, X ⊗ D]`. -/
noncomputable def dayUnitApp (D : SymmetricSequence.{u}) : D ⟶ (ihomSeq X).obj (X ⊗ D) :=
  ⟨@DayConvolutionInternalHom.coev_app _ _ _ _ _ _ _ _ _ _ (conv X D.functor)
    (ihomData X (X ⊗ D).functor)⟩

/-- Counit component: evaluation `X ⊗ [X, G] ⟶ G`. -/
noncomputable def dayCounitApp (G : SymmetricSequence.{u}) : X ⊗ (ihomSeq X).obj G ⟶ G :=
  ⟨@DayConvolutionInternalHom.ev_app _ _ _ _ _ _ _ _ _ _ (conv X ((ihomFun X).obj G.functor))
    (ihomData X G.functor)⟩

lemma dayUnitApp_natTrans (D : SymmetricSequence.{u}) :
    (dayUnitApp X D).natTrans = @DayConvolutionInternalHom.coev_app _ _ _ _ _ _ _ _ _ _
      (conv X D.functor) (ihomData X (X ⊗ D).functor) := rfl

lemma dayCounitApp_natTrans (G : SymmetricSequence.{u}) :
    (dayCounitApp X G).natTrans = @DayConvolutionInternalHom.ev_app _ _ _ _ _ _ _ _ _ _
      (conv X ((ihomFun X).obj G.functor)) (ihomData X G.functor) := rfl

lemma dayUnit_naturality {D D' : SymmetricSequence.{u}} (f : D ⟶ D') :
    f ≫ dayUnitApp X D' = dayUnitApp X D ≫ (ihomSeq X).map (X ◁ f) := by
  ext1
  letI := conv X D.functor; letI := conv X D'.functor
  change f.natTrans ≫ (ihomData X (X ⊗ D').functor).coev_app =
    (ihomData X (X ⊗ D).functor).coev_app ≫ (ihomFun X).map (X ◁ f).natTrans
  rw [DayConvolutionInternalHom.coev_naturality_app (ihomData X (X ⊗ D).functor)
    f.natTrans (ihomData X (X ⊗ D').functor)]
  refine congrArg (CategoryStruct.comp _) ?_
  rw [whiskerLeft_natTrans_eq]
  exact ihomData_map X _

lemma dayCounit_naturality {G G' : SymmetricSequence.{u}} (f : G ⟶ G') :
    X ◁ (ihomSeq X).map f ≫ dayCounitApp X G' = dayCounitApp X G ≫ f := by
  ext1
  letI := conv X ((ihomFun X).obj G.functor); letI := conv X ((ihomFun X).obj G'.functor)
  change (X ◁ (ihomSeq X).map f).natTrans ≫ (ihomData X G'.functor).ev_app =
    (ihomData X G.functor).ev_app ≫ f.natTrans
  letI : DayConvolution X.functor ((ihomSeq X).obj G).functor := conv X _
  letI : DayConvolution X.functor ((ihomSeq X).obj G').functor := conv X _
  rw [whiskerLeft_natTrans_eq, ihomSeq_map_natTrans, ← ihomData_map]
  exact DayConvolutionInternalHom.ev_naturality_app _ _ _

lemma dayLeftTriangle (D : SymmetricSequence.{u}) :
    X ◁ dayUnitApp X D ≫ dayCounitApp X (X ⊗ D) = 𝟙 _ := by
  ext1
  letI := conv X D.functor; letI := conv X ((ihomFun X).obj (X ⊗ D).functor)
  change (X ◁ dayUnitApp X D).natTrans ≫ (ihomData X (X ⊗ D).functor).ev_app = 𝟙 _
  letI : DayConvolution X.functor ((ihomSeq X).obj (X ⊗ D)).functor := conv X _
  rw [whiskerLeft_natTrans_eq, dayUnitApp_natTrans]
  exact DayConvolutionInternalHom.left_triangle_components _ _

lemma dayRightTriangle (G : SymmetricSequence.{u}) :
    dayUnitApp X ((ihomSeq X).obj G) ≫ (ihomSeq X).map (dayCounitApp X G) = 𝟙 _ := by
  ext1
  letI := conv X ((ihomFun X).obj G.functor)
  change (ihomData X (X ⊗ (ihomSeq X).obj G).functor).coev_app ≫
    (ihomFun X).map (ihomData X G.functor).ev_app = 𝟙 _
  letI : DayConvolution X.functor ((ihomSeq X).obj G).functor := conv X _
  rw [← ihomData_map]
  exact DayConvolutionInternalHom.right_triangle_components _ _ _

private lemma unit_naturality_gen
    (H : SymmetricSequence.{u} → SymmetricSequence.{u} ⥤ SymmetricSequence.{u})
    (η : ∀ X D : SymmetricSequence.{u}, D ⟶ (H X).obj (X ⊗ D))
    (hη : ∀ (X : SymmetricSequence.{u}) {D D' : SymmetricSequence.{u}} (f : D ⟶ D'),
      f ≫ η X D' = η X D ≫ (H X).map (X ◁ f))
    (X : SymmetricSequence.{u}) ⦃D D' : SymmetricSequence.{u}⦄ (f : D ⟶ D') :
    @CategoryStruct.comp _ _ _ _ ((tensorLeft X ⋙ H X).obj D') ((𝟭 _).map f) (η X D') =
      @CategoryStruct.comp _ _ ((𝟭 _).obj D) ((tensorLeft X ⋙ H X).obj D)
        ((tensorLeft X ⋙ H X).obj D') (η X D) ((tensorLeft X ⋙ H X).map f) :=
  hη X f

private lemma left_triangle_gen
    (H : SymmetricSequence.{u} → SymmetricSequence.{u} ⥤ SymmetricSequence.{u})
    (η : ∀ X D : SymmetricSequence.{u}, D ⟶ (H X).obj (X ⊗ D))
    (hη : ∀ (X : SymmetricSequence.{u}) {D D' : SymmetricSequence.{u}} (f : D ⟶ D'),
      f ≫ η X D' = η X D ≫ (H X).map (X ◁ f))
    (ε : ∀ X G : SymmetricSequence.{u}, X ⊗ (H X).obj G ⟶ G)
    (hε : ∀ (X : SymmetricSequence.{u}) {G G' : SymmetricSequence.{u}} (f : G ⟶ G'),
      X ◁ (H X).map f ≫ ε X G' = ε X G ≫ f)
    (h : ∀ X D : SymmetricSequence.{u}, X ◁ η X D ≫ ε X (X ⊗ D) = 𝟙 _)
    (X : SymmetricSequence.{u}) :
    Functor.whiskerRight
        ({ app := η X, naturality := unit_naturality_gen H η hη X } :
          𝟭 _ ⟶ tensorLeft X ⋙ H X)
        (tensorLeft X) ≫
      (Functor.associator (tensorLeft X) (H X) (tensorLeft X)).hom ≫
      Functor.whiskerLeft (tensorLeft X)
        ({ app := ε X, naturality := fun _ _ f => hε X f } : H X ⋙ tensorLeft X ⟶ 𝟭 _) =
      NatTrans.id (𝟭 _ ⋙ tensorLeft X) := by
  refine NatTrans.ext (funext fun D => ?_)
  simpa using h X D

private lemma right_triangle_gen
    (H : SymmetricSequence.{u} → SymmetricSequence.{u} ⥤ SymmetricSequence.{u})
    (η : ∀ X D : SymmetricSequence.{u}, D ⟶ (H X).obj (X ⊗ D))
    (hη : ∀ (X : SymmetricSequence.{u}) {D D' : SymmetricSequence.{u}} (f : D ⟶ D'),
      f ≫ η X D' = η X D ≫ (H X).map (X ◁ f))
    (ε : ∀ X G : SymmetricSequence.{u}, X ⊗ (H X).obj G ⟶ G)
    (hε : ∀ (X : SymmetricSequence.{u}) {G G' : SymmetricSequence.{u}} (f : G ⟶ G'),
      X ◁ (H X).map f ≫ ε X G' = ε X G ≫ f)
    (h : ∀ X G : SymmetricSequence.{u}, η X ((H X).obj G) ≫ (H X).map (ε X G) = 𝟙 _)
    (X : SymmetricSequence.{u}) :
    Functor.whiskerLeft (H X)
        ({ app := η X, naturality := unit_naturality_gen H η hη X } :
          𝟭 _ ⟶ tensorLeft X ⋙ H X) ≫
      (Functor.associator (H X) (tensorLeft X) (H X)).inv ≫
      Functor.whiskerRight
        ({ app := ε X, naturality := fun _ _ f => hε X f } : H X ⋙ tensorLeft X ⟶ 𝟭 _)
        (H X) =
      NatTrans.id (H X ⋙ 𝟭 _) := by
  refine NatTrans.ext (funext fun G => ?_)
  simpa using h X G

/-- `X ⊗ - ⊣ [X, -]` for Day convolution of symmetric sequences. -/
noncomputable def daySeqAdj : tensorLeft X ⊣ ihomSeq X :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := dayUnitApp X
          naturality := unit_naturality_gen ihomSeq dayUnitApp dayUnit_naturality X }
      counit := { app := dayCounitApp X, naturality := fun _ _ f => dayCounit_naturality X f }
      left_triangle := left_triangle_gen ihomSeq dayUnitApp dayUnit_naturality dayCounitApp
        dayCounit_naturality dayLeftTriangle X
      right_triangle := right_triangle_gen ihomSeq dayUnitApp dayUnit_naturality dayCounitApp
        dayCounit_naturality dayRightTriangle X }

noncomputable instance : MonoidalClosed SymmetricSequence.{u} where
  closed X := { rightAdj := ihomSeq X, adj := daySeqAdj X }

/-- Day convolution preserves colimits (of every size) in the left variable. -/
instance tensorLeft_preservesColimitsOfSize (Y : SymmetricSequence.{u}) :
    PreservesColimitsOfSize (tensorLeft Y) :=
  (daySeqAdj Y).leftAdjoint_preservesColimits

/-- Day convolution preserves colimits (of every size) in the right variable. -/
instance tensorRight_preservesColimitsOfSize (Y : SymmetricSequence.{u}) :
    PreservesColimitsOfSize (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

end StableAdams.SectionedFibrationClassification.SymSp
