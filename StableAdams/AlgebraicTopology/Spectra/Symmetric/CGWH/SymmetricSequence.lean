module

public import Mathlib.CategoryTheory.Monoidal.DayConvolution.Closed
public import Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor
public import StableAdams.CategoryTheory.FiniteBijection.Basic
public import StableAdams.Topology.Category.CGWH.Pointed.MonoidalClosed
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
public import StableAdams.CategoryTheory.Monoidal.DayConvolution.Braided
public import StableAdams.Topology.Category.CGWH.Pointed.Colimits
public import StableAdams.Topology.Category.CGWH.Pointed.Limits

@[expose] public section

/-!
# Symmetric sequences of pointed CGWH spaces and their Day convolution

`TopSymSeq.{u} := FiniteBijection ⊛⥤ PtCGWH.{u}`: functors from the finite-bijection groupoid to
pointed CGWH spaces (`E_n` with based `Σ_n`-actions), with Mathlib's Day convolution along the block
sum, instantiated at `V = PtCGWH.{u}` (colimits: `TopSp.Colimits`; smash preserves colimits in each
variable since it has the right adjoint `Map_*`). It is symmetric monoidal
(`DayFunctor.symmetricCategory`) and closed: the internal hom is the end
`[X, G]_c = ∫_j Map_*(X_j, G_{j ⊗ c})` (Mathlib `DayConvolutionInternalHom`).
-/

universe u

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.TopSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra PtCGWH
open scoped DayFunctor DayConvolution

/-- Smashing with a fixed pointed CGWH space is a left adjoint, so preserves all colimits. -/
instance ptCGWH_tensorLeft_preservesColimitsOfSize (X : PtCGWH.{u}) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

instance ptCGWH_tensorRight_preservesColimitsOfSize (X : PtCGWH.{u}) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- **Symmetric sequences of pointed CGWH spaces** with Day convolution. -/
abbrev TopSymSeq := FiniteBijection ⊛⥤ PtCGWH.{u}

namespace TopSymSeq

open scoped ExternalProduct

instance hasDayConvolution (F G : FiniteBijection ⥤ PtCGWH.{u}) :
    (tensor FiniteBijection).HasPointwiseLeftKanExtension (F ⊠ G) :=
  inferInstance

instance hasDayConvolutionUnit :
    (Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ PtCGWH.{u}) :=
  inferInstance

instance preservesTensorLeft (v : PtCGWH.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape (CostructuredArrow (tensor FiniteBijection) d) (tensorLeft v) :=
  inferInstance

instance preservesTensorRight (v : PtCGWH.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape (CostructuredArrow (tensor FiniteBijection) d) (tensorRight v) :=
  inferInstance

instance preservesUnitTensorLeft (v : PtCGWH.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection) d) (tensorLeft v) :=
  inferInstance

instance preservesUnitTensorRight (v : PtCGWH.{u}) (d : FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection) d) (tensorRight v) :=
  inferInstance

instance preservesProdUnitTensorRight (v : PtCGWH.{u}) (d : FiniteBijection × FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 FiniteBijection).prod <| Functor.fromPUnit.{0} <| 𝟙_ FiniteBijection) d)
      (tensorRight v) :=
  inferInstance

instance preservesTensorProdTensorRight (v : PtCGWH.{u}) (d : FiniteBijection × FiniteBijection) :
    Limits.PreservesColimitsOfShape
      (CostructuredArrow ((tensor FiniteBijection).prod (𝟭 FiniteBijection)) d) (tensorRight v) :=
  inferInstance

end TopSymSeq

local notation "𝔽" => FiniteBijection


variable (X : TopSymSeq.{u})

/-- The end diagram `c ↦ (j, j') ↦ Map_*(X_j, G_{j' ⊗ c})`. -/
noncomputable abbrev ihomDiag : (𝔽 ⥤ PtCGWH.{u}) ⥤ 𝔽 ⥤ 𝔽ᵒᵖ ⥤ 𝔽 ⥤ PtCGWH.{u} :=
  dayConvolutionInternalHomDiagramFunctor X.functor

/-- The internal hom functor on underlying functors: `G ↦ (c ↦ end of the diagram)`. -/
noncomputable def ihomFun : (𝔽 ⥤ PtCGWH.{u}) ⥤ (𝔽 ⥤ PtCGWH.{u}) :=
  ihomDiag X ⋙ (Functor.whiskeringRight _ _ _).obj (endFunctor _ _)

/-- The end data exhibiting `ihomFun X G` as the Day internal hom. -/
noncomputable def ihomData (G : 𝔽 ⥤ PtCGWH.{u}) :
    DayConvolutionInternalHom X.functor G ((ihomFun X).obj G) where
  π c j := end_.π _ j
  hπ c i j f := end_.condition _ f
  isLimitWedge c := Multifork.IsLimit.mk _
    (fun E => end_.lift (fun (j : 𝔽) => E.ι j) (fun (i j : 𝔽) g => Wedge.condition E g))
    (fun E (j : 𝔽) => end_.lift_π _ _ j)
    (fun E m hm => end_.hom_ext (fun (j : 𝔽) => by
      erw [end_.lift_π]; exact hm j))
  map_comp_π f j := end_.map_π _ j

lemma ihomData_map {G G' : 𝔽 ⥤ PtCGWH.{u}} (f : G ⟶ G') :
    (ihomData X G).map f (ihomData X G') = (ihomFun X).map f := by
  ext c : 2
  apply end_.hom_ext
  intro j
  exact (DayConvolutionInternalHom.map_app_comp_π (ihomData X G) f (ihomData X G') c j).trans
    (end_.map_π (((ihomDiag X).map f).app c) j).symm

/-- The Day convolution data of `X ⊗ G` on underlying functors. -/
@[reducible]
noncomputable def conv (G : 𝔽 ⥤ PtCGWH.{u}) : DayConvolution X.functor G :=
  LawfulDayConvolutionMonoidalCategoryStruct.convolution 𝔽 PtCGWH.{u}
    (𝔽 ⊛⥤ PtCGWH.{u}) X (DayFunctor.mk G)

lemma conv_unit (D : TopSymSeq.{u}) :
    (conv X D.functor).unit = DayFunctor.η X D := rfl

lemma conv_convolution (D : TopSymSeq.{u}) :
    (conv X D.functor).convolution = (X ⊗ D).functor := rfl

lemma whiskerLeft_natTrans_eq {D D' : TopSymSeq.{u}} (f : D ⟶ D') :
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
noncomputable def ihomSeq : TopSymSeq.{u} ⥤ TopSymSeq.{u} :=
  (DayFunctor.equiv 𝔽 PtCGWH.{u}).functor ⋙ ihomFun X ⋙
    (DayFunctor.equiv 𝔽 PtCGWH.{u}).inverse

lemma ihomSeq_obj_functor (G : TopSymSeq.{u}) :
    ((ihomSeq X).obj G).functor = (ihomFun X).obj G.functor := rfl

lemma ihomSeq_map_natTrans {G G' : TopSymSeq.{u}} (f : G ⟶ G') :
    ((ihomSeq X).map f).natTrans = (ihomFun X).map f.natTrans := rfl

/-- Unit component: coevaluation `D ⟶ [X, X ⊗ D]`. -/
noncomputable def dayUnitApp (D : TopSymSeq.{u}) : D ⟶ (ihomSeq X).obj (X ⊗ D) :=
  ⟨@DayConvolutionInternalHom.coev_app _ _ _ _ _ _ _ _ _ _ (conv X D.functor)
    (ihomData X (X ⊗ D).functor)⟩

/-- Counit component: evaluation `X ⊗ [X, G] ⟶ G`. -/
noncomputable def dayCounitApp (G : TopSymSeq.{u}) : X ⊗ (ihomSeq X).obj G ⟶ G :=
  ⟨@DayConvolutionInternalHom.ev_app _ _ _ _ _ _ _ _ _ _ (conv X ((ihomFun X).obj G.functor))
    (ihomData X G.functor)⟩

lemma dayUnitApp_natTrans (D : TopSymSeq.{u}) :
    (dayUnitApp X D).natTrans = @DayConvolutionInternalHom.coev_app _ _ _ _ _ _ _ _ _ _
      (conv X D.functor) (ihomData X (X ⊗ D).functor) := rfl

lemma dayCounitApp_natTrans (G : TopSymSeq.{u}) :
    (dayCounitApp X G).natTrans = @DayConvolutionInternalHom.ev_app _ _ _ _ _ _ _ _ _ _
      (conv X ((ihomFun X).obj G.functor)) (ihomData X G.functor) := rfl

lemma dayUnit_naturality {D D' : TopSymSeq.{u}} (f : D ⟶ D') :
    f ≫ dayUnitApp X D' = dayUnitApp X D ≫ (ihomSeq X).map (X ◁ f) := by
  ext1
  letI := conv X D.functor; letI := conv X D'.functor
  change f.natTrans ≫ (ihomData X (X ⊗ D').functor).coev_app =
    (ihomData X (X ⊗ D).functor).coev_app ≫ (ihomFun X).map (X ◁ f).natTrans
  rw [DayConvolutionInternalHom.coev_naturality_app (ihomData X (X ⊗ D).functor)
    f.natTrans (ihomData X (X ⊗ D').functor)]
  congr 1
  rw [whiskerLeft_natTrans_eq]
  exact ihomData_map X _

lemma dayCounit_naturality {G G' : TopSymSeq.{u}} (f : G ⟶ G') :
    X ◁ (ihomSeq X).map f ≫ dayCounitApp X G' = dayCounitApp X G ≫ f := by
  ext1
  letI := conv X ((ihomFun X).obj G.functor); letI := conv X ((ihomFun X).obj G'.functor)
  change (X ◁ (ihomSeq X).map f).natTrans ≫ (ihomData X G'.functor).ev_app =
    (ihomData X G.functor).ev_app ≫ f.natTrans
  letI : DayConvolution X.functor ((ihomSeq X).obj G).functor := conv X _
  letI : DayConvolution X.functor ((ihomSeq X).obj G').functor := conv X _
  rw [whiskerLeft_natTrans_eq, ihomSeq_map_natTrans, ← ihomData_map]
  exact DayConvolutionInternalHom.ev_naturality_app _ _ _

lemma dayLeftTriangle (D : TopSymSeq.{u}) :
    X ◁ dayUnitApp X D ≫ dayCounitApp X (X ⊗ D) = 𝟙 _ := by
  ext1
  letI := conv X D.functor; letI := conv X ((ihomFun X).obj (X ⊗ D).functor)
  change (X ◁ dayUnitApp X D).natTrans ≫ (ihomData X (X ⊗ D).functor).ev_app = 𝟙 _
  letI : DayConvolution X.functor ((ihomSeq X).obj (X ⊗ D)).functor := conv X _
  rw [whiskerLeft_natTrans_eq, dayUnitApp_natTrans]
  exact DayConvolutionInternalHom.left_triangle_components _ _

lemma dayRightTriangle (G : TopSymSeq.{u}) :
    dayUnitApp X ((ihomSeq X).obj G) ≫ (ihomSeq X).map (dayCounitApp X G) = 𝟙 _ := by
  ext1
  letI := conv X ((ihomFun X).obj G.functor)
  change (ihomData X (X ⊗ (ihomSeq X).obj G).functor).coev_app ≫
    (ihomFun X).map (ihomData X G.functor).ev_app = 𝟙 _
  letI : DayConvolution X.functor ((ihomSeq X).obj G).functor := conv X _
  rw [← ihomData_map]
  exact DayConvolutionInternalHom.right_triangle_components _ _ _

/-- `X ⊗ - ⊣ [X, -]` for Day convolution of symmetric sequences. -/
noncomputable def daySeqAdj : tensorLeft X ⊣ ihomSeq X :=
  Adjunction.mkOfUnitCounit
    { unit := { app := dayUnitApp X, naturality := fun _ _ f => dayUnit_naturality X f }
      counit := { app := dayCounitApp X, naturality := fun _ _ f => dayCounit_naturality X f }
      left_triangle := by
        refine NatTrans.ext (funext fun D => ?_)
        simpa using dayLeftTriangle X D
      right_triangle := by
        refine NatTrans.ext (funext fun G => ?_)
        simpa using dayRightTriangle X G }

noncomputable instance : MonoidalClosed TopSymSeq.{u} where
  closed X := { rightAdj := ihomSeq X, adj := daySeqAdj X }

/-- Day convolution preserves colimits (of every size) in the left variable. -/
instance tensorLeft_preservesColimitsOfSize (Y : TopSymSeq.{u}) :
    PreservesColimitsOfSize (tensorLeft Y) :=
  (daySeqAdj Y).leftAdjoint_preservesColimits

/-- Day convolution preserves colimits (of every size) in the right variable. -/
instance tensorRight_preservesColimitsOfSize (Y : TopSymSeq.{u}) :
    PreservesColimitsOfSize (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

end StableAdams.SectionedFibrationClassification.TopSp
