module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionProjection
public import StableAdams.AlgebraicTopology.Picard.Even.RankMap
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.FiberDiagramFunctor
public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.RelativeNerveComparison
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.NormalizationNaturality
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.BaseFunctor
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.WeakUnitCounit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

open StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse

private abbrev underlying (A : GammaSpace.{u}) : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} :=
  A.obj ⋙ PtSSet.toSSet

private theorem killZero {X : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}} {A : GammaSpace.{u}}
    (f : X ⟶ underlying A) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ)
    (x : (X.obj n).obj K) (hx : x ∈ (GammaNormalize.zeroSub X n).obj K) :
    (f.app n).app K x = ((A.obj.obj n).obj K).point := by
  obtain ⟨y, rfl⟩ := hx
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)) K) y
  change (f.app n).app K ((X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)).app K y) =
    ((A.obj.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)).app K).toFun
      ((f.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).app K y) at h
  rw [h, (A.property K).elim ((f.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).app K y)
    ((A.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj K).point]
  exact ((A.obj.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero n)).app K).map_point

/-- Normalization descends a strict diagram map to an already reduced pointed diagram. -/
def normalizeTo {X : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}} {A : GammaSpace.{u}}
    (f : X ⟶ underlying A) : GammaNormalize.normalize X ⟶ A :=
  ObjectProperty.homMk
    { app n := collDesc (f.app n) (killZero f n)
      naturality n m d := NatTrans.ext (funext fun K ↦ Pointed.Hom.ext (funext fun x ↦ by
        induction x using Quotient.inductionOn with
        | h x =>
          cases x with
          | none => exact ((A.obj.map d).app K).map_point.symm
          | some x =>
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality d) K) x)) }

@[reassoc]
theorem quotient_normalizeTo {X : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}} {A : GammaSpace.{u}}
    (f : X ⟶ underlying A) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (GammaNormalize.quotientMap X).app n ≫ PtSSet.toSSet.map ((normalizeTo f).hom.app n) =
      f.app n :=
  coll_collDesc (f.app n) (killZero f n)

theorem normalizeTo_levelWeak {X : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}} {A : GammaSpace.{u}}
    (f : X ⟶ underlying A) (hf : ∀ n, SSetW.IsWeakEquivalence (f.app n)) :
    GammaSpace.IsLevelWeakEquivalence (normalizeTo f).hom := by
  have hpt : IsIso (SignedWordHammockDiagram.ThmA.toPt ((underlying A).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0))) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro K
    apply (isIso_iff_bijective _).2
    exact ⟨fun a b _ ↦ (A.property K).elim a b, fun y ↦
      ⟨((A.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj K).point,
        StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.Collapse.d0_eq _ _⟩⟩
  let := hpt
  have hX : SignedWordHammockDiagram.ThmA.WContr (X.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) :=
    SignedWordHammockDiagram.ThmA.wcontr_of_weak _ (hf _) (SSetW.isWeakEquivalence_of_isIso _)
  intro n
  refine SSetW.IsWeakEquivalence.of_comp_right (GammaNormalize.quotientMap_weak X hX n) ?_
  exact (quotient_normalizeTo f n).symm ▸ hf n

section

variable (A : GammaSpace.{u})

private abbrev baseIn : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ CoCart.FinS.{u} := finPtOfGamma ⋙ AsSmall.up

abbrev rectifiedTotalDiagram : CoCart.FinS.{u} ⥤ SSet.{u} :=
  PicardOverBase.base ⋙ underlying A

abbrev rectifiedTotal := RelNerve.RN (rectifiedTotalDiagram A)

abbrev rectifiedProjection : rectifiedTotal A ⟶ CoCart.NFin.{u} :=
  RelNerve.proj (rectifiedTotalDiagram A)

abbrev rectifiedGamma : GammaSpace.{u} := PicardGamma.gamma (rectifiedProjection A)

def counitOnFinitePointed : PicardGamma.diagram (rectifiedProjection A) ⟶ underlying A :=
  Functor.whiskerLeft baseIn (CommaRect.counit (rectifiedTotalDiagram A))

variable {Z : SSet.{u}} (π : Z ⟶ CoCart.NFin.{u})

def augmentationOfSpan (a : Over.mk π ⟶ Over.mk (rectifiedProjection A)) :
    PicardGamma.gamma π ⟶ A :=
  normalizeTo ((PicardOverBase.rawFunctor.map a) ≫ counitOnFinitePointed A)

theorem augmentationOfSpan_levelWeak
    (a : Over.mk π ⟶ Over.mk (rectifiedProjection A))
    (ha : CommaRect.IsWL π (rectifiedProjection A) a.left (Over.w a)) :
    GammaSpace.IsLevelWeakEquivalence (augmentationOfSpan A π a).hom := by
  apply normalizeTo_levelWeak
  intro n
  exact (ha (baseIn.obj n)).comp
    (CommaRect.counit_weak (rectifiedTotalDiagram A) (baseIn.obj n))

abbrev operatorBarProjection : OpRec.TB (rectifiedTotalDiagram A) ⟶ CoCart.NFin.{u} :=
  OpRec.tproj (OpRec.ofFunctor (rectifiedTotalDiagram A))

def operatorBarToTotal : Over.mk (operatorBarProjection A) ⟶ Over.mk (rectifiedProjection A) :=
  Over.homMk (OpRec.beta (rectifiedTotalDiagram A)) (OpRec.beta_proj (rectifiedTotalDiagram A))

end

variable (A : GammaSpace.{1}) (p : ℕ) [Fact p.Prime]

abbrev picardCoreProjection :=
  InvertiblePresentation.projection (presentation p) (monoidalPresentation p)

def mapOfTotal {Z : SSet.{1}} (π : Z ⟶ CoCart.NFin.{1})
    (F : Over.mk π ⟶ Over.mk (picardCoreProjection p)) :
    PicardGamma.gamma π ⟶ picardGamma p :=
  GammaNormalize.normalizeMap (PicardOverBase.rawFunctor.{1}.map F)

@[reassoc]
theorem mapOfTotal_quotient {Z : SSet.{1}} (π : Z ⟶ CoCart.NFin.{1})
    (F : Over.mk π ⟶ Over.mk (picardCoreProjection p)) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (GammaNormalize.quotientMap (PicardGamma.diagram π)).app n ≫
        PtSSet.toSSet.map ((mapOfTotal p π F).hom.app n) =
      (PicardOverBase.rawFunctor.{1}.map F).app n ≫
        (GammaNormalize.quotientMap (PicardGamma.diagram (picardCoreProjection p))).app n :=
  GammaNormalize.quotient_natural (PicardOverBase.rawFunctor.{1}.map F) n

/-- The remaining suspension-family construction has these fixed source and target. -/
abbrev SuspensionFamily :=
  Over.mk (rectifiedProjection A) ⟶ Over.mk (picardCoreProjection p)

end StableAdams.EvenPicardSpectrum.MayRectification

namespace StableAdams.EvenPicardSpectrum

open MayRectification StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

abbrev mayZeroSectionGamma (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{1}) : GammaSpace.{1} :=
  (mayRigSObjK (selfEqFixedSmash X)).X.zeroGamma

abbrev labelMay (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{1}) : GammaSpace.{1} := (BGX X).G.E

def mayZeroSectionLabelIso (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{1}) : mayZeroSectionGamma X ≅ labelMay X :=
  zeroIsoX X

end StableAdams.EvenPicardSpectrum
