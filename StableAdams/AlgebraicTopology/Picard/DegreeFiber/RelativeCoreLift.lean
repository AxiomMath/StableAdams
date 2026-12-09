module

public import StableAdams.AlgebraicTopology.Picard.Spectrum.TotalSpace
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CocartesianFibration
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibration
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {Z E : SSet.{u}} (q : E ⟶ CoCart.NFin.{u}) (hq : CoCart.IsSymMonPresentation q)

def relativeLift (F : Z ⟶ E)
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ Z, IsCoCartesian q (e ≫ F)) :
    Z ⟶ (RelativeCore.relativeCore q : SSet.{u}) where
  app U := TypeCat.ofHom fun s ↦ ⟨F.app U s, fun α ↦ by
    rw [← NatTrans.naturality_apply F α.op s, ← SSet.yonedaEquiv_symm_comp]
    exact hF (SSet.yonedaEquiv.symm (Z.map α.op s))⟩
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact NatTrans.naturality_apply F θ s

@[reassoc (attr := simp)]
theorem relativeLift_inclusion (F : Z ⟶ E) (hF) :
    relativeLift q F hF ≫ (RelativeCore.relativeCore q).ι = F := rfl

abbrev vertexPredicate :=
  InvertiblePicard.P (InvertiblePresentation.coreProjection q)
    (InvertiblePresentation.core_left q hq) (InvertiblePresentation.core_monoidal q hq)

def fullLift (F : Z ⟶ E) (hF)
    (hV : ∀ z : Z _⦋0⦌, vertexPredicate q hq ((relativeLift q F hF).app _ z)) :
    Z ⟶ (StableAdams.SectionedFibrationClassification.TermFam.full (vertexPredicate q hq) : SSet.{u}) :=
  FullRestriction.liftFull (relativeLift q F hF) (vertexPredicate q hq) hV

def picardLift (F : Z ⟶ E) (hF)
    (hV : ∀ z : Z _⦋0⦌, vertexPredicate q hq ((relativeLift q F hF).app _ z)) :
    Z ⟶ PicardRelativeCore.total q hq :=
  relativeLift (FullMonoidal.projection (InvertiblePresentation.coreProjection q)
      (vertexPredicate q hq)) (fullLift q hq F hF hV) fun e ↦
    FullTransport.isCoCartesian_restrict (InvertiblePresentation.coreProjection q) _ _
      (CoCart.leftFibration_isCoCartesian (InvertiblePresentation.coreProjection q)
        (InvertiblePresentation.core_left q hq)
        (e ≫ fullLift q hq F hF hV ≫ (StableAdams.SectionedFibrationClassification.TermFam.full (vertexPredicate q hq)).ι))

@[reassoc]
theorem picardLift_inclusion (F : Z ⟶ E) (hF) (hV) :
    picardLift q hq F hF hV ≫ InvertiblePresentation.inclusion q hq = F := rfl

def picardLiftOver (π : Z ⟶ CoCart.NFin.{u}) (F : Z ⟶ E)
    (hF : ∀ e : (Δ[1] : SSet.{u}) ⟶ Z, IsCoCartesian q (e ≫ F))
    (hV : ∀ z : Z _⦋0⦌, vertexPredicate q hq ((relativeLift q F hF).app _ z))
    (hπ : F ≫ q = π) : Over.mk π ⟶ Over.mk (InvertiblePresentation.projection q hq) :=
  Over.homMk (picardLift q hq F hF hV) (by
    change picardLift q hq F hF hV ≫ InvertiblePresentation.projection q hq = π
    rw [← InvertiblePresentation.inclusion_over q hq, ← Category.assoc, picardLift_inclusion, hπ])

end StableAdams.EvenPicardSpectrum.MayRectification
