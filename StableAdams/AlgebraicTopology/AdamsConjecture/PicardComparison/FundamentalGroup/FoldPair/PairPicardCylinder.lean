module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairCylinder
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.RelativeCoreLift
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairVertexInvertible
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.CoCartesianCylinder
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev K₂ (p : ℕ) (D U V : CofSp) := nativePairCore p D U V

private theorem vertex_forget_of_comp {K E : SSet.{1}} {A : E.Subcomplex}
    (f : K ⟶ (A : SSet.{1})) (g : K ⟶ E)
    (h : f ≫ A.ι = g) (x : K _⦋0⦌) :
    (f.app (op ⦋0⦌) x).val = g.app (op ⦋0⦌) x :=
  congrArg (fun m : K ⟶ E ↦ m.app (op ⦋0⦌) x) h

set_option maxHeartbeats 1000000 in
theorem nativePairCylinder_retained (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1)
    (z : (K₂ p D U V ⊗ (Δ[1] : SSet.{1})) _⦋0⦌) :
    vertexPredicate (Pp p) (hmP p)
      ((relativeLift (Pp p) (nativePairCylinder p D U V α)
        (nativePairCylinder_edge p D U V α)).app _ z) := by
  let H := nativePairCylinder p D U V α
  let R := relativeLift (Pp p) H (nativePairCylinder_edge p D U V α)
  refine retained_cylinder_vertices (Pp p) (hmP p) H (nativePairCylinder_edge p D U V α) ?_ z
  intro x
  have app_read : ((CoCart.vI (K₂ p D U V) 0 ≫ R).app _ x).val =
      (fiberIncl (specY (WJp p)) (CoCart.pt 2)).app _
        ((nativePairCoreInclusion p D U V).app _ x) := by
    let f := CoCart.vI (K₂ p D U V) 0 ≫ R
    let g := nativePairCoreInclusion p D U V ≫ fiberIncl (specY (WJp p)) (CoCart.pt 2)
    have h : f ≫ (RelativeCore.relativeCore (Pp p)).ι = g := by
      simpa only [f, R, g, Category.assoc, relativeLift_inclusion] using
        nativePairCylinder_zero p D U V α
    exact vertex_forget_of_comp (A := RelativeCore.relativeCore (Pp p)) f g h x
  have retain (A : CofSp)
      (hx : (nativePairCoreInclusion p D U V).app _ x = lvn p 2 (pairFam D A))
      (ev : (Qp p).obj (A ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) :
      vertexPredicate (Pp p) (hmP p) ((CoCart.vI (K₂ p D U V) 0 ≫ R).app _ x) := by
    have heq : (CoCart.vI (K₂ p D U V) 0 ≫ R).app _ x =
        (nativePairOriginalVertex p D A).val := by
      apply Subtype.ext
      exact app_read.trans ((congrArg ((fiberIncl (specY (WJp p)) (CoCart.pt 2)).app _) hx).trans
        (fv_val 2 (lvn p 2 (pairFam D A))).symm)
    rw [heq]
    exact nativePairOriginalVertex_retained p D A ev
  rcases nativePairCore_vertex p D U V x with hx | hx
  · exact retain U hx evU
  · exact retain V hx evV

def nativePairPicardCylinder (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    K₂ p D U V ⊗ Δ[1] ⟶ PicardRelativeCore.total (Pp p) (hmP p) :=
  picardLift (Pp p) (hmP p) (nativePairCylinder p D U V α)
    (nativePairCylinder_edge p D U V α) (nativePairCylinder_retained p D U V evU evV α)

theorem nativePairPicardCylinder_inclusion (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    nativePairPicardCylinder p D U V evU evV α ≫ InvertiblePresentation.inclusion (Pp p) (hmP p) =
      nativePairCylinder p D U V α :=
  picardLift_inclusion (Pp p) (hmP p) (nativePairCylinder p D U V α)
    (nativePairCylinder_edge p D U V α) (nativePairCylinder_retained p D U V evU evV α)

theorem nativePairPicardCylinder_over (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    nativePairPicardCylinder p D U V evU evV α ≫ qP (Pp p) (hmP p) =
      snd _ _ ≫ SSet.yonedaEquiv.symm
        (show CoCart.NFin.{1} _⦋1⦌ from ComposableArrows.mk₁ α) := by
  let L := nativePairPicardCylinder p D U V evU evV α
  let i := InvertiblePresentation.inclusion (Pp p) (hmP p)
  have hi : i ≫ Pp p = qP (Pp p) (hmP p) :=
    InvertiblePresentation.inclusion_over (Pp p) (hmP p)
  have hL : L ≫ i = nativePairCylinder p D U V α :=
    nativePairPicardCylinder_inclusion p D U V evU evV α
  exact (congrArg (L ≫ ·) hi.symm).trans ((Category.assoc L i (Pp p)).symm.trans
    ((congrArg (· ≫ Pp p) hL).trans (nativePairCylinder_over p D U V α)))

theorem nativePairPicardCylinder_target_read (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    CoCart.vI _ 1 ≫ nativePairPicardCylinder p D U V evU evV α ≫
      InvertiblePresentation.inclusion (Pp p) (hmP p) =
      nativePairCoreInclusion p D U V ≫ (specY (WJp p)).map α ≫
        fiberIncl (specY (WJp p)) (CoCart.pt 1) := by
  exact (congrArg (CoCart.vI (K₂ p D U V) 1 ≫ ·)
    (nativePairPicardCylinder_inclusion p D U V evU evV α)).trans (nativePairCylinder_one p D U V α)

theorem nativePairPicardCylinder_source_independent (p : ℕ) (D U V : CofSp)
    (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (α β : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    CoCart.vI _ 0 ≫ nativePairPicardCylinder p D U V evU evV α =
      CoCart.vI _ 0 ≫ nativePairPicardCylinder p D U V evU evV β := by
  let i := InvertiblePresentation.inclusion (Pp p) (hmP p)
  letI : Mono i := by
    unfold i InvertiblePresentation.inclusion
    infer_instance
  apply (cancel_mono i).mp
  simp only [Category.assoc, i, nativePairPicardCylinder_inclusion, nativePairCylinder_zero]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
