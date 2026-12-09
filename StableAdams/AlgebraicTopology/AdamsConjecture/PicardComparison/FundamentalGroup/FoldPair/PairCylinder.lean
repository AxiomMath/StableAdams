module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairCore
import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.LoopClass
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace
open StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev Y (p : ℕ) := specY (WJp p)

private def transportInput {K L : SSet.{1}} (f : K ⟶ L) :
    K ⊗ (Δ[1] : SSet.{1}) ⟶ L ⊗ Δ[1] :=
  lift (fst _ _ ≫ f) (snd _ _)

private theorem transportInput_line {K L : SSet.{1}} (f : K ⟶ L) (x : K _⦋0⦌) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{1})) ≫ transportInput f =
      lift (SSet.const (f.app _ x)) (𝟙 (Δ[1] : SSet.{1})) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [transportInput, Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp]
  · simp only [transportInput, Category.assoc, lift_snd]

private theorem transportInput_endpoint {K L : SSet.{1}} (f : K ⟶ L) (t : Fin 2) :
    CoCart.vI K t ≫ transportInput f = f ≫ CoCart.vI L t := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [transportInput, CoCart.vI, Category.assoc, lift_fst, lift_fst_assoc, Category.id_comp,
      Category.comp_id]
  · simp only [transportInput, CoCart.vI, Category.assoc, lift_snd, SSet.comp_const]

def nativePairCylinder (p : ℕ) (D U V : CofSp) (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    nativePairCore p D U V ⊗ Δ[1] ⟶ RN (Y p) :=
  transportInput (nativePairCoreInclusion p D U V) ≫ cyl α

theorem nativePairCylinder_over (p : ℕ) (D U V : CofSp) (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    nativePairCylinder p D U V α ≫ proj (Y p) = snd _ _ ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ α) := by
  simp only [nativePairCylinder, Category.assoc, cyl_proj, transportInput, lift_snd_assoc]

theorem nativePairCylinder_zero (p : ℕ) (D U V : CofSp) (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    CoCart.vI _ 0 ≫ nativePairCylinder p D U V α =
      nativePairCoreInclusion p D U V ≫ fiberIncl (Y p) (CoCart.pt 2) := by
  rw [nativePairCylinder, ← Category.assoc, transportInput_endpoint, Category.assoc, cyl_zero]

theorem nativePairCylinder_one (p : ℕ) (D U V : CofSp) (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1) :
    CoCart.vI _ 1 ≫ nativePairCylinder p D U V α =
      nativePairCoreInclusion p D U V ≫ (Y p).map α ≫ fiberIncl (Y p) (CoCart.pt 1) := by
  rw [nativePairCylinder, ← Category.assoc, transportInput_endpoint, Category.assoc, cyl_one]

theorem nativePairCylinder_line (p : ℕ) (D U V : CofSp) (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1)
    (x : (nativePairCore p D U V) _⦋0⦌) :
    IsCoCartesian (proj (Y p))
      (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{1})) ≫ nativePairCylinder p D U V α) := by
  rw [nativePairCylinder, ← Category.assoc, transportInput_line]
  exact cylE_coCart α ((nativePairCoreInclusion p D U V).app _ x)

theorem nativePairCylinder_edge (p : ℕ) (D U V : CofSp) (α : CoCart.pt.{1} 2 ⟶ CoCart.pt 1)
    (e : (Δ[1] : SSet.{1}) ⟶ nativePairCore p D U V ⊗ Δ[1]) :
    IsCoCartesian (proj (Y p)) (e ≫ nativePairCylinder p D U V α) := by
  letI := (specJp_isSymMonPresentation p).1.1
  exact RelativeCore.cylinder_edge (proj (Y p)) _ (nativePairCylinder_line p D U V α) e

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
