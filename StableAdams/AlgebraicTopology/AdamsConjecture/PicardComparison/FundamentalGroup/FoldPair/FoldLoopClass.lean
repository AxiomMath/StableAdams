module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairCore
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClassCylinder
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PicardCoreUnitCoordinate
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.PLocalStableAdamsConjecture.GammaBinary

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev projP (p : ℕ) := qP (Pp p) (hmP p)
private abbrev B (p : ℕ) := PicardGamma.gamma (projP p)

section

variable (p : ℕ) (D U V : CofSp)
  (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (a b : U ⟶ V) (ha : WCW (WJp p) a) (hb : WCW (WJp p) b)

private abbrev s₂ := nativePairGammaSrc p D U V evU evV ≫ gammaFibreInclude (projP p) 2
private abbrev t₁ (f : FinPt.of 2 ⟶ FinPt.of 1) :=
  nativePairGammaTgt p D U V evU evV f ≫ gammaFibreInclude (projP p) 1
private abbrev e₀ := nativePairCoreEdge p D a ha
private abbrev e₁ := nativePairCoreEdge p D b hb

set_option maxHeartbeats 1000000 in
theorem nativePairGammaTgt_first_eq :
    (e₀ p D U V a ha).map (t₁ p D U V evU evV (FinPt.proj 2 0)) =
      (e₁ p D U V b hb).map (t₁ p D U V evU evV (FinPt.proj 2 0)) := by
  let f := FinPt.proj 2 0
  let t := nativePairGammaTgt p D U V evU evV f
  let i := (CommaRect.Eb (projP p) (CoCart.pt 1)).ι ≫
    InvertiblePresentation.inclusion (Pp p) (hmP p)
  letI : Mono i := by
    unfold i InvertiblePresentation.inclusion
    infer_instance
  apply SSet.Edge.ext
  apply congrArg ((gammaFibreInclude (projP p) 1).app (op ⦋1⦌))
  apply (CategoryTheory.mono_iff_injective (i.app (op ⦋1⦌))).1 inferInstance
  change (t ≫ i).app _ (e₀ p D U V a ha).edge = (t ≫ i).app _ (e₁ p D U V b hb).edge
  rw [show t ≫ i = nativePairCoreInclusion p D U V ≫ (specY (WJp p)).map pr0 ≫
    fiberIncl (specY (WJp p)) (CoCart.pt 1) from nativePairGammaTgt_read p D U V evU evV f]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, e₀, e₁, nativePairCore_read]
  exact congrArg ((fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌))
    (literalPairEdge_first_eq p D a b)

theorem nativePairTrace_operator (f : FinPt.of 2 ⟶ FinPt.of 1) :
    gammaCutTrace (B p)
      ((e₀ p D U V a ha).map (s₂ p D U V evU evV ≫ PtSSet.toSSet.map ((B p).obj.map f)))
      ((e₁ p D U V b hb).map (s₂ p D U V evU evV ≫ PtSSet.toSSet.map ((B p).obj.map f))) =
    gammaCutTrace (B p)
      ((e₀ p D U V a ha).map (t₁ p D U V evU evV f))
      ((e₁ p D U V b hb).map (t₁ p D U V evU evV f)) := by
  let H := nativePairGammaCyl p D U V evU evV f
  let k := PtSSet.toSSet.map ((B p).obj.map f)
  have h₀ : CoCart.vI (nativePairCore p D U V) 0 ≫ H = s₂ p D U V evU evV ≫ k :=
    (nativePairGammaCyl_zero p D U V evU evV f).trans (Category.assoc _ _ _).symm
  have h₁ : CoCart.vI (nativePairCore p D U V) 1 ≫ H = t₁ p D U V evU evV f :=
    nativePairGammaCyl_one p D U V evU evV f
  exact gammaCutTrace_cylinder (B p) H (s₂ p D U V evU evV ≫ k) (t₁ p D U V evU evV f)
    h₀ h₁ (e₀ p D U V a ha) (e₁ p D U V b hb)

theorem nativePairTrace_fold_eq_second :
    gammaCutTrace (B p)
      ((e₀ p D U V a ha).map (t₁ p D U V evU evV (FinPt.fold 2)))
      ((e₁ p D U V b hb).map (t₁ p D U V evU evV (FinPt.fold 2))) =
    gammaCutTrace (B p)
      ((e₀ p D U V a ha).map (t₁ p D U V evU evV (FinPt.proj 2 1)))
      ((e₁ p D U V b hb).map (t₁ p D U V evU evV (FinPt.proj 2 1))) := by
  have h₀ := nativePairTrace_operator p D U V evU evV a b ha hb (FinPt.proj 2 0)
  rw [nativePairGammaTgt_first_eq p D U V evU evV a b ha hb, gammaCutTrace_same] at h₀
  exact (nativePairTrace_operator p D U V evU evV a b ha hb (FinPt.fold 2)).symm.trans
    ((gammaCutTrace_fold_eq_second (B p) (PicardSpectrum.special (Pp p) (hmP p))
      ((e₀ p D U V a ha).map (s₂ p D U V evU evV))
      ((e₁ p D U V b hb).map (s₂ p D U V evU evV)) h₀).trans
      (nativePairTrace_operator p D U V evU evV a b ha hb (FinPt.proj 2 1)))

end

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
