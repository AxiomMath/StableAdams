module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.CoreLift
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.CoreLift
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet Topology
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.MappingSpace
open StableAdams.SectionedFibrationClassification.KBar StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.SmashingLocalization StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification

def markedLoopEvaluation {Z : SSet.{1}} (z : Z _⦋0⦌) : FMap z z ⊗ Δ[1] ⟶ Z :=
  MappingSpaceParameterFamily.fmUncurry (𝟙 (FMap z z))

private theorem evaluation_app {Z : SSet.{1}} (z : Z _⦋0⦌) {n : ℕ}
    (s : (FMap z z) _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌) :
    (markedLoopEvaluation z).app _ (s,α) =
      s.1.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌),α) := by
  let i := stdSimplex.objEquiv.{1}.symm (𝟙 ⦋n⦌)
  have e := congrArg (fun f => ((f.app (op ⦋n⦌) s).1).app (op ⦋n⦌) (i,α))
    (MappingSpaceParameterFamily.fmOf_fmUncurry (𝟙 (FMap z z)))
  change (markedLoopEvaluation z).app _ ((SSet.yonedaEquiv.symm s).app _ i,α) = _ at e
  have hs : (SSet.yonedaEquiv.symm s).app _ i = s := SSet.yonedaEquiv.apply_symm_apply s
  rwa [hs] at e

theorem markedLoopEvaluation_of_read {K Z : SSet.{1}} (z : Z _⦋0⦌) (b : K ⟶ FMap z z)
    (g : K ⊗ Δ[1] ⟶ Z)
    (h : ∀ U s, (SSet.yonedaEquiv.symm s ▷ Δ[1]) ≫ g = (b.app U s).1) :
    g = (b ▷ Δ[1]) ≫ markedLoopEvaluation z := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨n⟩⟩ := U
  let i := stdSimplex.objEquiv.{1}.symm (𝟙 ⦋n⦌)
  have e := congrArg (fun f => f.app (op ⦋n⦌) (i,w.2)) (h (op ⦋n⦌) w.1)
  change g.app _ ((SSet.yonedaEquiv.symm w.1).app _ i,w.2) = _ at e
  have hs : (SSet.yonedaEquiv.symm w.1).app _ i = w.1 := SSet.yonedaEquiv.apply_symm_apply _
  rw [hs] at e
  exact e.trans (evaluation_app z _ w.2).symm

open private large nerve toLarge from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.CoreLift
open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private z from StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
open private qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
attribute [local instance] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayPureReflectedCore_realLoop (p m : ℕ)
    (laws : NativeMayRawRankLabelLaws X m (nativePositiveEnrichedSingMap X m)) :
    letI := centralModelStructure p
    letI := qcat p
    ∃ (a : selfEqRankSing X (m+1) ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p))
      (b : selfEqRankSing X (m+1) ⟶ (core (nerve p) : SSet.{1})),
      a ≫ nativeCentralRawNerve p = nativeMayRawRankAction (X := X) m laws ∧
      b ≫ (core (nerve p)).ι = a ≫ toLarge p ∧
      ∀ v t, rz b (selfEqRankMonoidRealLoop X (m+1) v t) =
        realPrism (markedLoopEvaluation (z (Y X p m))) (rz (nativePositiveCentralCoreLoopFamily X p m) v,t) := by
  letI := centralModelStructure p
  letI := qcat p
  obtain ⟨a,b,_,hr,hb,read⟩ := nativeMayRawRankAction_reflectedCoreLift X p m laws
  have edge := markedLoopEvaluation_of_read _ (nativePositiveCentralCoreLoopFamily X p m)
    (selfEqRankMonoidBarEdgeFamily X (m+1) ≫ b) read
  refine ⟨a,b,hr,hb,fun v t => ?_⟩
  rw [selfEqRankMonoidRealLoop_apply, ← realPrism_post, edge, realPrism_pre]

end StableAdams.EvenPicardSpectrum.MayRectification
