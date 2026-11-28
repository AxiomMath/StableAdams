module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.RankwiseLocalizedModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.DerivedZeroSpace
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Grouplike
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.MappingSpace
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

private abbrev liftSSet := SSet.uliftFunctor.{1,0}

private def liftPower (X : SSet.{0}) (n : ℕ) :
    liftSSet.obj (SSetPow X n) ≅ SSetPow (liftSSet.obj X) n where
  hom := { app := fun _ => TypeCat.ofHom (fun x i => ULift.up (x.down i))
           naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom (fun x => ULift.up (fun i => (x i).down))
           naturality := fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

private theorem liftSpecial (B : GammaSpace.{0}) (h : B.IsSpecial) : (gammaUL B).IsSpecial := by
  intro n
  change SSetW.IsWeakEquivalence
    (liftSSet.map (B.segalMap n) ≫ (liftPower (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) n).hom)
  exact (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (h n)).comp
    (SSetW.isWeakEquivalence_of_isIso _)

private theorem liftShear (B : GammaSpace.{0}) (h : SSetW.IsWeakEquivalence (GrouplikeOmegaSpectrum.shG B)) :
    SSetW.IsWeakEquivalence (GrouplikeOmegaSpectrum.shG (gammaUL B)) := by
  have e : GrouplikeOmegaSpectrum.shG (gammaUL B) =
      liftSSet.map (GrouplikeOmegaSpectrum.shG B) ≫ (liftPower (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) 2).hom := by
    refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
    funext i
    fin_cases i <;> rfl
  rw [e]
  let c := liftPower (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) 2
  exact (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ h).comp
    (SSetW.isWeakEquivalence_of_isIso c.hom)

variable (p : ℕ) [Fact p.Prime]

private abbrev virt := sLocV (pUFunctor.{0} p)
private abbrev liftVirt := gammaUL (virt p)

private theorem virtualCmp_weak :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp (liftVirt p))) := by
  let h := liftSpecial (virt p) (isSpecial_sLocV_pU p)
  have sh := liftShear (virt p) (GrouplikeOmegaSpectrum.shear_weak (virt p) (isSpecial_sLocV_pU p) (sLocV_grouplike p))
  have hg := GrouplikeOmegaSpectrum.isGrouplike_of_shear ⟨liftVirt p, h⟩ sh
  have e := PtSSet.toSSet.map_comp (liftVirt p).nablaZeroIso.inv
    ((Spectrum.qUnitNat.app (nablaFunctor.obj (liftVirt p))).f 0)
  exact e.symm ▸ GrouplikeOmegaSpectrum.zeroSpace_qUnit_weak_of_grouplike h hg

private abbrev simplicialHo := SSetW.weakEquivalences.{1}.Q

private def liftWeakIso {S T : SSet.{0}} (f : S ⟶ T) (h : SSetW.IsWeakEquivalence f) :
    simplicialHo.obj (liftSSet.obj S) ≅ simplicialHo.obj (liftSSet.obj T) :=
  Localization.isoOfHom simplicialHo SSetW.weakEquivalences _
    (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ h)

private abbrev buLocal : SSet.{0} :=
  (pUFunctor.{0} p).obj (TopCat.toSSet.obj (TopCat.of BUst))

private abbrev integerSS : SSet.{0} := (Functor.const _).obj ℤ

private def sigmaBUToProduct :
    TwoSidedGrothendieckInvariance.FixedObj.SigmaSS (fun _ : Vec ℤ (FinPt.of 1) => buLocal p) ≅ integerSS ⊗ buLocal p where
  hom := { app := fun _ => TypeCat.ofHom (fun s => (vecOneEquiv s.1, s.2))
           naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom (fun s => ⟨vecOneEquiv.symm s.1, s.2⟩)
           naturality := fun _ _ _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ (fun s => by
    change (⟨vecOneEquiv.symm (vecOneEquiv s.1), s.2⟩ : Σ _ : Vec ℤ (FinPt.of 1), _) = s
    rw [Equiv.symm_apply_apply]
    cases s
    rfl))
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ (fun s => by
    change (vecOneEquiv (vecOneEquiv.symm s.1), s.2) = s
    rw [Equiv.apply_symm_apply]
    cases s
    rfl))

/-- The paper's product of the discrete integer ranks with the localized
stable unitary classifying space, in the universe of the named maps of Theorem 5.12. -/
abbrev intTimesLocalBU : SSet.{1} :=
  liftSSet.obj (integerSS ⊗ buLocal p)

/-- The actual virtual unitary spectrum has the integer-indexed localized
stable-unitary space as its derived zero space. -/
def kuRankLocalVirtualZeroIso :
    derivedZeroSpace.obj (Ho.obj (kuRankLocalVirtual p)) ≅ simplicialHo.obj (intTimesLocalBU p) :=
  derivedZeroSpaceFacIso.app (kuRankLocalVirtual p) ≪≫
    simplicialHo.mapIso ((Spectrum.qFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet).mapIso
      (nablaULIso (virt p))) ≪≫
    (Localization.isoOfHom simplicialHo SSetW.weakEquivalences _
      (virtualCmp_weak p)).symm ≪≫
    simplicialHo.mapIso (liftSSet.mapIso (fibSigmaIso (locRankV sRank (pUFunctor.{0} p)) (FinPt.of 1))) ≪≫
    (liftWeakIso (zz1 p) (zz1_weak p)).symm ≪≫
    liftWeakIso (zz2 p) (zz2_weak p) ≪≫
    (liftWeakIso (zz3 p) (zz3_weak p)).symm ≪≫
    liftWeakIso (zz4 p) (zz4_weak p) ≪≫
    simplicialHo.mapIso (liftSSet.mapIso (sigmaBUToProduct p))

/-- The derived zero space of the exact underlined source of Theorem 5.12. -/
def kuZeroSpaceIso :
    derivedZeroSpace.obj (Ho.obj (kuLocalRankPullback p : Spectrum.{1})) ≅ simplicialHo.obj (intTimesLocalBU p) :=
  derivedZeroSpace.mapIso (kuRankLocalVirtualIso p) ≪≫ kuRankLocalVirtualZeroIso p

end StableAdams.PLocalStableAdamsConjecture
