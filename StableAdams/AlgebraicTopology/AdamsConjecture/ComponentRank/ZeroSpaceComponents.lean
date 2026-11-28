module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableComponentHom
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison
public import StableAdams.AlgebraicTopology.Picard.Even.PiZero
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.ComponentRank
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.ComponentRank
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedSpecial
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.StableRank
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private def unitEquiv (E : Spectrum.{1}) :=
  Equiv.ofBijective (stableHomotopyGroupMap (qUnitNat.app E) 0)
    ((ConcreteCategory.isIso_iff_bijective _).1 (OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E 0))

/-- Components of the chosen derived zero space in stable degree zero. -/
def placDerivedZeroComponentEquiv (E : Spectrum.{1}) :
    (toSSet.obj ((qFunctor.obj E).E 0)).π₀ ≃ E.stableHomotopyGroup 0 :=
  (stableZeroComponents _ (OmegaSpectrumReplacement.omega_spectrum_replacement.1 E)).trans (unitEquiv E).symm

theorem placDerivedZeroComponentEquiv_natural {E F : Spectrum.{1}} (f : E ⟶ F)
    (c : (toSSet.obj ((qFunctor.obj E).E 0)).π₀) :
    stableHomotopyGroupMap f 0 (placDerivedZeroComponentEquiv E c) =
      placDerivedZeroComponentEquiv F (SSet.mapπ₀ (toSSet.map ((qFunctor.map f).f 0)) c) := by
  apply (unitEquiv F).injective
  change stableHomotopyGroupMap (qUnitNat.app F) 0 (stableHomotopyGroupMap f 0 _) = _
  rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
    show f ≫ qUnitNat.app F = _ from qUnitNat.naturality f,
    stableHomotopyGroupMap_comp, ConcreteCategory.comp_apply]
  change stableHomotopyGroupMap (qFunctor.map f) 0 (unitEquiv E ((unitEquiv E).symm _)) =
    unitEquiv F ((unitEquiv F).symm _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact stableZeroComponents_natural _ _ _ _

/-- The stable class of a unary component under the literal Segal comparison. -/
def placSegalComponent (A : GammaSpace.{1}) (x : (A.level 1).π₀) :
    A.nabla.stableHomotopyGroup 0 :=
  placDerivedZeroComponentEquiv A.nabla (SSet.mapπ₀ (toSSet.map (SegalGroupCompletionComparison.srcCmp A)) x)

open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.SuspensionSpectrumHomEquiv

theorem placSegalComponent_eq_stableHom (A : GammaSpace.{1}) (hA : A.IsSpecial)
    (a : (A.level 1).π₀) :
    placSegalComponent A a = segalStableComponentHom A hA (Additive.ofMul a) := by
  apply (unitEquiv A.nabla).injective
  unfold placSegalComponent placDerivedZeroComponentEquiv
  simp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  erw [segalStableComponentHom_apply A hA a]
  change _ = stableHomotopyGroupMap (qUnitNat.app A.nabla) 0 (componentStable _ _)
  rw [componentStable_natural, ← SSet.mapπ₀_comp_apply]
  rfl

private theorem component_natural {A B : GammaSpace.{1}} (f : A ⟶ B) (x : (A.level 1).π₀) :
    stableHomotopyGroupMap (GammaSpace.nablaMap f) 0 (placSegalComponent A x) =
      placSegalComponent B (SSet.mapπ₀ (toSSet.map (f.hom.app (FinPt.of 1))) x) := by
  refine (placDerivedZeroComponentEquiv_natural (GammaSpace.nablaMap f) _).trans ?_
  apply congrArg (placDerivedZeroComponentEquiv B.nabla)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
  exact congrArg (fun m => SSet.mapπ₀ (toSSet.map m) x) (SegalGroupCompletionComparison.srcCmp_natural f).symm

private theorem rankCoordinate_on_component (c : (rankGammaTarget.level 1).π₀) :
    rankSpectrumIntegerEquiv (stableHomotopyGroupMap (qUnitNat.app rankGammaTarget.nabla) 0
      (placSegalComponent rankGammaTarget c)) = Multiplicative.toAdd (GrouplikeOmegaSpectrum.hmEval RankGroup c).down := by
  change rankSpectrumIntegerEquiv (unitEquiv rankGammaTarget.nabla
    ((unitEquiv rankGammaTarget.nabla).symm _)) = _
  rw [Equiv.apply_symm_apply]
  change Multiplicative.toAdd (GrouplikeOmegaSpectrum.hmEval RankGroup
    ((Equiv.ofBijective _ _).symm ((stableZeroComponents _ _).symm
      (stableZeroComponents _ _ (SSet.mapπ₀ (toSSet.map (SegalGroupCompletionComparison.srcCmp rankGammaTarget)) c))))).down = _
  rw [Equiv.symm_apply_apply]
  have cancel {U V : Type 1} (f : U → V) (hf : Function.Bijective f) (v : U) :
      (Equiv.ofBijective f hf).symm (f v) = v := (Equiv.ofBijective f hf).symm_apply_apply v
  unfold SegalGroupCompletionComparison.srcCmp
  erw [toSSet.map_comp]
  exact congrArg (fun y => Multiplicative.toAdd (GrouplikeOmegaSpectrum.hmEval RankGroup y).down) (cancel _ _ c)

theorem placMayRoof_rank_on_component (p : ℕ) [Fact p.Prime]
    (a : ((mayZeroSectionGamma (singularLocalTwoSphere p)).level 1).π₀) :
    evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p)
      (placSegalComponent _ a)) = (mayZeroSectionGammaComponentRank (singularLocalTwoSphere p) a : ℤ) := by
  let aug := mayOperatorBarAugmentation (singularLocalTwoSphere p)
  obtain ⟨b, rfl⟩ := (mayOperatorBarAugmentation_levelWeak (singularLocalTwoSphere p)
    (FinPt.of 1)).bijective_mapπ₀.surjective a
  let x := placSegalComponent (sphereMayOperatorBarGamma p) b
  rw [← component_natural aug b]
  have roof := ConcreteCategory.congr_hom (stableHomotopyGroupHoMap_roof 0 (sphereMayOperatorBarToZeroSection p)
    (rectifiedMayToEvenPicard p) (sphereMayOperatorBarToZeroSection_weak p)) x
  change evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p) (stableHomotopyGroupMap (sphereMayOperatorBarToZeroSection p) 0 x)) = _
  rw [show stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p) (stableHomotopyGroupMap (sphereMayOperatorBarToZeroSection p) 0 x) = _ from roof]
  change rankSpectrumIntegerEquiv (evenStableRankEquiv p _) = _
  rw [rectifiedMayToEvenPicard_stableRank, stableHomotopyGroupMap_comp, ConcreteCategory.comp_apply]
  let half := sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)
  rw [show stableHomotopyGroupMap (GammaSpace.nablaMap half) 0 x = _ from component_natural half b]
  let c := SSet.mapπ₀ (toSSet.map (half.hom.app (FinPt.of 1))) b
  exact (rankCoordinate_on_component c).trans
    (sphereMayOperatorBarHalfRank_component_triangle p (sphereMayOperatorBarGamma_isSpecial p) b)

private def rankComponentEquiv :
    Additive (lev (SpectrificationSegalCondition.srcSp rankGammaTarget (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup)) 1).π₀ ≃+ ℤ := by
  have h : Function.Bijective (GrouplikeOmegaSpectrum.hmEval RankGroup) :=
    Additive.toMul.bijective.comp (MonoidGamma.evalOne_bijective (Additive RankGroup))
  let e : (lev (SpectrificationSegalCondition.srcSp rankGammaTarget (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup)) 1).π₀ ≃* Multiplicative ℤ :=
    (MulEquiv.ofBijective (GrouplikeOmegaSpectrum.hmEval RankGroup) h).trans MulEquiv.ulift
  exact MulEquiv.toAdditive e

private def integerStableClass : ℤ →+ rankSpectrumTarget.stableHomotopyGroup 0 :=
  (stableHomotopyGroupMap (qUnitNat.app rankGammaTarget.nabla) 0).hom.comp
    ((segalStableComponentHom rankGammaTarget (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup)).comp
      rankComponentEquiv.symm.toAddMonoidHom)

private theorem rank_integerStableClass (z : ℤ) :
    rankSpectrumIntegerEquiv (integerStableClass z) = z := by
  let c := rankComponentEquiv.symm z
  have h := rankCoordinate_on_component (Additive.toMul c)
  rw [placSegalComponent_eq_stableHom _ (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup)] at h
  exact h.trans (rankComponentEquiv.apply_symm_apply z)

/-- The comparison to virtual half-rank respects addition in stable homotopy. -/
def evenStableIntegerRank_addEquiv (p : ℕ) [Fact p.Prime] :
    (evenPicard p : Spectrum.{1}).stableHomotopyGroup 0 ≃+ ℤ :=
  (evenStableRankEquiv p).trans
    { rankSpectrumIntegerEquiv with
      map_add' := by
        intro x y
        have inv (v : rankSpectrumTarget.stableHomotopyGroup 0) :
            integerStableClass (rankSpectrumIntegerEquiv v) = v :=
          rankSpectrumIntegerEquiv.injective (rank_integerStableClass _)
        exact (congrArg rankSpectrumIntegerEquiv
          ((congrArg₂ (· + ·) (inv x).symm (inv y).symm).trans (integerStableClass.map_add _ _).symm)).trans
          (rank_integerStableClass _) }

theorem evenStableIntegerRank_addEquiv_apply (p : ℕ) [Fact p.Prime]
    (x : (evenPicard p : Spectrum.{1}).stableHomotopyGroup 0) :
    evenStableIntegerRank_addEquiv p x = evenStableIntegerRank p x := rfl

end StableAdams.PLocalStableAdamsConjecture
