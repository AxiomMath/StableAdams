module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.LoopOfUnitRoof
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.RankOneUnitScalar
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.SlotInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.LoopOfUnitSuspension
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphismScalar
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate StableAdams.ArithmeticFractureSquare
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.LocalSphereUnitEndomorphism
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev d : ℤ := 2*((m+1 : ℕ) : ℤ)
private abbrev Z : HP p := (Φ p).obj (SSet.Truncated.HomotopyCategory₂.mk
  ((originalPicardDegreeToFibre p (d m)).app (op ⦋0⦌) (selfEqRankBarCoreVertex p (m+1))))
private abbrev V := obP p (asCofSpectrum (PtTop.sing (commonRealPointed (X p) m)))

/-- In the chart at the actual bar mark, a loop labelled by a unit acts by that scalar. -/
theorem originalMayMarkedCoreLoop_scalar (u : (PLocal.R p)ˣ) :
    (originalMayRankBarCorePiOneAut p m (originalMayCoreLoopOfUnit p m u)).asIso.hom =
      unitAction ((unitAutMulEquiv p).symm u).asIso.hom (Z p m) := by
  obtain ⟨g,rfl⟩ := originalMayPositiveLabelDegree_surjective p m u
  obtain ⟨i,hi⟩ := originalMayCoreLoopOfUnit_suspendedLabel p m g
  let u := originalMayPositiveLabelDegree p m g
  let a := ((unitAutMulEquiv p).symm u).asIso.hom
  have he : (obPF p).map (nativePositiveSuspendedLabel (X p) g) = unitAction a (V p m) :=
    (originalMayLocalizedSuspendedUnitAut_label p m g).symm.trans (originalMayLocalizedSuspendedUnit_scalar p m u)
  let t : Z p m ≅ V p m := i
  exact hi.trans ((congrArg (fun f : V p m ⟶ V p m => t.hom ≫ f ≫ t.inv) he).trans (by
    rw [← Category.assoc, ← unitAction_natural a t.hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]))

private theorem markedInverse : IsInvHP p (Z p m) := by
  obtain ⟨i,_⟩ := originalMayCoreLoopOfUnit_suspendedLabel p m (1 : SM (X p) (m+1))
  obtain ⟨Y, ⟨e⟩⟩ := isInv_of_isPic p _
    (nativePositivePower_isPic p (smallPointed (X p)) (originalJ_nativeUnary_isPic p) m)
  exact ⟨Y, ⟨whiskerRightIso (show Z p m ≅ V p m from i) Y ≪≫ e⟩⟩

/-- Scalar coordinate on the fundamental group of the marked positive-degree fibre. -/
def originalMayMarkedCoreLoopUnits :=
  (originalMayRankBarCorePiOneAut p m).trans (localizedAutEvaluationEquiv p (markedInverse p m).choose_spec.some)

theorem originalMayMarkedCoreLoopUnits_apply (u : (PLocal.R p)ˣ) :
    originalMayMarkedCoreLoopUnits p m (originalMayCoreLoopOfUnit p m u) = u := by
  let a := (unitAutMulEquiv p).symm u
  have he : originalMayRankBarCorePiOneAut p m (originalMayCoreLoopOfUnit p m u) =
      .of ((λ_ (Z p m)).symm ≪≫ whiskerRightIso a.asIso (Z p m) ≪≫ (λ_ (Z p m))) :=
    Aut.ext (Iso.ext (originalMayMarkedCoreLoop_scalar p m u))
  change localizedAutEvaluationEquiv p _ (originalMayRankBarCorePiOneAut p m _) = _
  rw [he]
  exact (localizedAutEvaluationEquiv_unitAction p _ a).trans ((unitAutMulEquiv p).apply_symm_apply u)

theorem originalMayCoreLoopOfUnit_bijective (m : ℕ) : Function.Bijective (originalMayCoreLoopOfUnit p m) :=
  ⟨Function.LeftInverse.injective (originalMayMarkedCoreLoopUnits_apply p m),
    fun v => ⟨originalMayMarkedCoreLoopUnits p m v, (originalMayMarkedCoreLoopUnits p m).injective
      (originalMayMarkedCoreLoopUnits_apply p m _)⟩⟩

end StableAdams.EvenPicardSpectrum.MayRectification
