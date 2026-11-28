module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphism
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitAction
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.SlotInvertible
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreePreserved
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.RankOneUnitScalar
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SmashWithIdentity
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.LocalSphereUnitEndomorphism
open StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev V (m : ℕ) := asCofSpectrum (PtTop.sing (commonRealPointed (X p) m))
private abbrev A (m : ℕ) := obP p (V p m)

private theorem hasInverse (m : ℕ) : IsInvHP p (A p m) :=
  isInv_of_isPic p _ (nativePositivePower_isPic p (smallPointed (X p)) (originalJ_nativeUnary_isPic p) m)

theorem originalMayLocalizedSuspendedUnit_scalar (m : ℕ) (u : (PLocal.R p)ˣ) :
    (originalMayLocalizedSuspendedUnitAut p m u).asIso.hom =
      unitAction ((unitAutMulEquiv p).symm u).asIso.hom (A p m) := by
  induction m with
  | zero =>
    obtain ⟨Y, ⟨e⟩⟩ := hasInverse p 0
    let a := (unitAutMulEquiv p).symm u
    let b : Aut (A p 0) := .of ((λ_ (A p 0)).symm ≪≫ whiskerRightIso a.asIso (A p 0) ≪≫ (λ_ (A p 0)))
    have hb : localizedAutEvaluationEquiv p e b = u :=
      (localizedAutEvaluationEquiv_unitAction p e a).trans ((unitAutMulEquiv p).apply_symm_apply u)
    have ha : localizedAutEvaluationEquiv p e (originalMayLocalizedSuspendedUnitAut p 0 u) = u := by
      obtain ⟨g,rfl⟩ := originalMayPositiveLabelDegree_surjective p 0 u
      apply Units.ext
      let t : Aut (A p 0) := originalMayLocalizedSuspendedUnitAut p 0 (originalMayPositiveLabelDegree p 0 g)
      change unitEndEquiv p (.of (e.inv ≫ t.asIso.hom ▷ Y ≫ e.hom)) = _
      exact (congrArg (fun f : A p 0 ⟶ A p 0 => unitEndEquiv p (.of (e.inv ≫ f ▷ Y ≫ e.hom)))
        (originalMayLocalizedSuspendedUnitAut_label p 0 g)).trans (nativeRankOneLabel_unitCoordinate p g e)
    exact congrArg (fun x => x.asIso.hom) ((localizedAutEvaluationEquiv p e).injective (ha.trans hb.symm))
  | succ m ih =>
    obtain ⟨g,rfl⟩ := originalMayPositiveLabelDegree_surjective p m u
    let i := nativePositiveSuspendedProductIso (X p) p m
    apply (cancel_epi i.hom).mp
    have eqn := nativePositiveSuspendedProductIso_natural (X p) p m g
    let u := originalMayPositiveLabelDegree p m g
    let f := StableAdams.EvenPicardSpectrum.selfEqTensorOneHom (X p) (m+1) g
    have hf : (originalMayLocalizedSuspendedUnitAut p (m+1) u).asIso.hom =
        (obPF p).map (nativePositiveSuspendedLabel (X p) f) := by
      exact (congrArg (fun z => (originalMayLocalizedSuspendedUnitAut p (m+1) z).asIso.hom)
        (originalMayPositiveLabelDegree_stabilize p m g).symm).trans
        (originalMayLocalizedSuspendedUnitAut_label p (m+1) f)
    have hg : (obPF p).map (nativePositiveSuspendedLabel (X p) g) =
        unitAction ((unitAutMulEquiv p).symm u).asIso.hom (A p m) :=
      (originalMayLocalizedSuspendedUnitAut_label p m g).symm.trans ih
    refine (congrArg (i.hom ≫ ·) hf).trans (eqn.trans ?_)
    rw [hg, unitAction_tensor, unitAction_natural]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
