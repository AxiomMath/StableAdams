module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitEndomorphism
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.RingTheory.Localization.AtPrime.IntUnitsFraction
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphism
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.IntegerScalar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.LocalizedTwoSphere.LocalizationDegree
open StableAdams.LocalSphereUnitEndomorphism StableAdams.EvenPicardSpectrum.MayRectification StableAdams.ArithmeticFractureSquare
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p : ℕ) [Fact p.Prime]
private abbrev J := singularLocalTwoSphere p
private abbrev V := asCofSpectrum (StableAdams.GammaSpaceHomotopyTheory.PtTop.sing (commonRealPointed (J p) 0))

private def evalAut {A Y : HP p} (e : A ⊗ Y ≅ 𝟙_ (HP p)) : Aut A →* Aut (𝟙_ (HP p)) where
  toFun a := .of (e.symm ≪≫ whiskerRightIso a.asIso Y ≪≫ e)
  map_one' := Aut.ext (Iso.ext (by change e.inv ≫ (𝟙 A) ▷ Y ≫ e.hom = 𝟙 _; simp))
  map_mul' a b := Aut.ext (Iso.ext (by
    change e.inv ≫ (b.asIso.hom ≫ a.asIso.hom) ▷ Y ≫ e.hom =
      (e.inv ≫ b.asIso.hom ▷ Y ≫ e.hom) ≫ e.inv ≫ a.asIso.hom ▷ Y ≫ e.hom
    simp [comp_whiskerRight, Category.assoc]))

private def readAut {A Y : HP p} (e : A ⊗ Y ≅ 𝟙_ (HP p)) :=
  (unitAutMulEquiv p).toMonoidHom.comp (evalAut p e)

private theorem readAut_leftInv {Y : HP p} (e : obP p (V p) ⊗ Y ≅ 𝟙_ (HP p))
    (u : (PLocal.R p)ˣ) : readAut p e (originalMayLocalizedSuspendedUnitAut p 0 u) = u := by
  let F := (readAut p e).comp (originalMayLocalizedSuspendedUnitAut p 0)
  change F u = u
  have integral (a : (PLocal.P p).primeCompl) : F (originalMayIntegralUnit p a) = originalMayIntegralUnit p a := by
    obtain ⟨g,hg⟩ := originalMayPositiveLabelDegree_surjective p 0 (originalMayIntegralUnit p a)
    have ha : (originalMayIntegralUnit p a : PLocal.R p) = (a.val : PLocal.R p) := by
      rw [originalMayIntegralUnit, IsUnit.unit_spec]
      exact map_intCast (algebraMap ℤ (PLocal.R p)) a.val
    rw [← hg]
    apply Units.ext
    change unitEndEquiv p (.of (e.inv ≫ _ ▷ Y ≫ e.hom)) = _
    refine (congrArg (fun k : obP p (V p) ⟶ obP p (V p) =>
        unitEndEquiv p (.of (e.inv ≫ k ▷ Y ≫ e.hom)))
      (originalMayLocalizedSuspendedUnitAut_label p 0 g)).trans ?_
    exact (nativeRankOneLabel_intCoordinate p g a.val ((congrArg Units.val hg).trans ha) e).trans
      ((congrArg Units.val hg).trans ha).symm
  obtain ⟨a,b,rfl⟩ := originalMayUnit_exists_integral_fraction p u
  rw [map_div, integral a, integral b]

theorem nativeRankOneLabel_unitCoordinate (g : SM (J p) 1)
    {Y : HP p} (e : obP p (V p) ⊗ Y ≅ 𝟙_ (HP p)) :
    unitEndEquiv p (.of (e.inv ≫ ((obPF p).map (nativePositiveSuspendedLabel (J p) g)) ▷ Y ≫ e.hom)) =
      (originalMayPositiveLabelDegree p 0 g : PLocal.R p) := by
  exact (congrArg (fun k : obP p (V p) ⟶ obP p (V p) =>
      unitEndEquiv p (.of (e.inv ≫ k ▷ Y ≫ e.hom)))
    (originalMayLocalizedSuspendedUnitAut_label p 0 g)).symm.trans
    (congrArg Units.val (readAut_leftInv p e _))

private theorem readAut_injective {A Y : HP p} (e : A ⊗ Y ≅ 𝟙_ (HP p)) :
    Function.Injective (readAut p e) := by
  intro a b h
  have h' := congrArg (fun x => x.asIso.hom) ((unitAutMulEquiv p).injective h)
  change e.inv ≫ a.asIso.hom ▷ Y ≫ e.hom = e.inv ≫ b.asIso.hom ▷ Y ≫ e.hom at h'
  have hy := (cancel_mono e.hom).mp ((cancel_epi e.inv).mp h')
  let d := (β_ Y A) ≪≫ e
  have hd : a.asIso.hom ▷ (Y ⊗ A) = b.asIso.hom ▷ (Y ⊗ A) := by
    rw [whiskerRight_tensor, whiskerRight_tensor, hy]
  have hu : a.asIso.hom ▷ (𝟙_ _) = b.asIso.hom ▷ (𝟙_ _) := by
    apply (cancel_epi (A ◁ d.hom)).mp
    rw [whisker_exchange, whisker_exchange, hd]
  apply Aut.ext
  apply Iso.ext
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← rightUnitor_naturality, ← rightUnitor_naturality, hu]

/-- Transport a unit automorphism to the evaluated tensor product with a chosen inverse. -/
def localizedAutEvaluationEquiv {A Y : HP p} (e : A ⊗ Y ≅ 𝟙_ (HP p)) :
    Aut A ≃* (PLocal.R p)ˣ :=
  MulEquiv.ofBijective (readAut p e) ⟨readAut_injective p e, by
    intro u
    let a := (unitAutMulEquiv p).symm u
    refine ⟨.of ((λ_ A).symm ≪≫ whiskerRightIso a.asIso A ≪≫ (λ_ A)), ?_⟩
    apply Units.ext
    change unitEndEquiv p (.of (e.inv ≫ unitAction a.asIso.hom A ▷ Y ≫ e.hom)) = _
    rw [unitAction_eval, ← unitAutMulEquiv_val]
    exact congrArg Units.val ((unitAutMulEquiv p).apply_symm_apply u)⟩

theorem localizedAutEvaluationEquiv_unitAction {A Y : HP p} (e : A ⊗ Y ≅ 𝟙_ (HP p))
    (a : Aut (𝟙_ (HP p))) :
    localizedAutEvaluationEquiv p e (.of ((λ_ A).symm ≪≫ whiskerRightIso a.asIso A ≪≫ (λ_ A))) =
      unitAutMulEquiv p a := by
  apply Units.ext
  exact congrArg (fun m => unitEndEquiv p (.of m)) (unitAction_eval a.asIso.hom e)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
