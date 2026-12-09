module

import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LocalizationUnit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.FreeZero
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelLocalization
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnitLocalization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.SphereStabilization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LocalizationUnitNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SegalSphereSpectrum.SphereCells StableAdams.LevelToStableHomotopyGroup
open StableAdams.AlgebraicPermutativeCategories.RankLocal.LocCrit
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
private def topGrp {A B : PtTop.{0}} (k : ℕ) (f : A ⟶ B) :=
  (HomotopyGroup.mapHom (N := Fin (k+2)) f.f f.map_pt).toAdditive.toIntLinearMap

private abbrev grp {A B : PtSSet.{0}} (k : ℕ) (f : A ⟶ B) := topGrp k (rmap f)

private theorem grp_comp {A B C : PtSSet.{0}} (k : ℕ) (f : A ⟶ B) (g : B ⟶ C) :
    grp k (f ≫ g) = (grp k g).comp (grp k f) := by
  apply LinearMap.ext
  intro x
  change topGrp k (rmap (f ≫ g)) x = _
  rw [rmap_comp]
  exact (HomotopyGroup.map_comp_apply _ (rmap g).map_pt _ (rmap f).map_pt x.toMul).symm

private theorem grp_iso {A B : PtSSet.{0}} (k : ℕ) (f : A ≅ B) : Function.Bijective (grp k f.hom) := by
  have h (V : PtSSet.{0}) (x : _) : grp k (𝟙 V) x = x := by
    have e : rmap (𝟙 V) = 𝟙 (rp V) := by
      apply PtTop.hom_ext
      change (SSet.toTop.map (PtSSet.toSSet.map (𝟙 V))).hom = _
      rw [PtSSet.toSSet.map_id, SSet.toTop.map_id]
      rfl
    change topGrp k (rmap (𝟙 V)) x = _
    rw [e]
    exact HomotopyGroup.map_id_apply x.toMul
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨grp k f.inv, ?_, ?_⟩
  · intro x
    change (LinearMap.comp (grp k f.inv) (grp k f.hom)) x = _
    rw [← grp_comp, f.hom_inv_id]
    exact h _ _
  · intro x
    change (LinearMap.comp (grp k f.hom) (grp k f.inv)) x = _
    rw [← grp_comp, f.inv_hom_id]
    exact h _ _

variable (p : ℕ) [Fact p.Prime] (m k : ℕ)
local notation "K" => symSphere.E (2*m+2)
local notation "A" => PtTop.sing (commonRealPointed (singularLocalTwoSphere p) m)
local notation "u" => originalPositiveIntegralSimplicialUnit p m
private abbrev reflectedInput := (Rlev 0).map ((LcFun p).map ((Lfree 0).map (u)))
local notation "w" => reflectedInput p m

private theorem integralCentralLoc (hr : k+2 ≤ 2*(2*m+2)-2) :
    IsLocalizedModule (Sp p) (grp k (positiveFreeZeroCentralUnit p K)) := by
  have h := (positiveFreeZeroStabilize_bijective_iff (K) (k+2)).1
    (positiveFreeZeroSphereStabilize_bijective (2*m+1) (k+2) (by omega) hr)
  have hl := nativeFreeZeroCentralUnit_levelLocalization p (K) 0 k h
  let a := (adjN 0).unit.app (K)
  let _ := FreeZeroUnit.adjN_unit_isIso (K)
  let c := (Rlev 0).map (centralUnit p ((Lfree 0).obj (K)))
  have eqn : grp k c = nativeFreeZeroCentralUnitLevelMap p (K) 0 k := by
    apply LinearMap.ext
    intro x
    induction x using Quotient.inductionOn with | h a => exact rfl
  change IsLocalizedModule _ (grp k (a ≫ c))
  rw [grp_comp, eqn]
  exact (IsLocalizedModule.comp_iff_of_bijective_right _ _ (grp_iso k (asIso a))).2 hl

theorem originalPositiveCentralUnit_bijective_of_reflectedSphere (hr : k+2 ≤ 2*(2*m+2)-2)
    (hw : Function.Bijective (grp k (w))) :
    Function.Bijective (grp k (positiveFreeZeroCentralUnit p A)) := by
  let f := grp k (u)
  let g := grp k (positiveFreeZeroCentralUnit p A)
  have hf : IsLocalizedModule (Sp p) f := originalPositiveIntegralSimplicialUnit_localization p m k
  have he : g.comp f = (grp k (w)).comp (grp k (positiveFreeZeroCentralUnit p K)) := by
    exact (grp_comp k _ _).symm.trans ((congrArg (grp k) (positiveFreeZeroCentralUnit_naturality p (u))).trans (grp_comp k _ _))
  have hg : IsLocalizedModule (Sp p) (g.comp f) := by
    rw [he]
    exact (IsLocalizedModule.comp_iff_of_bijective_left _ _ hw).2 (integralCentralLoc p m k hr)
  have eqn := IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp (Sp p) f g
  change Function.Bijective g
  rw [← eqn]
  exact (IsLocalizedModule.linearEquiv (Sp p) f (g.comp f)).bijective

private theorem grp_bij_iff {V W : PtSSet.{0}} (n : ℕ) (f : V ⟶ W) :
    Function.Bijective (grp n f) ↔ Function.Bijective (hπMap (n+2) (rmap f)) := by
  have e : (fun x => grp n f x) = hπMap (n+2) (rmap f) := by
    funext x
    induction x using Quotient.inductionOn with | h a => exact rfl
  exact congrArg Function.Bijective e |>.to_iff

theorem originalPositiveCentralUnit_bijective_of_free_WJp (hr : k+2 ≤ 2*(2*m+2)-2)
    (hf : WJp p ((Lfree 0).map (originalPositiveIntegralSimplicialUnit p m))) :
    Function.Bijective (hπMap (k+2) (rmap (positiveFreeZeroCentralUnit p
      (PtTop.sing (commonRealPointed (singularLocalTwoSphere p) m))))) := by
  apply (grp_bij_iff _ _).1
  apply originalPositiveCentralUnit_bijective_of_reflectedSphere p m k hr
  apply (grp_bij_iff _ _).2
  exact (RelativeCategoryHammocks.LoopWeak.bijective_hgMap_iff _ _).2
    ((LcFun_map_levelW p _ hf 0).2 (k+1) _)

end StableAdams.EvenPicardSpectrum.MayRectification
