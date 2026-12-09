module

public import StableAdams.AlgebraicTopology.Localization.Spectra.DetectionCriterion
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.StableQuillenAdjunction
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.StableHomotopyLocalization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
open StableAdams.LevelToStableHomotopyGroup StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.AlgebraicPermutativeCategories.RankLocal.LocCrit

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev G (E : Spectrum.{0}) (n k : ℕ) :=
  Additive (HomotopyGroup (Fin (k+2)) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E n))) (E.rb n))

private def levelChart (E : Spectrum.{0}) (n k : ℕ) (h : Function.Bijective (levelToOrdered E n (k+2))) :
    G E n k ≃ₗ[ℤ] E.stableHomotopyGroup (orderedDegree n (k+2)) :=
  let f : G E n k →+ _ := AddMonoidHom.mk' (fun x => levelToOrdered E n (k+2) x.toMul)
    (fun x y => levelToOrdered_mul E n (k+1) x.toMul y.toMul)
  (AddEquiv.ofBijective f (show Function.Bijective f from h)).toIntLinearEquiv

variable (p : ℕ) [Fact p.Prime] (K : PtSSet.{0})
private abbrev A := (Lfree 0).obj K
private abbrev f := forgetSeq.map (centralUnit p (A K))
private abbrev E := forgetSeq.obj (A K)
private abbrev Z := forgetSeq.obj (Lc p (A K))

def nativeFreeZeroCentralUnitLevelMap (n k : ℕ) : G (E K) n k →ₗ[ℤ] G (Z p K) n k :=
  (basedHomotopyGroupHom (N := Fin (k+2)) (realMap (f p K) n).f (realMap (f p K) n).map_pt).toAdditive.toIntLinearMap

theorem nativeFreeZeroCentralUnit_levelLocalization (n k : ℕ)
    (hr : Function.Bijective (levelToOrdered (E K) n (k+2))) :
    IsLocalizedModule (Sp p) (nativeFreeZeroCentralUnitLevelMap p K n k) := by
  let e := levelChart (E K) n k hr
  have hJ := rlp_J_of_rlp_Jp p (central_unit_reflection p (A K)).2.2.1
  let d := levelChart (Z p K) n k (levelToOrdered_bijective (U_fibrant hJ).2.1 n (k+2))
  let w := ((piSeq (orderedDegree n (k+2))).map (centralUnit p (A K))).hom.toIntLinearMap
  have h : nativeFreeZeroCentralUnitLevelMap p K n k = d.symm.toLinearMap ∘ₗ w ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply d.injective
    change levelToOrdered (Z p K) n (k+2) (lev (f p K) n (k+2) x.toMul) = d (d.symm _)
    rw [LinearEquiv.apply_symm_apply]
    exact (levelToOrdered_natural (f p K) n (k+2) x.toMul).symm
  rw [h]
  exact IsLocalizedModule.of_linearEquiv (Sp p) _ d.symm (hf :=
    IsLocalizedModule.of_linearEquiv_right (Sp p) w e (hf := nativeFreeZeroCentralUnit_orderedLocalization p _ K))

end StableAdams.EvenPicardSpectrum.MayRectification
