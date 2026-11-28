module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.SequentialLocalization
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.Homology
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Rectification.FoldAction
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.McDuffSegalGroupCompletion

variable (R : Type u) [CommRing R] (B : GammaSpace.{u}) (hB : B.IsSpecial)
variable (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ)

theorem actH_eq_rectified_conjugate :
    actH R B hB v q =
      (eH R B hB q).inv ≫
        SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ (wLift B v)))
          (ModuleCat.of R R) q ≫ (eH R B hB q).hom := by
  apply (cancel_epi (eH R B hB q).hom).1
  rw [Iso.hom_inv_id_assoc]
  simpa only [zL_wLift] using (eH_lT R B hB (wLift B v) q).symm

theorem actH_isIso (hg : SegalSpectrification.CoherentGamma.IsGrouplike (GrouplikeOmegaSpectrum.spB B hB)) :
    IsIso (actH R B hB v q) := by
  haveI := isIso_homologyMap_of_weak R
    (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR B).app _ (wLift B v)))
    (GrouplikeOmegaSpectrum.lT_weak (GrouplikeOmegaSpectrum.rInv_AB B hB hg) _) q
  rw [actH_eq_rectified_conjugate]
  infer_instance

theorem actH_bijective (hg : SegalSpectrification.CoherentGamma.IsGrouplike (GrouplikeOmegaSpectrum.spB B hB)) :
    Function.Bijective (actH R B hB v q).hom := by
  haveI := actH_isIso R B hB v q hg
  exact (ConcreteCategory.isIso_iff_bijective (actH R B hB v q)).1 inferInstance

end StableAdams.McDuffSegalGroupCompletion
