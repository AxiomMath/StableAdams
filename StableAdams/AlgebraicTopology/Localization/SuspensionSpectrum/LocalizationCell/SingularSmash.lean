module

public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.QuotientSmash
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.SmashCounit
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.CubeQuotient
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.QuotientCWType
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Topology.Category.CGWH.Smash.BasedHomotopyEquiv
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounitHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedSmashPower
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCWCounit StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence
open StableAdams.SectionedFibrationClassification.PointedSingularSmash StableAdams.SectionedFibrationClassification.PointedSingularCounit
open StableAdams.SectionedFibrationClassification.PointedSingularCWWeak StableAdams.SectionedFibrationClassification.TopSmashBasedHomotopy
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

theorem counitSmash_weak_of_cwType (A B : PtCGWH.{0})
    (hA : IsClosedHEP.{0} ({A.pt} : Set A)) (hAc : HasPointedCWType A A.pt)
    (hB : IsClosedHEP.{0} ({B.pt} : Set B)) (hBc : HasPointedCWType B B.pt) :
    Serre.IsCubicalWeakEquivalence (counitSmash A B) := by
  obtain ⟨e, he⟩ := exists_counit_basedHomotopyEquiv A hA
    (PointedCWHomotopyType.hasCWType_of_hasPointedCWType hAc)
  obtain ⟨f, hf⟩ := exists_counit_basedHomotopyEquiv B hB
    (PointedCWHomotopyType.hasCWType_of_hasPointedCWType hBc)
  let h : TopSmash A.pt B.pt ≃ₜ ((A ⊗ B : PtCGWH.{0}) : Type) :=
    topSmashHomeo (Homeomorph.refl A) (Homeomorph.refl B) rfl rfl
  have hw := Serre.isCubicalWeakEquivalence_of_homotopyEquiv
    (PointedCWHomotopyType.BasedHomotopyEquiv.toHomotopyEquiv (bothEquiv e f))
  have hc : counitSmash A B = (h : C(_, _)).comp (bothEquiv e f).toFun := by
    ext z
    induction z using Quot.ind with
    | mk p =>
      change PtCGWH.sm (counit A (show _ × _ from p).1)
        (counit B (show _ × _ from p).2) =
        PtCGWH.sm (e.toFun (show _ × _ from p).1) (f.toFun (show _ × _ from p).2)
      rw [he, hf]
  rw [hc]
  exact (Serre.isCubicalWeakEquivalence_homeomorph h).comp hw

theorem chi_weak_of_cwType (A B : PtCGWH.{0})
    (hA : IsClosedHEP.{0} ({A.pt} : Set A)) (hAc : HasPointedCWType A A.pt)
    (hB : IsClosedHEP.{0} ({B.pt} : Set B)) (hBc : HasPointedCWType B B.pt) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (chi A B).right := by
  apply SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
  apply (counit_weak (A ⊗ B)).of_comp
  have h : (counit (A ⊗ B)).comp (SSet.toTop.map (chi A B).right).hom =
      (counitSmash A B).comp (realizationSmash (sing A) (sing B) : C(_, _)) :=
    ContinuousMap.ext (counit_square A B)
  rw [h]
  exact (counitSmash_weak_of_cwType A B hA hAc hB hBc).comp
    (Serre.isCubicalWeakEquivalence_homeomorph (realizationSmash (sing A) (sing B)))

theorem quotientChi_weak (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (chi (cylinderQuotientPt s n) (cubeQuotientPt k)).right :=
  chi_weak_of_cwType _ _ (cylinderQuotient_closedHEP s n)
    (cylinderQuotient_hasPointedCWType s n) (cubeQuotient_closedHEP k)
    (cubeQuotient_hasPointedCWType k)

end StableAdams.LocalizedTwoSphere.LocalizationCells
