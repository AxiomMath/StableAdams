module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.HomologyDetection
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.BottomDegree
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.AcyclicQuotient
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.Cylinder
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PLocalPicardGroup.SuspHomology StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SmashingLocalization StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.LocalizedTwoSphere.LocalizationDegree
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

theorem qcof_lpi_zero_of_WJp (p : ℕ) {E E' : SymmetricSpectrum} (f : E ⟶ E')
    (hf : WJp p f) (q : ℤ) : Subsingleton (lpi p q (qcof f)) :=
  (lpi_qcof_iff p q f).2
    (cone_subsingleton_of (tensor_cof (Rp_cof p) (cofRep_cofibrant E))
      (tensor_cof (Rp_cof p) (cofRep_cofibrant E')) (Rp p ◁ cofRep.map f) q
      (lpiMap_bijective_of_WJp p (q - 1) f hf).1
      (lpiMap_bijective_of_WJp p q f hf).2)

variable (s : ℤ) (n : ℕ) [NeZero n]

theorem cylinder_range_closedHEP : IsClosedHEP.{0} (Set.range (i s n)) :=
  ⟨(StableAdams.ArithmeticFractureSquare.SphereDegreeGen.isClosedEmbedding_i s n).isClosed_range,
    hasHEP_incl_range (i s n) (StableAdams.ArithmeticFractureSquare.SphereDegreeGen.hasHEP_i s n)⟩

theorem cylinder_range_inclusion_WJp (p : ℕ) [Fact p.Prime]
    (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) :
    WJp p ((freeSpectrum 0).map
      (iP (TopCat.of (B s n)) (Set.range (i s n)) (bBase s n) ⟨sphereBase n, rfl⟩)) := by
  let φ := TopCat.ofHom (i s n)
  have hφ : IsEmbedding φ := (StableAdams.ArithmeticFractureSquare.SphereDegreeGen.isClosedEmbedding_i s n).isEmbedding
  have hi : WJp p ((freeSpectrum 0).map (singPtMap φ (sphereBase n))) :=
    cylinder_bottom_WJp s n p hs
  change WJp p ((freeSpectrum 0).map
    (iP (TopCat.of (B s n)) (Set.range φ) (φ (sphereBase n)) ⟨sphereBase n, rfl⟩))
  rw [← rangeIso_inv_singPtMap φ hφ (sphereBase n), Functor.map_comp]
  exact (WJp p).comp_mem _ _ (MorphismProperty.of_isIso (WJp p) _) hi

theorem cylinderQuotient_zero (p : ℕ) [Fact p.Prime]
    (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj
      (sQ (TopCat.of (B s n)) (Set.range (i s n))))) :=
  lpi_of_HIso p
    (singQcofIso (TopCat.of (B s n)) (Set.range (i s n)) (bBase s n)
      ⟨sphereBase n, rfl⟩ (cylinder_range_closedHEP s n)).symm q
    (qcof_lpi_zero_of_WJp p _ (cylinder_range_inclusion_WJp s n p hs) q)

end StableAdams.LocalizedTwoSphere.LocalizationCells
