module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.ProductQuotient
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.PointedSingularIso
public import StableAdams.Topology.CWComplex.Skeleton.Basic
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.GeneratorAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.LocalizedTwoSphere.LocalizationCells

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationStages

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

abbrev liftedGeneratorQ : TopCat.{0} :=
  quot (TopCat.of (ULift.{0} (jTarget.{0} s n k))) (range (jU.{0} s n k))

abbrev liftedGeneratorPt : liftedGeneratorQ s n k := quotPt _ _

def generatorQuotientUnlift : liftedGeneratorQ s n k ≃ₜ generatorQuotient s n k :=
  quotHomeo (Homeomorph.ulift (X := jTarget.{0} s n k))
    (by rintro _ ⟨x, rfl⟩; exact ⟨x.down, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨ULift.up x, rfl⟩)

theorem generatorQuotientUnlift_point :
    generatorQuotientUnlift s n k (liftedGeneratorPt s n k) = quotPt _ _ := rfl

theorem generatorQuotientUnlift_up (b : jTarget.{0} s n k) :
    generatorQuotientUnlift s n k (quotMap _ _ (ULift.up b)) = quotMap _ _ b := rfl

def liftedGeneratorSingIso :
    sQ (TopCat.of (ULift.{0} (jTarget.{0} s n k))) (range (jU.{0} s n k)) ≅
      sQ (TopCat.of (jTarget.{0} s n k)) (range (jMap.{0} s n k)) :=
  sTIso (TopCat.isoOfHomeo (generatorQuotientUnlift s n k)) _ _ rfl

theorem liftedGenerator_lpi_zero (p : ℕ) [Fact p.Prime]
    (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj
      (sQ (TopCat.of (ULift.{0} (jTarget.{0} s n k))) (range (jU.{0} s n k))))) :=
  lpi_iso_zero p q ((freeSpectrum 0).mapIso (liftedGeneratorSingIso s n k))
    (generatorQuotient_lpi_zero s n k p hs q)

end StableAdams.LocalizedTwoSphere.LocalizationStages
