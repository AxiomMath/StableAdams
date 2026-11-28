module

public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.PointedSingularIso
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.QuotientSmash
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensorMappingCone
public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.CylinderQuotient
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.SingularSmash
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Topology Set
open scoped ZeroObject
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SmashingLocalization
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.SectionedFibrationClassification.PointedSingularSmash

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

theorem lpi_iso_zero (p : ℕ) (q : ℤ) {E F : SymmetricSpectrum} (e : E ≅ F)
    (hF : Subsingleton (lpi p q F)) : Subsingleton (lpi p q E) :=
  subsingleton_of_bijective_inv _ (lpiMap_bijective_of_WJp p q e.hom
    (MorphismProperty.of_isIso (WJp p) e.hom)) hF

theorem lpi_to_zero_WJp (p : ℕ) (E : SymmetricSpectrum)
    (hE : ∀ q : ℤ, Subsingleton (lpi p q E)) :
    WJp p (0 : E ⟶ (0 : SymmetricSpectrum)) := by
  refine (WJp_iff_smash_WOmega p _).2 ((WOmega_iff_piSeq_omegaRep _).2 fun q ↦ ?_)
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (lpiMap p q (0 : E ⟶ (0 : SymmetricSpectrum)))
  have hz := lpi_zero p q (isZero_zero SymmetricSpectrum)
  exact ⟨fun a b _ ↦ @Subsingleton.elim _ (hE q) a b,
    fun b ↦ ⟨0, @Subsingleton.elim _ hz _ _⟩⟩

theorem lpi_tensor_zero (p : ℕ) (E F : CofSp)
    (hE : ∀ q : ℤ, Subsingleton (lpi p q E.obj)) (q : ℤ) :
    Subsingleton (lpi p q (E.obj ⊗ F.obj)) := by
  have hw := whiskerLeft_WJp_of_cof p F.property (0 : E.obj ⟶ (0 : SymmetricSpectrum))
    E.property zero_cof (lpi_to_zero_WJp p E.obj hE)
  have hz : Subsingleton (lpi p q (F.obj ⊗ E.obj)) :=
    subsingleton_of_bijective_inv _ (lpiMap_bijective_of_WJp p q _ hw)
      (lpi_zero p q (TensorCone.tensor_zero_isZero F.obj))
  exact lpi_iso_zero p q (β_ E.obj F.obj) hz

theorem free_tensor_lpi_zero (p : ℕ) (K L : PointedSSet.{0})
    (hK : ∀ q : ℤ, Subsingleton (lpi p q ((freeSpectrum 0).obj K))) (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj (K ⊗ L))) :=
  lpi_iso_zero p q (Functor.Monoidal.μIso (freeSpectrum 0) K L).symm
    (lpi_tensor_zero p (fzC.obj K) (fzC.obj L) hK q)

variable (s : ℤ) (n : ℕ) [NeZero n] (k p : ℕ) [Fact p.Prime]
  (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p)

include hs in
theorem cylinderSing_lpi_zero (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj (sing (cylinderQuotientPt s n)))) :=
  lpi_iso_zero p q ((freeSpectrum 0).mapIso (sTSing (cylinderQuotientPt s n))).symm
    (cylinderQuotient_zero s n p hs q)

include hs in
theorem quotientSmash_lpi_zero (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj (sing (quotientSmash s n k)))) :=
  subsingleton_of_bijective _
    (lpiMap_bijective_of_WJp p q _
      (WOmega_le_WJp p _ (levelW_le_WOmega _
        (freeMap_levelW_of_weak 0 _ (quotientChi_weak s n k)))))
    (free_tensor_lpi_zero p (sing (cylinderQuotientPt s n)) (sing (cubeQuotientPt k))
      (cylinderSing_lpi_zero s n p hs) q)

def generatorSingSmashIso :
    sQ (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k)) ≅
      sing (quotientSmash s n k) :=
  sTIso (TopCat.isoOfHomeo (generatorSmashHomeo s n k)) _ _
    (generatorSmashHomeo_point s n k) ≪≫ sTSing (quotientSmash s n k)

include hs in
theorem generatorQuotient_lpi_zero (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj
      (sQ (TopCat.of (jTarget.{0} s n k)) (Set.range (jMap.{0} s n k))))) :=
  lpi_iso_zero p q ((freeSpectrum 0).mapIso (generatorSingSmashIso s n k))
    (quotientSmash_lpi_zero s n k p hs q)

end StableAdams.LocalizedTwoSphere.LocalizationCells
