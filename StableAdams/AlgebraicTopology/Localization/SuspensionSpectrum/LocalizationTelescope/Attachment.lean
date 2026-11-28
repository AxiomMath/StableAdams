module

public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.WedgeSplitting
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.EmbeddingRange
public import StableAdams.Topology.CWComplex.Skeleton.QuotientWedge
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.AcyclicQuotient
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.GeneratorAcyclic
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.GeneratorQuotientULift
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CoproductAcyclic
import StableAdams.Topology.CWComplex.Skeleton.CellQuotientSphere
import StableAdams.Topology.CWComplex.Skeleton.NoCells
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PLocalPicardGroup.SuspHomology
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.SmashingLocalization
open StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.LocalizedTwoSphere.LocalizationCells
open StableAdams.ArithmeticFractureSquare.NDR

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationStages

theorem nonempty_wedge_lpi_zero (p : ℕ) {ι : Type} (Q : ι → TopCat.{0})
    (b : ∀ i, Q i) (i₀ : ι) (hb : ∀ i, IsClosedHEP.{0} ({b i} : Set (Q i)))
    (q : ℤ) (hz : ∀ i, Subsingleton (lpi p q ((freeSpectrum 0).obj (sK Q b i)))) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj (sWq Q b))) := by
  let e : (freeSpectrum 0).obj (sC Q b i₀) ≅
      ∐ fun i ↦ (freeSpectrum 0).obj (sK Q b i) :=
    (isColimitCofanMkObjOfIsColimit (freeSpectrum 0) (sK Q b) (psi Q b i₀)
      (isColimit_psi Q b i₀)).coconePointUniqueUpToIso
      (coproductIsCoproduct _)
  have hc := lpi_iso_zero p q e (coproduct_lpi_zero p (sK Q b) q hz)
  exact subsingleton_of_bijective _
    (lpiMap_bijective_of_WJp p q _
      (WOmega_le_WJp p _ (levelW_le_WOmega _ (freeSplitW_levelW Q b i₀ hb)))) hc

theorem full_quotient_lpi_zero (p : ℕ) (T : TopCat.{0}) (A : Set T)
    (hA : ∀ x, x ∈ A) (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj (sQ T A))) :=
  subsingleton_of_bijective_inv _
    (lpiMap_bijective_of_WJp p q _
      (WOmega_le_WJp p _ (levelW_le_WOmega _
        (freeMap_levelW_of_weak 0 _ (sQToZ_weak T A hA)))))
    (lpi_zero p q (isZero_G_zP (freeSpectrum 0)))

theorem attachment_quotient_lpi_zero (p : ℕ) {ι : Type}
    {A B : ι → TopCat.{0}} {j : ∀ i, A i ⟶ B i}
    (c : ∀ i, TopCat.RelativeCWComplex (j i))
    {X : Type} [TopologicalSpace X] (a : ∀ i, C(A i, X)) (q : ℤ)
    (hz : ∀ i, Subsingleton (lpi p q ((freeSpectrum 0).obj (sQ (B i) (range (j i)))))) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj
      (sQ (attY (isEmbedding_of_relCW c) a) (attBase (isEmbedding_of_relCW c) a)))) := by
  classical
  rcases isEmpty_or_nonempty ι with he | hn
  · letI := he
    exact full_quotient_lpi_zero p _ _ (catAttach_base_surjective _ _) q
  · let i₀ : ι := Classical.choice hn
    let e : sQ (attY (isEmbedding_of_relCW c) a) (attBase (isEmbedding_of_relCW c) a) ≅
        sW j :=
      sTIso (TopCat.isoOfHomeo (attWedgeHomeo (isEmbedding_of_relCW c) a)) _ _ rfl
    exact lpi_iso_zero p q ((freeSpectrum 0).mapIso e)
      (nonempty_wedge_lpi_zero p (cellQ j) (cellPt j) i₀
        (fun i ↦ cellPt_closedHEP (c i)) q hz)

variable {S : Submonoid ℤ} {ι : Type} (g : ι → JIdx S)

abbrev generatorA (i : ι) : TopCat.{0} := TopCat.of (ULift.{0} (JIdx.A.{0} (g i)))
abbrev generatorB (i : ι) : TopCat.{0} := TopCat.of (ULift.{0} (JIdx.Bj.{0} (g i)))
abbrev generatorJ (i : ι) : generatorA g i ⟶ generatorB g i :=
  jU.{0} ((g i).s : ℤ) (g i).n (g i).k

def generatorCW (i : ι) : TopCat.RelativeCWComplex (generatorJ g i) :=
  jRelCWU.{0} ((g i).s : ℤ) (g i).n (g i).k

variable {X : Type} [TopologicalSpace X] (a : ∀ i, C(generatorA g i, X))

theorem generator_attachment_quotient_lpi_zero (p : ℕ) [Fact p.Prime]
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (q : ℤ) :
    Subsingleton (lpi p q ((freeSpectrum 0).obj
      (sQ (attY (isEmbedding_of_relCW (generatorCW g)) a)
        (attBase (isEmbedding_of_relCW (generatorCW g)) a)))) :=
  attachment_quotient_lpi_zero p (generatorCW g) a q
    (fun i ↦ liftedGenerator_lpi_zero ((g i).s : ℤ) (g i).n (g i).k p
      (hS (g i).s.property) q)

theorem generator_attachment_WJp (p : ℕ) [Fact p.Prime]
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (x₀ : X) :
    WJp p ((freeSpectrum 0).map
      (singPtMap (TopCat.ofHom (catInBase (isEmbedding_of_relCW (generatorCW g)) a)) x₀)) :=
  singPtMap_WJp p (TopCat.ofHom (catInBase (isEmbedding_of_relCW (generatorCW g)) a))
    (catInBase_isClosedHEP.{0, 0} (generatorCW g) a).1.isEmbedding x₀
    (catInBase_isClosedHEP.{0, 0} (generatorCW g) a).2.2
    (generator_attachment_quotient_lpi_zero g a p hS)

end StableAdams.LocalizedTwoSphere.LocalizationStages
