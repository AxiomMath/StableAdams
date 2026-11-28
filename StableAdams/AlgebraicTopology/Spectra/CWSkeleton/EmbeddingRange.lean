module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
public import StableAdams.Topology.CWComplex.Skeleton.Basic
public import StableAdams.Tactic.Extensions
public import StableAdams.Topology.CWComplex.Skeleton.NoCells
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.SmashMixedGenerators
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.CompactRetract
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.HomotopyInvariance
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Product.Binary
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Defs

@[expose] public section

/-!
# The singular inclusion of the range of an embedding

For an embedding `φ : P ⟶ Q` with a basepoint `x₀ : P`, **`rangeIso`** identifies `Sing P` with
`Sing (range φ)` as pointed simplicial sets (`pointSingMap` at `IsEmbedding.toHomeomorph`), and
**`rangeIso_hom_iP`**: followed by the singular inclusion `Sing (range φ) ⟶ Sing Q` it is
**`singPtMap φ`** `= pointSingMap φ`, the actual pointed singular map of `φ`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra HomotopicalAlgebra
open scoped ZeroObject
open StableAdams.IntervalObjectMappingCone

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section General

variable {P Q : TopCat.{0}} (φ : P ⟶ Q) (hφ : IsEmbedding φ) (x₀ : P)

/-- The pointed singular map of `φ`. -/
def singPtMap : sT P x₀ ⟶ sT Q (φ x₀) := ptMap (pointSingMap φ rfl)

/-- `P ≃ₜ range φ`. -/
abbrev rangeHomeo : P ≃ₜ TopCat.of (range φ) := hφ.toHomeomorph

/-- The homeomorphism as an isomorphism of spaces. -/
abbrev rangeTopIso : P ≅ TopCat.of (range φ) := TopCat.isoOfHomeo (rangeHomeo φ hφ)

theorem rangeHomeo_pt : (rangeTopIso φ hφ).hom x₀ = (⟨φ x₀, stepPt_mem x₀⟩ : TopCat.of (range φ)) := rfl

/-- **`Sing P ≅ Sing (range φ)`** as pointed simplicial sets. -/
def rangeIso : sT P x₀ ≅ sA Q (range φ) (φ x₀) (stepPt_mem x₀) :=
  Under.isoMk (TopCat.toSSet.mapIso (rangeTopIso φ hφ)) (pointSingMap (rangeTopIso φ hφ).hom (rangeHomeo_pt φ hφ x₀)).hs

/-- **Followed by the singular inclusion, it is the pointed singular map of `φ`.** -/
theorem rangeIso_hom_iP : (rangeIso φ hφ x₀).hom ≫ iP Q (range φ) (φ x₀) (stepPt_mem x₀) = singPtMap φ x₀ := by
  apply Under.UnderMorphism.ext
  change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map φ
  rw [← Functor.map_comp]
  rfl

theorem rangeIso_inv_singPtMap :
    (rangeIso φ hφ x₀).inv ≫ singPtMap φ x₀ = iP Q (range φ) (φ x₀) (stepPt_mem x₀) := by
  rw [← rangeIso_hom_iP φ hφ x₀, Iso.inv_hom_id_assoc]

variable (G : PointedSSet.{0} ⥤ SymmetricSpectrum) [PreservesColimitsOfShape WalkingSpan G]

end General

end StableAdams.ConnectiveComplexKTheory.CWTransport
