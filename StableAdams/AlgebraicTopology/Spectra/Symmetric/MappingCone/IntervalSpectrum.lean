module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
open scoped ZeroObject
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

abbrev pointSpectrum : SymmetricSpectrum := (freeSpectrum 0).obj (⊥_ PointedSSet.{0})

theorem pointSpectrum_zero : IsZero pointSpectrum := by
  let hI : IsInitial pointSpectrum := freeZero_isInitial initialIsInitial
  let hT : IsTerminal pointSpectrum := freeZero_isTerminal initialIsInitial
  exact ⟨fun X ↦ ⟨⟨⟨hI.to X⟩, fun f ↦ hI.hom_ext f _⟩⟩,
    fun X ↦ ⟨⟨⟨hT.from X⟩, fun f ↦ hT.hom_ext f _⟩⟩⟩

scoped instance symmetricZeroObject : HasZeroObject SymmetricSpectrum :=
  pointSpectrum_zero.hasZeroObject

scoped instance symmetricZeroMorphisms : HasZeroMorphisms SymmetricSpectrum :=
  pointSpectrum_zero.hasZeroMorphisms

abbrev externalTensor (A : SymmetricSpectrum) (K : SSet.{0}) : SymmetricSpectrum :=
  A ⊗ (freeSpectrum 0).obj (plus.obj K)

abbrev intervalSpectrum : SymmetricSpectrum := (freeSpectrum 0).obj Iplus

def intervalEnd (i : Fin 2) : 𝟙_ SymmetricSpectrum ⟶ intervalSpectrum :=
  Functor.LaxMonoidal.ε (freeSpectrum 0) ≫ (freeSpectrum 0).map (endpt i)

end StableAdams.IntervalObjectMappingCone
