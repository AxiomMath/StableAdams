module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Defs
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory Limits MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
attribute [-instance] CategoryTheory.catToReflQuiver

def productWith
 (c : IsCommMonObj SymmetricSequence.sphere)
 (h : HasCoequalizers SymmetricSequence.{0})
 {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) : 𝟙_ SymmetricSpectrum ⟶ K := by
 letI := c
 letI := h
 exact (ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ MonObj.mul

theorem productWith_independent
 (c c' : IsCommMonObj SymmetricSequence.sphere)
 (h h' : HasCoequalizers SymmetricSequence.{0})
 {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 productWith c h g f = productWith c' h' g f := by
 cases Subsingleton.elim c c'
 cases Subsingleton.elim h h'
 rfl

end StableAdams.EilenbergMacLanePiZero
