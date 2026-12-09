module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.ParameterFamily
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
The full mapping space of a Kan complex at one vertex is the fibre of its
Milnor path fibration. This uses the original mapping-space cylinders with
both ends fixed, and identifies the constant cylinder with the fibre mark.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.MappingSpaceParameterFamily
open StableAdams.SectionedFibrationClassification.CylinderEndpointInclusion
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {X : SSet.{u}} (x : X _⦋0⦌)

private abbrev endpoint := Milnor.pathEnd X x
private abbrev pathMark := Milnor.pathBase X x
private abbrev endpointFibre := fibre (endpoint x) ((endpoint x).app _ (pathMark x))

private theorem fmUncurry_of {K : SSet.{u}} (G : K ⊗ Δ[1] ⟶ X)
    (h₀ : ιv K 0 ≫ G = SSet.const x) (h₁ : ιv K 1 ≫ G = SSet.const x) :
    fmUncurry (fmOf G h₀ h₁) = G := by
  rw [fmUncurry, fmOf_incl, PW.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
    Category.id_comp]

/-- The constant cylinder at the indicated vertex. -/
def fmapLoopMark : (FMap x x) _⦋0⦌ :=
  ⟨SSet.const x, by
    constructor <;> exact SSet.comp_const _ _⟩

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
