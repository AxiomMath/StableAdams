module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CospanEdge
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.StrictAssociativity
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.Concatenation
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.FunctionComplexEssSurj

@[expose] public section

/-!
# The endpoint inclusions of the cylinder

For a simplicial set `X` and `e : Fin 2`, `ιv X e : X ⟶ X ⊗ Δ[1]` is the inclusion at the vertex
`e` of `Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace CylinderEndpointInclusion

universe u v

open SSet IterPB3 IterPB6 MapInv MapPathT StableAdams.GammaSpaceHomotopyTheory PW SSet.modelCategoryQuillen HomotopicalAlgebra

/-- The inclusion `X → X ⊗ Δ[1]` at the vertex `e`. -/
noncomputable abbrev ιv (X : SSet.{v}) (e : Fin 2) : X ⟶ X ⊗ Δ[1] := lift (𝟙 X) (SSet.const (vtx e))

variable (c : Ch.{u})

end CylinderEndpointInclusion

end StableAdams.SectionedFibrationClassification
