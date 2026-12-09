module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.OverPoint
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.PositiveNormalFormULift
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.TerminalVertex
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.CubeCoordinates
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.CospanSpecial
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.CospanFamily

@[expose] public section

/-!
# The vertex of a mapping object given by a map

For reduced Γ-diagrams `P`, `V` and a map `p : P ⟶ V`, `vtxOf p` is the corresponding vertex of the
simplicial mapping object `mapC P V`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SimplicialCategory EnrichedCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OrderedComplexHomotopyLimit

open StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp
 StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord StableAdams.GammaSpaceHomotopyTheory.OrderedComplexCubeCoordinates
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal

attribute [local instance] bfModel

variable {m : ℕ} {Kc : OrdComplex m}
  (d : (KS.{u} Kc : SSet.{u + 1}) ⟶ StableAdams.SectionedFibrationClassification.Binerve.hcNerve.{u, u + 1} BSpecial.{u})

/-! ### The vertex of a map -/

/-- The vertex `p` of `𝓜(P, V)` of a map `p : P → V` (`= eHomEquiv p` at `Δ[0]`). -/
abbrev vtxOf {P V : GammaSpace.{u}} (p : P ⟶ V) : (mapC P V) _⦋0⦌ :=
  tensEps P (SSet.stdSimplex.obj ⦋0⦌) ≫ p

end StableAdams.GammaSpaceHomotopyTheory.OrderedComplexHomotopyLimit

end
