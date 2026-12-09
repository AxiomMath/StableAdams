module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.OrderedComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Faces of an ordered complex as `SufCone` face data

The cone coordinates of an ordered complex are indexed
by nondegenerate `r`-simplices `σ` of `K = Kc.K` (`ND Kc r`) with cube coordinates
`Fin r`; `StableAdams.SectionedFibrationClassification.SufCone` indexes them by pairs `(t, B)` with `Adm K t B` (final
vertex `t`, nonfinal vertices `B`), with cube coordinates the elements of `B`.

* `KS Kc`: the complex as a subcomplex of `Δ[m]` (literally `Kc.K`);
* `vf σ`: the vertex function of a simplex, `tS σ = vf σ last`, `BS σ = {vf σ j.castSucc}`,
  `admS σ : Adm (KS Kc) (tS σ) (BS σ)`;
* `idx σ b`: the position of a nonfinal vertex `b`;
* `sxR r h hr`: the `r`-face on `insert t B` for `h : Adm (KS Kc) t B`, `B.card = r`;
* the face, prefix and object identities used to translate the face equations.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SimplicialCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OrderedComplexCubeCoordinates

open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp
 StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord

variable {m : ℕ}

/-- **The ordered complex as a subcomplex of `Δ[m]`** (its simplicial set is literally `Kc.K`). -/
abbrev KS (Kc : OrdComplex m) : (Δ[m] : SSet.{u + 1}).Subcomplex :=
  StableAdams.SectionedFibrationClassification.FaceFill.ofFaces.{u + 1} Kc.faces

variable {Kc : OrdComplex m}

/-! ### Faces of `KS` -/

/-! ### Final and nonfinal vertices -/

/-! ### Nondegenerate simplices are determined by their vertex sets -/

/-! ### The face on a vertex set -/

/-! ### Faces and prefixes -/

/-! ### Objects -/

end StableAdams.GammaSpaceHomotopyTheory.OrderedComplexCubeCoordinates

end
