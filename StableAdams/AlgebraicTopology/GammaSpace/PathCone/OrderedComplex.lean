module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.CoherentDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.SpecialBifibrant
public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.FaceFiltration

@[expose] public section

/-!
# Finite ordered face complexes

* `OrdComplex m`: a finite ordered face complex `K ⊆ Δ[m]`, possibly empty: a set of nonempty
  vertex subsets closed under nonempty subsets;
* `OrdComplex.K`: its simplicial set, the actual union of these faces of `Δ[m]`
  (`StableAdams.SectionedFibrationClassification.FaceFill.ofFaces`); it is a finite simplicial set.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  SimplicialCategory EnrichedCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord

open StableAdams.SectionedFibrationClassification.OrdJoin StableAdams.SectionedFibrationClassification.FaceFill

/-- **A finite ordered face complex** `K ⊆ Δ[m]`, possibly empty. -/
structure OrdComplex (m : ℕ) where
  /-- the faces (nondegenerate simplices) as increasing vertex subsets -/
  faces : Set (Finset (Fin (m + 1)))
  nonempty : ∀ τ ∈ faces, τ.Nonempty
  closed : ∀ τ ∈ faces, ∀ σ, σ ⊆ τ → σ.Nonempty → σ ∈ faces

variable {m : ℕ} (Kc : OrdComplex m)

/-- The simplicial set of the complex: the union of its faces in `Δ[m]`. -/
abbrev OrdComplex.K : SSet.{u} := (ofFaces.{u} Kc.faces : SSet.{u})

instance : (Kc.K.{u}).Finite := inferInstance

instance {p : ℕ} (k : Fin (p + 2)) : Mono (SimplexCategory.δ k) := inferInstance

open StableAdams.SectionedFibrationClassification.BFGamma

attribute [local instance] StableAdams.SectionedFibrationClassification.BFGamma.bfModel

variable {Kc}

variable (d : Kc.K.{u + 1} ⟶ SimplicialNerve GammaSpace.{u}) (A : GammaSpace.{u})

variable (d' : Kc.K.{u + 1} ⟶ SimplicialNerve GammaSpace.{u}) (L : SSet.{u})

end StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.Ord

end
