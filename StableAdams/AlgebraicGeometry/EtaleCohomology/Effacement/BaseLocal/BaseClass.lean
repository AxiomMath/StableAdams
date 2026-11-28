/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full opens of `AffPt A` as the analytic space of `Spec A`

* `fullOpenIso`: an open of `AffPt A` containing every point is isomorphic to the analytic space
  `ptFunctor.obj (Over.mk (specStr A))` of `Spec A`, through `affPtHomeomorph A`
  (`fullOpenIso_hom_apply`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial
 StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k]

/-- An open of `AffPt A` containing every point, identified with the analytic space of `Spec A`. -/
def fullOpenIso {A : Type} [CommRing A] [Algebra ℂ A] (U : Opens (TopCat.of (AffPt A))) (hU : ∀ x, x ∈ U) :
    TopCat.of U ≅ ptFunctor.obj (Over.mk (specStr A)) :=
  TopCat.isoOfHomeo ((Homeomorph.setCongr (Set.eq_univ_of_forall hU)).trans
    ((Homeomorph.Set.univ _).trans (affPtHomeomorph A)))

lemma fullOpenIso_hom_apply {A : Type} [CommRing A] [Algebra ℂ A] (U : Opens (TopCat.of (AffPt A)))
    (hU : ∀ x, x ∈ U) (x : U) : (fullOpenIso U hU).hom x = affPtHomeomorph A x.1 := rfl

variable {A B A' : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra.FiniteType ℂ B] [CommRing A'] [Algebra ℂ A'] [Algebra.FiniteType ℂ A'] {d : ℕ}

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
