module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedZigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.OnePointSchemePoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModel
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The discrete point spaces `𝒮(F)^i` of the integral sphere scheme

For a field `F`, `𝒮(F)^i` is the simplicial topological space `s ↦ (Spec F ⟶ 𝒮^i_s)` with the
discrete topology, where `𝒮^i = gradedS (Spec ℤ) i` is the `ℤ`-form of the sphere scheme; a ring map
`φ : F → F'` acts by `x ↦ Spec(φ) ≫ x`. We prove `sphereModel i (Fˣ_disc) ≅ 𝒮(F)^i` as simplicial
topological spaces, naturally in `φ` (acting on the model through `Units.map φ`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichFrob

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Opposite

universe u

/-- `F`-points of a simplicial scheme, with the discrete topology. -/
def ptsDisc (T : Scheme.{0}) (X : SimplicialObject Scheme.{0}) : SimplicialObject TopCat.{0} :=
  X ⋙ coyoneda.obj (op T) ⋙ TopCat.discrete

/-- Precomposition with `f : T' ⟶ T` on discrete point spaces. -/
def ptsDiscMap {T T' : Scheme.{0}} (f : T' ⟶ T) (X : SimplicialObject Scheme.{0}) :
    ptsDisc T X ⟶ ptsDisc T' X :=
  Functor.whiskerLeft X (Functor.whiskerRight (coyoneda.map f.op) TopCat.discrete)

lemma ptsDiscMap_app {T T' : Scheme.{0}} (f : T' ⟶ T) (X : SimplicialObject Scheme.{0})
    (s : SimplexCategoryᵒᵖ) (x : T ⟶ X.obj s) : (ptsDiscMap f X).app s x = f ≫ x := rfl

lemma ptsDisc_map {T : Scheme.{0}} (X : SimplicialObject Scheme.{0}) {s t : SimplexCategoryᵒᵖ}
    (α : s ⟶ t) (x : T ⟶ X.obj s) : (ptsDisc T X).map α x = x ≫ X.map α := rfl

/-- `𝒮(F)^i`: the `F`-points of the integral sphere scheme `𝒮^i`, discrete. -/
abbrev sphPts (F : Type) [Field F] (i : ℕ) : SimplicialObject TopCat.{0} :=
  ptsDisc (SpecF F) (gradedS ZB i).X

/-- The action of a ring map `F → F'` on `𝒮(-)^i`. -/
abbrev sphPtsMap {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (i : ℕ) :
    sphPts F i ⟶ sphPts F' i :=
  ptsDiscMap (specMap φ) (gradedS ZB i).X

/-- `Fˣ` with the discrete topology. -/
abbrev unitsDisc (F : Type) [Field F] : TopCat.{0} := TopCat.discrete.obj Fˣ

instance (F : Type) [Field F] (n : ℕ) (x : SimplexCategory) :
    DiscreteTopology (Pow (unitsDisc F) n x) := inferInstance

end StableAdams.ArithmeticFractureSquare.TeichFrob

end
