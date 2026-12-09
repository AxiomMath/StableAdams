module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Isomorphisms of simplicial sets realize to homeomorphisms

* `realIsoHomeo`: an isomorphism of simplicial sets realizes to a homeomorphism
  (`realIsoHomeo_apply`);
* `weq_real_of_isIso`: its realization is a cubical weak equivalence.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- An isomorphism of simplicial sets realizes to a homeomorphism. -/
def realIsoHomeo {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] : SSet.toTop.obj X ≃ₜ SSet.toTop.obj Y :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (asIso f))

theorem realIsoHomeo_apply {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] (z : SSet.toTop.obj X) :
    realIsoHomeo f z = SSet.toTop.map f z := rfl

theorem weq_real_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    IsCubicalWeakEquivalence (SSet.toTop.map f).hom :=
  isCubicalWeakEquivalence_homeomorph (realIsoHomeo f)

variable {n : ℕ} (I : Fin n → ℕ) {A A' : Finset (Fin n)} (h : A ⊆ A') (hz : ∀ t ∈ A' \ A, I t = 0)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
