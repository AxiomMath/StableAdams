module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of the point

`hom_ext_pt`: two maps of simplicial sets `Δ[0] ⟶ X` are equal if they agree on the vertex
`Untwist.v0`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) {A A' : Finset (Fin n)} (h : A ⊆ A')

theorem hom_ext_pt {X : SSet.{0}} {f g : (Δ[0] : SSet.{0}) ⟶ X} (hfg : f.app _ Untwist.v0 = g.app _ Untwist.v0) :
    f = g :=
  SSet.yonedaEquiv.injective hfg

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
