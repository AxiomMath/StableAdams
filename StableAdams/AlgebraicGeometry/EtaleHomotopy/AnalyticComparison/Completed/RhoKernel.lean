module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The kernel half of `ρ` from the field-coefficient comparison and one finiteness statement

`ρ : S_h ⟶ π₀ diag` comes with the augmentation `τ : S_h ⟶ const (singX ptFunctor X)`, objectwise
a weak equivalence (`analyticDescentWE`). Hence every `H_n(S_h(V); k)` is isomorphic to
`H_n(diag Sing X^{an}; k)`, and finite-dimensionality of that single space suffices for the
kernel half of the uniform pro-homology isomorphism, from the classwise surjectivity half of
`ArtinComparisonHyp` (`hProKerZero_of_constTarget`).
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel

section generic

variable {k : Type u} [Field k] {J : Type u₁} [Category.{v₁} J]

lemma HHmap_bijective_of_weq {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) (n : ℕ) :
    Function.Bijective (HHmap k f n) :=
  (StableAdams.ArithmeticFractureSquare.BKModP.isIso_homologyMap_iff_bijective_Hmap _ n).1
    ((quasiIsoAt_iff_isIso_homologyMap _ n).1
      ((quasiIso_chainComplexMap_of_weakEquivalence f hf k).quasiIsoAt n))

variable [Quiver.IsThin J] [IsCofiltered J]

/-- **The kernel half from classwise cohomological surjectivity and finiteness of a constant
target.** -/
theorem hProKerZero_of_constTarget {F G : J ⥤ SSet.{u}} {T : SSet.{u}}
    (τ : F ⟶ (Functor.const J).obj T) (hτ : ∀ j, SSetW.IsWeakEquivalence (τ.app j)) (ρ : F ⟶ G)
    (n : ℕ) (hT : FiniteDimensional k (HH k T n)) (h : ConstCoh.ProCohSurj k ρ n) :
    HProKerZero (k := k) ρ n :=
  hProKerZero_of_proCohSurj ρ n (fun j =>
    have : FiniteDimensional k (HH k (((Functor.const J).obj T).obj j) n) := hT
    LinearEquiv.finiteDimensional
      (LinearEquiv.ofBijective _ (HHmap_bijective_of_weq (k := k) (τ.app j) (hτ j) n)).symm) h

end generic

end HolimTot

end StableAdams.EtaleHomotopyType
