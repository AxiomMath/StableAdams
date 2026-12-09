module

public import TauCeti.AlgebraicTopology.Singular.Reduced
import all TauCeti.AlgebraicTopology.Singular.Reduced
import all Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Reduced acyclicity of a nonempty space

Reduced acyclicity is the vanishing of Tau Ceti's reduced singular homology
`TauCeti.reducedSingularHomologyFunctor` in every degree; for a nonempty space it is equivalent to
the augmentation `H₀(X;R) → R` being an isomorphism together with `Hₙ₊₁(X;R) = 0`
(`reducedAcyclic_iff`).
-/

open CategoryTheory Limits AlgebraicTopology

universe u

namespace StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.AcyclicConnected

variable {R : Type u} [CommRing R] (X : TopCat.{u})

/-- For a nonempty space, vanishing of reduced singular homology over `R` in every degree is
equivalent to the augmentation `H₀(X;R) → R` being an isomorphism together with
`Hₙ₊₁(X;R) = 0` for all `n`. -/
theorem reducedAcyclic_iff [Nonempty X] :
    (∀ n, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj X)) ↔
      IsIso (TopCat.singularHomology₀ε X (ModuleCat.of R R)) ∧
        ∀ n, IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
          (ModuleCat.of R R)).obj X) := by
  constructor
  · intro h
    refine ⟨?_, fun n => h (n + 1)⟩
    have hm : Mono (TopCat.singularHomology₀ε X (ModuleCat.of R R)) :=
      Preadditive.mono_of_isZero_kernel _ (h 0)
    obtain ⟨x⟩ := ‹Nonempty X›
    have : IsSplitEpi (TopCat.singularHomology₀ε X (ModuleCat.of R R)) :=
      ⟨⟨⟨TauCeti.singularHomology₀Section (ModuleCat.of R R) x,
        TauCeti.singularHomology₀Section_singularHomology₀ε _ x⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  · rintro ⟨h0, hs⟩ n
    cases n with
    | zero => exact isZero_kernel_of_mono (TopCat.singularHomology₀ε X (ModuleCat.of R R))
    | succ n => exact hs n

end StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.AcyclicConnected
