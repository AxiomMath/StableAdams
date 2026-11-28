module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Unibranch.RamifiedLocal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Idempotent integrality under flat, squarefree-preserving base change

**`exists_smul_eq_of_flat_squarefree`**. Hypotheses:
* `A` is a Noetherian UFD over `ℂ`;
* `B` is an integrally closed domain, finite and torsion-free over `A`;
* `O` is a UFD that is a flat `A`-algebra, with `A → O` injective and primes of `A` staying
  squarefree in `O`.

Then every `s ∈ O ⊗_A B` with `s² = ρ s` (`ρ ∈ O∖0`) is divisible by `ρ`. This combines
`exists_smul_eq_of_ramifiedLocal` with `ramifiedLocal_of_squarefree`.
-/

noncomputable section

open TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [UniqueFactorizationMonoid A] [IsNoetherianRing A]
  [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Module.Finite A B] [FaithfulSMul A B] [IsIntegrallyClosed B]
  {O : Type} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] [Algebra A O]
  [Module.Flat A O]

/-- **Idempotent integrality under flat, squarefree-preserving base change.** -/
theorem exists_smul_eq_of_flat_squarefree (hinjO : Function.Injective (algebraMap A O))
    (hsq : ∀ f : A, Prime f → Squarefree (algebraMap A O f)) {ρ : O} (hρ : ρ ≠ 0)
    {s : O ⊗[A] B} (hs : s * s = ρ • s) : ∃ e : O ⊗[A] B, ρ • e = s := by
  letI : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra
  haveI : IsNoetherianRing B := isNoetherian_of_tower A inferInstance
  haveI : Algebra.FiniteType A B := inferInstance
  have hinjB : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  exact exists_smul_eq_of_ramifiedLocal hinjO (ramifiedLocal_of_squarefree hinjB hsq) hρ hs

end AnalyticNormal

end StableAdams.EtaleHomotopyType
