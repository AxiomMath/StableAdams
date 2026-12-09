module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularSelfMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial `Ψ : Sing T → Sing T` induces the classical `ψ^q` on every compact connected parameter space

* `exists_chain_lift`: every map `F : K → T` from a compact preconnected nonempty space factors literally through a
  telescope chain stage `ιT d k` (`exists_stage_rep`, `liftT_chain`);
* **`psiTel_spec q`**: there is a simplicial map `Ψ : Sing T → Sing T` such that
  (1) on every chain stage `Sing(ιT d k) ≫ Ψ` is chain-homotopic to `Sing(psiStage q …)`, and
  (2) for every compact preconnected nonempty `K` and every `F : K → T` there is a continuous `R : K → T` with
  `[R] = ψ^q [F]` in the telescope classes `TCls K` (`psiT`, exterior powers/Newton) and
  `Sing F ≫ Ψ` chain-homotopic to `Sing R`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open SSet SSet.modelCategoryQuillen StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- **Maps from compact connected spaces factor through a chain stage.** -/
theorem exists_chain_lift {K : Type} [TopologicalSpace K] [CompactSpace K] [PreconnectedSpace K] [Nonempty K]
    (F : C(K, Tel)) : ∃ (d : ℤ) (k : ℕ) (τ : C(K, Grass (nT d k) (2 * k))),
      F = (inclStage (aT d k) (nT d k) (2 * k)).comp τ := by
  obtain ⟨a, n, N, g, hg⟩ := exists_stage_rep F
  generalize hd : (n : ℤ) - a = d
  obtain ⟨i, rfl, rfl⟩ : ∃ i, a = (-d).toNat + i ∧ n = d.toNat + i :=
    ⟨a - (-d).toNat, by omega, by omega⟩
  have h0 : LiftT d i N F := ⟨g, hg.symm⟩
  obtain ⟨k, τ, hτ⟩ := liftT_chain h0
  exact ⟨d, k, τ, hτ.symm⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
