module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularSelfMap
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classes of composites and the product chain stages of `ℂP¹ × T`

* `instTopCPTel`: the product topology on `ℂP¹ × T`;
* `kzero_symm_comp`: classes of composites are pullbacks, `[F ∘ φ] = φ^* [F]` under
  `kzeroTelEquivS` (`telCmpKS_natural`);
* `Yb d k = ℂP¹ × G(d⁺ + k, 2k)`: the product chain stages.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open SSet SSet.modelCategoryQuillen StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- The product topology on `ℂP¹ × T`. -/
instance instTopCPTel : TopologicalSpace (Grass 1 2 × Tel) :=
  @instTopologicalSpaceProd (Grass 1 2) Tel inferInstance inferInstance

/-- **Classes of composites are pullbacks.** -/
theorem kzero_symm_comp {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (F : C(X, Tel)) (φ : C(Y, X)) :
    kzeroTelEquivS.symm (⟦F.comp φ⟧ : TCls Y) = kpullS φ (kzeroTelEquivS.symm (⟦F⟧ : TCls X)) := by
  apply kzeroTelEquivS.injective
  rw [Equiv.apply_symm_apply, kzeroTelEquivS_apply, telCmpKS_natural, ← kzeroTelEquivS_apply,
    Equiv.apply_symm_apply]
  rfl

/-! ### Product chains `ℂP¹ × stage` -/

/-- The chain stage `ℂP¹ × G(d⁺ + k, 2k)`. -/
abbrev Yb (d : ℤ) (k : ℕ) : TopCat.{0} := TopCat.of (Grass 1 2 × Grass (nT d k) (2 * k))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
