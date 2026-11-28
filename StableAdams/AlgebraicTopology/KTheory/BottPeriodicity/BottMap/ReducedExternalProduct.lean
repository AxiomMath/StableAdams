module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
public import StableAdams.GroupTheory.MonoidLocalization.GrothendieckRing
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullback of geometric `K⁰` classes is compatible with composition

`kpullS_comp`: for continuous maps `ψ : Z → Y` and `φ : Y → X` of compact spaces,
`kpullS (φ.comp ψ) x = kpullS ψ (kpullS φ x)` for every `x : KZeroS X`.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-! ### Pullbacks -/

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [TopologicalSpace Z] [CompactSpace Z]

theorem kpullS_comp (φ : C(Y, X)) (ψ : C(Z, Y)) (x : KZeroS X) :
    kpullS (φ.comp ψ) x = kpullS ψ (kpullS φ x) := by
  obtain ⟨a, b, rfl⟩ := KRing.exists_sub x
  rw [map_sub, map_sub, map_sub, kpullS_of, kpullS_of, kpullS_of, kpullS_of, kpullS_of, kpullS_of,
    vpull_comp, vpull_comp]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
