module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Algebra.Homology.QuasiIso
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cohomology with field coefficients and degreewise bijections

`Hmap_bijective_of_bijective_app`: for a field `k` and a degree `n`, a map of simplicial sets that
is bijective on `i`-simplices for every `i ≤ n + 1` induces an isomorphism on `Hⁿ(-; k)`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

variable (k : Type u) [Field k]

/-- **Degreewise bijections up to `n + 1` induce isomorphisms on `Hⁿ(-; k)`.** -/
theorem Hmap_bijective_of_bijective_app {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (h : ∀ i ≤ n + 1, Function.Bijective (f.app (op ⦋i⦌))) : Function.Bijective (Hmap k f n) := by
  rw [Hmap_bijective_iff_isIso_homologyMap]
  have hf : ∀ i ≤ n + 1, IsIso ((SSet.chainComplexMap f (ModuleCat.of k k)).f i) := fun i hi => by
    have : IsIso (f.app (op ⦋i⦌)) := (isIso_iff_bijective _).2 (h i hi)
    exact (inferInstance : IsIso ((Limits.sigmaConst.obj (ModuleCat.of k k)).map (f.app (op ⦋i⦌))))
  rw [← quasiIsoAt_iff_isIso_homologyMap,
    quasiIsoAt_iff' _ (n + 1) n (n - 1) (by simp)
      (StableAdams.ArithmeticFractureSquare.BKModP.down_next n)]
  let φ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} k) (ComplexShape.down ℕ)
      (n + 1) n (n - 1)).map (SSet.chainComplexMap f (ModuleCat.of k k))
  have h₁ : IsIso φ.τ₁ := hf (n + 1) le_rfl
  have h₂ : IsIso φ.τ₂ := hf n (by omega)
  have h₃ : IsIso φ.τ₃ := hf (n - 1) (by omega)
  have : IsIso φ := ShortComplex.isIso_of_isIso _
  infer_instance

end ConstCoh

end StableAdams.EtaleHomotopyType
