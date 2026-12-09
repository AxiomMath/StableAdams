module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpanRightLeg
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coCartesian mapping-space spans, assembled

For `p : E → S`, an edge `e : x → y` and a vertex `z` over `p y`, `H(e, z)` maps by deleting vertex `1`
to the strict fiber over `pe` of `M^L_E(x, z) → M^L_S(px, pz)` and by deleting vertex `0` to the left
mapping object `M^L_{E_{py}}(y, z)` of the strict fiber. The left map lifts every monomorphism when `e`
is `p`-coCartesian, and the right map when `p` is inner. For an inner fibration between
quasicategories the strict fibers are quasicategories, so the right target is Kan and so is `H(e, z)`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace Span

universe u

open SSet SSet.modelCategoryQuillen PrefixSlice

variable {E S : SSet.{u}} (p : E ⟶ S)

/-- **Strict fibers of an inner fibration are quasicategories.** -/
theorem fib_quasicategory [InnerFibration p] (c : S _⦋0⦌) :
    Quasicategory (ContrFiber.fib p c : SSet.{u}) := by
  constructor
  intro n i σ₀ h0 hn
  have hab : (σ₀ ≫ (ContrFiber.fib p c).ι) ≫ p = (horn (n + 2) i).ι ≫ SSet.const c := by
    rw [Category.assoc, ContrFiber.fib_ι_q, SSet.comp_const, SSet.comp_const]
  obtain ⟨l, hl₁, hl₂⟩ := innerLift p (N := n) i h0 hn _ _ hab
  refine ⟨ContrFiber.fibLift p c l hl₂, ?_⟩
  rw [← cancel_mono (ContrFiber.fib p c).ι, Category.assoc, ContrFiber.fibLift_ι, hl₁]

end Span

universe u

end StableAdams.SectionedFibrationClassification
