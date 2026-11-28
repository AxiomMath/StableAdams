module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contractible normalization for the actual unpointed `𝒫_p`

For an arbitrary simplicial set `K` (no Kan condition) whose map to `Δ[0]` is a weak equivalence:

* `weq_PUMap_toPt`: `𝒫_p K → 𝒫_p Δ[0]` is a weak equivalence.
-/

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [_root_.Fact p.Prime]

/-- The map to the point. -/
abbrev toPt (K : SSet.{u}) : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K

/-- **`𝒫_p` of a weakly contractible simplicial set maps to `𝒫_p Δ[0]` by a weak equivalence.** -/
theorem weq_PUMap_toPt (K : SSet.{u}) (x : K _⦋0⦌) (hK : SSetW.IsWeakEquivalence (toPt K)) :
    IsCubicalWeakEquivalence (PUMap p (toPt K)).hom := by
  have hpt : ∀ (n : ℕ) (w : (Δ[0] : SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (Δ[0] : SSet.{u}) n w) :=
    fun n w => subsingleton_π_stdSimplex_zero n w
  have h0 : Subsingleton (Δ[0] : SSet.{u}).π₀ := by
    have := hpt 0 ((toPt K).app _ x)
    exact (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.π0Equiv ((toPt K).app _ x)).symm.injective.subsingleton
  exact weq_PUMap (p := p) (K' := (Δ[0] : SSet.{u})) (h0 := h0) (h1 := fun y => hpt 1 y)
    (f := toPt K) (hf := hK) (x := x)
    (hfg := fun i => FGπ.of_subsingleton _ i (hpt _ _))

end StableAdams.ArithmeticFractureSquare.ModP
