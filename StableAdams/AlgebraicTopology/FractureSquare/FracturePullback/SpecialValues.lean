module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The value of the unpointed `𝒫_p` at the point

* **`pU_point`**: on the point `Δ[0]` (the singleton value of a rigid-section diagram before
  normalization), `𝒫_p Δ[0]` is simply connected with vanishing higher homotopy groups at the unit
  point: the unit calculation gives `π_{k+2} = 0 ⊗ ℤ_(p) = 0`.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [hp : _root_.Fact p.Prime]

/-- **The value of `𝒫_p` at the point**: simply connected, with trivial higher homotopy groups at
the unit point. -/
theorem pU_point (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    SimplyConnectedSpace (PUp p (Δ[0] : SSet.{u})) ∧
      ∀ k : ℕ, Subsingleton (π_ (k + 2) (PUp p (Δ[0] : SSet.{u}))
        ((thetaPU p (Δ[0] : SSet.{u})).hom (realPt (Δ[0] : SSet.{u}) v))) := by
  have hpt : ∀ (n : ℕ) (w : (Δ[0] : SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (Δ[0] : SSet.{u}) n w) :=
    fun n w => subsingleton_π_stdSimplex_zero n w
  have h0 : Subsingleton (Δ[0] : SSet.{u}).π₀ := by
    have := hpt 0 v
    exact (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.π0Equiv v).symm.injective.subsingleton
  have hfg : ∀ i, FGπ (Δ[0] : SSet.{u}) v i := fun i => FGπ.of_subsingleton v i (hpt _ v)
  refine ⟨simplyConnected_PU p _ v h0 (fun y => hpt 1 y) hfg, fun k => ?_⟩
  obtain ⟨ψ, -⟩ := pU_pi p _ v h0 (fun y => hpt 1 y) hfg k
  have : Subsingleton (π_ (k + 2) (SSet.toTop.obj (Δ[0] : SSet.{u})) (realPt (Δ[0] : SSet.{u}) v)) :=
    (realPiMulEquiv (Δ[0] : SSet.{u}) v (k + 1)).symm.injective.subsingleton
  have : Subsingleton (Additive (π_ (k + 2) (SSet.toTop.obj (Δ[0] : SSet.{u}))
      (realPt (Δ[0] : SSet.{u}) v)) ⊗[ℤ] PLocal.R p) := inferInstance
  have : Subsingleton (Additive (π_ (k + 2) (PUp p (Δ[0] : SSet.{u}))
      ((thetaPU p (Δ[0] : SSet.{u})).hom (realPt (Δ[0] : SSet.{u}) v)))) :=
    ψ.symm.injective.subsingleton
  exact this

end StableAdams.ArithmeticFractureSquare.ModP
