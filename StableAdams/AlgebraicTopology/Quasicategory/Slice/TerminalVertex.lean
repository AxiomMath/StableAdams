module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Terminal-cone boundary extension and its transport along `J`-inverse maps

A vertex `v` of a simplicial set has **terminal-cone boundary extension** (`TermExt v`) if every
entire boundary `∂Δ[n+1] → X` whose final vertex is `v` extends to an actual simplex `Δ[n+1] → X`
with exactly that boundary (dimension zero is the given vertex `v` itself).

* By the suffix adjunction, `TermExt v` makes the actual endpoint slice projection `X_{/v} → X` lift
  every boundary; its strict fibers `Map^R_X(z, v)` are then weakly contractible, and by the right
  pinch so are the full mapping spaces `Map_X(z, v)`.
* Conversely, if every `Map^R_X(w, v)` is weakly contractible, the contractible-fiber theorem for the
  right fibration `X_{/v} → X` and the suffix adjunction give `TermExt v`.
* For a `J`-inverse map `f`, `Map_W(f g w, f v)` is weakly contractible by the weak mapping comparison,
  and the edge `f g w → w` given by the `J`-homotopy transports this to `Map_W(w, f v)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace JEqv

universe u

open SSet OrdJoin

/-- **Terminal-cone boundary extension at `v`**: every boundary `b : ∂Δ[n+1] → X` (`n ≥ 0`) whose
final vertex `n+1` is sent to `v` extends to `Δ[n+1] → X` restricting exactly to `b`. -/
def TermExt {X : SSet.{u}} (v : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (b : ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X),
    b.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), last_mem_boundary (k := n)⟩ = v →
      ∃ σ : (Δ[n + 1] : SSet.{u}) ⟶ X, (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ σ = b

variable {Z : SSet.{u}}

end JEqv

end StableAdams.SectionedFibrationClassification
