module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.TerminalVertex
public import StableAdams.AlgebraicTopology.SimplicialSet.FullSubcomplex
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.ProductCone
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The full family of terminal cones and its restriction map

For a quasicategory `X`, a finite face complex `K ⊆ Δ[m]` and `L = Δ[0] ⋆ K`, the full simplicial
subset `𝒫 ⊆ X^L` on the cone vertices which are terminal (`JEqv.TermExt`) in the actual suffix slice
`X_{/d}` at their restriction `d` (`Pfam`), and its restriction map `𝒫 → X^K` (`pP`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace TermFam

universe u

open SSet OrdJoin FunComplex ProductCone

variable {X : SSet.{u}} {m : ℕ} (K : (Δ[m] : SSet.{u}).Subcomplex)

/-- **Terminality at the restriction**, stated without dependent rewriting: every suffix-slice vertex
with underlying map `f ∘ (1, !)` is terminal. -/
def IsTermCone (f : (mapObj (L K) X) _⦋0⦌) : Prop :=
  ∀ (d : (K : SSet.{u}) ⟶ X) (g : (slice K d) _⦋0⦌),
    g.1 = lift (𝟙 _) (toPt _) ≫ (f : L K ⊗ Δ[0] ⟶ X) → JEqv.TermExt g

variable (X) in
/-- **The full simplicial subset `𝒫 ⊆ X^L`** on the cones terminal in the actual suffix slice at
their restriction: a simplex lies in `𝒫` iff all its vertices do. -/
def Pfam : (mapObj (L K) X).Subcomplex := full (IsTermCone (X := X) K)

variable (X) in
/-- The restriction `p : 𝒫 → X^K`. -/
noncomputable abbrev pP : (Pfam X K : SSet.{u}) ⟶ mapObj (K : SSet.{u}) X := (Pfam X K).ι ≫ restr (incK K)

end TermFam

end StableAdams.SectionedFibrationClassification
