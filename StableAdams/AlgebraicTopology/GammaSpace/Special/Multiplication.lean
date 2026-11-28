module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The multiplication associated to a special Γ-space

For a Γ-space `B`, the zeroth level `∇(B)₀` of Segal's spectrum is `B(𝟏)` (since `S⁰ = 𝟏` is
constant), and there is a zigzag
`B(𝟏) × B(𝟏) ← B(𝟐) → B(𝟏)`
whose left leg is the Segal map `(π₁, π₂)` and whose right leg `μ` is induced by the fold map.
When `B` is special the left leg is a weak equivalence. The multiplication is strictly
commutative at the level of `B(𝟐)`: `μ` is invariant under the twist of `𝟐`, and the twist
exchanges the two Segal projections.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace GammaSpace

variable (B : GammaSpace.{u})

/-- `∇(B)₀ ≅ B(𝟏)`. -/
def nablaZeroIso : B.nablaLevel 0 ≅ B.obj.obj (FinPt.of 1) :=
  NatIso.ofComponents (fun K => Iso.refl _) fun {K L} θ => by
    change ((B.obj.map (𝟙 (FinPt.of 1))).app K ≫ (B.obj.obj (FinPt.of 1)).map θ) ≫ 𝟙 _ =
      𝟙 _ ≫ (B.obj.obj (FinPt.of 1)).map θ
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- The multiplication leg `μ = B(fold) : B(𝟐) → B(𝟏)`. -/
def mul : B.obj.obj (FinPt.of 2) ⟶ B.obj.obj (FinPt.of 1) := B.obj.map (FinPt.fold 2)

/-- The left leg of the zigzag, `(π₁, π₂) : B(𝟐) → B(𝟏) × B(𝟏)`, is the Segal map. -/
abbrev mulZigzagLeft := B.segalMap 2

/-- The twist of `𝟐`. -/
def twist : FinPt.of 2 ⟶ FinPt.of 2 :=
  ⟨fun j => if j = 0 then 0 else if j = 1 then 2 else 1, by simp⟩

lemma twist_fold : twist ≫ FinPt.fold 2 = FinPt.fold 2 := by
  refine FinPt.hom_ext fun j => ?_
  fin_cases j <;> rfl

lemma twist_proj (i : Fin 2) : twist ≫ FinPt.proj 2 i = FinPt.proj 2 (Fin.rev i) := by
  refine FinPt.hom_ext fun j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The twist exchanges the Segal projections: `π ∘ B(τ) = swap ∘ π`. -/
theorem segalMap_twist (K : SimplexCategoryᵒᵖ) (x : (B.obj.obj (FinPt.of 2)).obj K)
    (i : Fin 2) :
    (B.segalMap 2).app K (B.act twist K x) i = (B.segalMap 2).app K x (Fin.rev i) := by
  change B.act (FinPt.proj 2 i) K (B.act twist K x) = B.act (FinPt.proj 2 (Fin.rev i)) K x
  rw [← act_comp, twist_proj]

end GammaSpace

end StableAdams.GammaSpaceHomotopyTheory
