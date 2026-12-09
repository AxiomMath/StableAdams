module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.HigherStageInjective
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of fibre contractibility along edges, and trivial fibrations

For a Kan fibration `p : E ⟶ B`:

* `FibFill p y`: every boundary sphere in the fibre over `y` fills in that fibre;
* **`fibFill_of_edge`**: `FibFill` transports along an edge `y₀ ⟶ y₁` of `B` (lift backwards,
  fill over `y₀`, extend forwards: homotopy extension at times `1` and `0`);
* `fibFill_of_connected`: hence over a Kan complex with one component it holds over every vertex
  once it holds over one;
* **`rlp_I_of_fibFill`**: then `p` is a trivial fibration.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Boundary spheres in the fibre over `y` fill in that fibre. -/
def FibFill (y : B _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ E), t ≫ p = SSet.const y →
    ∃ l : Δ[n] ⟶ E, (∂Δ[n]).ι ≫ l = t ∧ l ≫ p = SSet.const y

variable {p}

/-- **Fibre filling transports along an edge.** -/
theorem fibFill_of_edge [Fibration p] (σ : (Δ[1] : SSet.{u}) ⟶ B) {y₀ y₁ : B _⦋0⦌}
    (h₀ : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = y₀)
    (h₁ : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = y₁) (h : FibFill p y₀) : FibFill p y₁ := by
  intro n t ht
  let G : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ σ
  have hG₀ : ∀ {L : SSet.{u}}, (ι₀ : L ⟶ L ⊗ Δ[1]) ≫ snd _ _ ≫ σ = SSet.const y₀ := fun {L} => by
    rw [← Category.assoc, ι₀_snd, const_comp, h₀]
  have hG₁ : ∀ {L : SSet.{u}}, (ι₁ : L ⟶ L ⊗ Δ[1]) ≫ snd _ _ ≫ σ = SSet.const y₁ := fun {L} => by
    rw [← Category.assoc, ι₁_snd, const_comp, h₁]
  -- lift the boundary sphere backwards along the edge
  obtain ⟨T, hT₁, -, hTp⟩ := homotopy_extension₁ (A := (⊥ : (∂Δ[n] : SSet.{u}).Subcomplex)) p
    (CartesianMonoidalCategory.fst _ _ ≫ Subcomplex.isInitialBot.to E) t
    (Subcomplex.isInitialBot.hom_ext _ _) (snd _ _ ≫ σ) (by rw [hG₁, ht]) (by
      ext _ ⟨a, _⟩
      exact a.2.elim)
  -- fill over `y₀`
  obtain ⟨l₀, hl₀, hl₀p⟩ := h n (ι₀ ≫ T) (by rw [Category.assoc, hTp, hG₀])
  -- extend forwards
  obtain ⟨ψ, hψ₀, hψ, hψp⟩ := homotopy_extension₀ (A := ∂Δ[n]) p T l₀ hl₀ G
    (by rw [hG₀, hl₀p]) (by
      change (∂Δ[n]).ι ▷ Δ[1] ≫ snd _ _ ≫ σ = T ≫ p
      rw [hTp, ← Category.assoc, whiskerRight_snd])
  refine ⟨ι₁ ≫ ψ, ?_, ?_⟩
  · rw [← Category.assoc, ← ι₁_comp, Category.assoc, hψ, hT₁]
  · rw [Category.assoc, hψp, hG₁]

/-- In a Kan complex with one component, every vertex is joined to a given one by an edge. -/
lemma exists_edge_of_π₀ [KanComplex B] (h0 : Subsingleton B.π₀) (y₀ y₁ : B _⦋0⦌) :
    ∃ σ : (Δ[1] : SSet.{u}) ⟶ B, σ.app _ (stdSimplex.obj₀Equiv.symm 0) = y₀ ∧
      σ.app _ (stdSimplex.obj₀Equiv.symm 1) = y₁ := by
  obtain ⟨e, he0, he1⟩ := StageTwo.exists_edge_of_subsingleton_π₀ h0 y₀ y₁
  refine ⟨yonedaEquiv.symm e, ?_, ?_⟩
  · rw [SSet.yonedaEquiv_symm_app]
    convert he0 using 2
    change _ = B.map (SimplexCategory.δ (1 : Fin 2)).op
    congr 2
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    rfl
  · rw [SSet.yonedaEquiv_symm_app]
    convert he1 using 2
    change _ = B.map (SimplexCategory.δ (0 : Fin 2)).op
    congr 2
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    rfl

/-- **Over a connected Kan base, fibre filling at one vertex gives it at every vertex.** -/
theorem fibFill_of_connected [Fibration p] [KanComplex B] (h0 : Subsingleton B.π₀)
    {y₀ : B _⦋0⦌} (h : FibFill p y₀) (y : B _⦋0⦌) : FibFill p y := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_edge_of_π₀ h0 y₀ y
  exact fibFill_of_edge σ hσ0 hσ1 h

/-- **A Kan fibration over a connected Kan base whose fibre over one vertex fills is a trivial
fibration.** -/
theorem rlp_I_of_fibFill [Fibration p] [KanComplex B] (h0 : Subsingleton B.π₀) {y₀ : B _⦋0⦌}
    (h : FibFill p y₀) : I.rlp p :=
  rlp_I_of_fibres p fun n t y ht => fibFill_of_connected h0 h y n t ht

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
