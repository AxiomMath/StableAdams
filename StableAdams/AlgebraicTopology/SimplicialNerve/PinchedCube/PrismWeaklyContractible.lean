module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.PrismPieces
public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prism resolution is weakly contractible

Each piece `P_{a,b} ≅ S^a_+ × S^{n-b}_-` of `Wⁿ` is simplicially contractible (both contraction
parameters at once), the pieces `P_k` cover `Wⁿ` and their intersections are pieces, so `Wⁿ` is weakly
contractible by the finite contractible-union theorem. With `Sⁿ₊` and `Δ[n]` contractible, the maps
`ρ_n : Wⁿ → Sⁿ₊` and `ψ_n : Sⁿ₊ → Δ[n]` are weak equivalences by two-out-of-three.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

namespace PrismWeak

open SSet StableAdams.GammaSpaceHomotopyTheory Pinched

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Prod

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}
  (H₁ : SSet.Homotopy (𝟙 X) (SSet.const x)) (H₂ : SSet.Homotopy (𝟙 Y) (SSet.const y))

/-- The product homotopy. -/
noncomputable def prodH : (X ⊗ Y) ⊗ Δ[1] ⟶ X ⊗ Y :=
  lift ((fst X Y ▷ Δ[1]) ≫ H₁.h) ((snd X Y ▷ Δ[1]) ≫ H₂.h)

lemma ι₀_whisker {A B : SSet.{0}} (f : A ⟶ B) : ι₀ ≫ (f ▷ Δ[1]) = f ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]

lemma ι₁_whisker {A B : SSet.{0}} (f : A ⟶ B) : ι₁ ≫ (f ▷ Δ[1]) = f ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]

lemma prodH_zero : ι₀ ≫ prodH H₁ H₂ = 𝟙 (X ⊗ Y) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [prodH, Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, ι₀_whisker, Category.assoc,
      H₁.h₀, Category.comp_id]
  · rw [prodH, Category.assoc, lift_snd, Category.id_comp, ← Category.assoc, ι₀_whisker, Category.assoc,
      H₂.h₀, Category.comp_id]

lemma prodH_one : ι₁ ≫ prodH H₁ H₂ = SSet.const ((x, y) : (X ⊗ Y) _⦋0⦌) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [prodH, Category.assoc, lift_fst, ← Category.assoc, ι₁_whisker, Category.assoc, H₁.h₁, SSet.comp_const]
    rfl
  · rw [prodH, Category.assoc, lift_snd, ← Category.assoc, ι₁_whisker, Category.assoc, H₂.h₁, SSet.comp_const]
    rfl

/-- **Products of contractions.** -/
noncomputable def prodHomotopy : SSet.Homotopy (𝟙 (X ⊗ Y)) (SSet.const ((x, y) : (X ⊗ Y) _⦋0⦌)) where
  h := prodH H₁ H₂
  h₀ := prodH_zero H₁ H₂
  h₁ := prodH_one H₁ H₂
  rel := bot_tensor_ext _ _

end Prod

/-! ### The standard simplex contracts to its last vertex -/

/-! ### The prism resolution -/

section Prism

variable {n : ℕ}

lemma mem_finset_inf {X : SSet.{0}} {ι : Type*} (t : Finset ι) (A : ι → X.Subcomplex) {U : SimplexCategoryᵒᵖ}
    (x : X.obj U) : x ∈ (t.inf A).obj U ↔ ∀ i ∈ t, x ∈ (A i).obj U := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.inf_insert, Subfunctor.min_obj, Set.mem_inter_iff, ih, Finset.forall_mem_insert]

lemma inf_pieces (t : Finset (Fin (n + 1))) (ht : t.Nonempty) :
    t.inf (fun k => piece (n := n) k.val k.val) = piece (t.min' ht).val (t.max' ht).val := by
  ext U w
  rw [mem_finset_inf]
  exact mem_iInf_piece t ht w

end Prism

end PrismWeak

end StableAdams.SectionedFibrationClassification
