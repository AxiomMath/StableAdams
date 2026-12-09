module

public import StableAdams.AlgebraicTopology.Completion.Product.Binary
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unpointed inputs and the completion of the point

For a nontrivial commutative ring `R` and the fixed affine completion `F_R = Tot ∘ C_{A_R}`:

* `affineCompletion_isEmpty`: if `X` has no vertex, `F_R X` has no simplices (`0 ≠ 1` in `R`);
* `isWeakEquivalence_projComparison`: the binary projection comparison is a weak equivalence for
  **all** (unpointed) simplicial sets;
* `affineCompletionUnitIso`: `F_R` fixes the point (`F_R (𝟙_) ≅ 𝟙_`, inverse the unit).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.GammaSpaceHomotopyTheory

variable (R : Type u) [CommRing R]

/-! ### Empty inputs -/

/-- **Empty inputs**: if `X` has no vertex then `F_R X` has no simplices. -/
theorem affineCompletion_isEmpty [Nontrivial R] {X : SSet.{u}} (hX : IsEmpty (X _⦋0⦌))
    (r : SimplexCategoryᵒᵖ) : IsEmpty (((affineCompletion R).obj X).obj r) := by
  refine ⟨fun z => ?_⟩
  let v : (cyl.{u}.obj r.unop).obj ⦋0⦌ _⦋0⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ r.unop 0),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  let a : A R (X _⦋0⦌) :=
    ((z : cyl.obj r.unop ⟶ resolution (simplicialMonad R) X).app ⦋0⦌).app (op ⦋0⦌) v
  have h0 : a.1 = 0 := Subsingleton.elim _ _
  have h1 := a.2
  rw [h0] at h1
  simp [aug] at h1

/-- A map between simplicial sets without simplices is an isomorphism, hence weak. -/
lemma isWeakEquivalence_of_isEmpty {A B : SSet.{u}} (f : A ⟶ B)
    (hA : ∀ r, IsEmpty (A.obj r)) (hB : ∀ r, IsEmpty (B.obj r)) :
    SSetW.IsWeakEquivalence f := by
  have : ∀ r, IsIso (f.app r) := fun r =>
    (isIso_iff_bijective (f.app r)).2
      ⟨fun x => (hA r).elim x, fun y => (hB r).elim y⟩
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact SSetW.isWeakEquivalence_of_isIso f

/-- **The binary projection comparison is a weak equivalence for all simplicial sets.** -/
theorem isWeakEquivalence_projComparison [Nontrivial R] (X Y : SSet.{u}) :
    SSetW.IsWeakEquivalence (projComparison R X Y) := by
  by_cases hX : Nonempty (X _⦋0⦌)
  · by_cases hY : Nonempty (Y _⦋0⦌)
    · exact isWeakEquivalence_projComparison_of_vertices (R := R) hX.some hY.some
    · have hY' : IsEmpty (Y _⦋0⦌) := not_nonempty_iff.1 hY
      have hXY : IsEmpty ((X ⊗ Y : SSet.{u}) _⦋0⦌) := ⟨fun p => hY'.false p.2⟩
      exact isWeakEquivalence_of_isEmpty _ (affineCompletion_isEmpty R hXY)
        (fun r => ⟨fun p => (affineCompletion_isEmpty R hY' r).false p.2⟩)
  · have hX' : IsEmpty (X _⦋0⦌) := not_nonempty_iff.1 hX
    have hXY : IsEmpty ((X ⊗ Y : SSet.{u}) _⦋0⦌) := ⟨fun p => hX'.false p.1⟩
    exact isWeakEquivalence_of_isEmpty _ (affineCompletion_isEmpty R hXY)
      (fun r => ⟨fun p => (affineCompletion_isEmpty R hX' r).false p.1⟩)

/-! ### The point -/

lemma A_subsingleton {S : Type u} [Subsingleton S] : Subsingleton (A R S) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  rcases isEmpty_or_nonempty S with hS | hS
  · exact Subsingleton.elim _ _
  · obtain ⟨s⟩ := hS
    have : Unique S := uniqueOfSubsingleton s
    have ha := a.2
    have hb := b.2
    rw [Finsupp.unique_single a.1, aug_single] at ha
    rw [Finsupp.unique_single b.1, aug_single] at hb
    rw [Finsupp.unique_single a.1, Finsupp.unique_single b.1, ha, hb]

lemma pw_unit_subsingleton (n : ℕ) (p : SimplexCategoryᵒᵖ) :
    Subsingleton ((pw (simplicialMonad R) n (𝟙_ SSet.{u})).obj p) := by
  induction n with
  | zero => exact inferInstanceAs (Subsingleton PUnit)
  | succ n ih =>
    have := ih
    exact A_subsingleton R (S := (pw (simplicialMonad R) n (𝟙_ SSet.{u})).obj p)

lemma affineCompletion_unit_subsingleton (r : SimplexCategoryᵒᵖ) :
    Subsingleton (((affineCompletion R).obj (𝟙_ SSet.{u})).obj r) := by
  refine ⟨fun z z' => ?_⟩
  refine NatTrans.ext (funext fun i => ?_)
  ext p x
  exact (pw_unit_subsingleton R (i.len + 1) p).elim _ _

/-- **`F_R` fixes the point**: `F_R(*) ≅ *`, with inverse the unit. -/
def affineCompletionUnitIso : (affineCompletion R).obj (𝟙_ SSet.{u}) ≅ 𝟙_ SSet.{u} where
  hom := toUnit _
  inv := unitT (simplicialMonad R) (𝟙_ SSet.{u})
  hom_inv_id := by
    ext r z
    have := affineCompletion_unit_subsingleton R r
    exact Subsingleton.elim _ _
  inv_hom_id := toUnit_unique _ _

/-- `F_R(*)` is terminal. -/
def isTerminalAffineCompletionUnit : IsTerminal ((affineCompletion R).obj (𝟙_ SSet.{u})) :=
  isTerminalTensorUnit.ofIso (affineCompletionUnitIso R).symm

variable {r : ℕ}

end StableAdams.ArithmeticFractureSquare.AffineProducts
