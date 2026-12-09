module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryNormalized
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Completion of degreewise subsingleton simplicial sets (the zero grade)

For a nontrivial commutative ring `R` and the affine monad `A_R`:

* `A_R S` is nonempty only if `S` is (`A_nonempty`), and subsingleton when `S` is (`A_subsingleton`);
* hence `T^n X` (`pw`) and the totalization `Tot (resolution X)` are degreewise subsingleton when `X` is
  (`DSub`, `dsub_pw`, `dsub_tot`), and an `r`-simplex of `Tot (resolution X)` forces an `r`-simplex of `X`
  (`nonempty_of_tot`);
* a collapse along a true proposition is degreewise subsingleton (`dsub_collapse`).

These are the inputs of the zero-grade (collapsed) case of the literal-to-canonical bridge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

section Affine

variable {R : Type u} [CommRing R] [Nontrivial R]

theorem A_nonempty {S : Type u} (a : A R S) : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : a.1 = 0 := Subsingleton.elim _ _
  have := a.2
  rw [h0] at this
  simp [aug] at this

omit [Nontrivial R] in
theorem A_subsingleton {S : Type u} [Subsingleton S] : Subsingleton (A R S) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  by_cases hS : Nonempty S
  · obtain ⟨x⟩ := hS
    have ha : a.1 = Finsupp.single x (a.1 x) :=
      Finsupp.ext fun y => by rw [Subsingleton.elim y x, Finsupp.single_eq_same]
    have hb : b.1 = Finsupp.single x (b.1 x) :=
      Finsupp.ext fun y => by rw [Subsingleton.elim y x, Finsupp.single_eq_same]
    have ea : a.1 x = 1 := by have := a.2; rw [ha, aug_single] at this; exact this
    have eb : b.1 x = 1 := by have := b.2; rw [hb, aug_single] at this; exact this
    rw [ha, hb, ea, eb]
  · rw [not_nonempty_iff] at hS
    exact Subsingleton.elim _ _

end Affine

/-- **Degreewise subsingleton** simplicial sets. -/
def DSub (X : SSet.{u}) : Prop := ∀ k, Subsingleton (X.obj k)

theorem dsub_pw {R : Type u} [CommRing R] (n : ℕ) {X : SSet.{u}} (hX : DSub X) :
    DSub (pw (simplicialMonad R) n X) := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    intro k
    have := ih k
    exact (A_subsingleton (R := R) (S := (pw (simplicialMonad R) n X).obj k))

theorem nonempty_of_pw {R : Type u} [CommRing R] [Nontrivial R] (n : ℕ) {X : SSet.{u}} (k : SimplexCategoryᵒᵖ)
    (z : (pw (simplicialMonad R) n X).obj k) : Nonempty (X.obj k) := by
  induction n with
  | zero => exact ⟨z⟩
  | succ n ih =>
    obtain ⟨w⟩ := A_nonempty (R := R) (S := (pw (simplicialMonad R) n X).obj k) z
    exact ih w

theorem dsub_tot {R : Type u} [CommRing R] {X : SSet.{u}} (hX : DSub X) :
    DSub (Tot.obj (resolution (simplicialMonad R) X)) := fun k => by
  refine ⟨fun z z' => NatTrans.ext (funext fun n => NatTrans.ext (funext fun m =>
    ConcreteCategory.hom_ext _ _ fun s => ?_))⟩
  have := dsub_pw (R := R) (n.len + 1) hX m
  exact @Subsingleton.elim _ this _ _

theorem nonempty_of_tot {R : Type u} [CommRing R] [Nontrivial R] {X : SSet.{u}} (r : ℕ)
    (z : (Tot.obj (resolution (simplicialMonad R) X)).obj (op (SimplexCategory.mk r))) :
    Nonempty (X.obj (op (SimplexCategory.mk r))) := by
  let s : ((cyl.{u}.obj (SimplexCategory.mk r)).obj (SimplexCategory.mk 0)).obj (op (SimplexCategory.mk r)) :=
    (⟨𝟙 _⟩, ⟨SimplexCategory.const _ _ 0⟩)
  exact nonempty_of_pw (R := R) 1 _ (((z : cyl.obj _ ⟶ _).app (SimplexCategory.mk 0)).app _ s)

variable (p : ℕ) [Fact p.Prime]

instance : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 (Fact.out : p.Prime).one_lt.ne'

/-- A collapse along a true proposition is degreewise subsingleton. -/
theorem dsub_collapse {c : Prop} (hc : c) (X : SSet.{u}) : DSub (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapse c X) :=
  StableAdams.AlgebraicPermutativeCategories.FullDomain.collapse_subsingleton hc X

end StableAdams.ArithmeticFractureSquare.ModP.Et
