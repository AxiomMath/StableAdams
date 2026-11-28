module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.BoundaryExtension
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against split linear surjections

Let `f : A ⟶ B` be a map of simplicial modules with a linear section `σ` (`σ ≫ f = 𝟙`), and let
`μ : Y ⟶ W` be a map of simplicial sets isomorphic to `U f` (`eY.hom ≫ μ = U f ≫ eW.hom`). Then
`μ` has the right lifting property against any `j : P ⟶ Q` against which `U (ker f) ⟶ *` has it
(`hasLiftingProperty_of_split`): lift through the section and correct by an extension in the
kernel.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

variable {R : Type u} [Ring R] {A B : SimplicialObject (ModuleCat.{u} R)} (f : A ⟶ B)

/-- A map into `U A` whose composite with `U f` vanishes factors through `U (ker f)`. -/
def toKerU {P : SSet.{u}} (g : P ⟶ U A) (hg : g ≫ Umap f = SSet.const (zeroV B)) :
    P ⟶ U (kerObj f) where
  app n := TypeCat.ofHom fun x => ⟨(g.app n x : A.obj n), by
    rw [LinearMap.mem_ker]
    have := congrArg (fun φ : P ⟶ U B => (φ.app n x : B.obj n)) hg
    simp only at this
    rw [const_zeroV_app] at this
    exact this⟩
  naturality n n' θ := by
    ext x
    apply Subtype.ext
    exact congrArg (fun φ => φ x) (g.naturality θ)

lemma toKerU_comp {P : SSet.{u}} (g : P ⟶ U A) (hg : g ≫ Umap f = SSet.const (zeroV B)) :
    toKerU f g hg ≫ Umap (kerι f) = g := rfl

lemma kerU_comp_zero {Q : SSet.{u}} (e : Q ⟶ U (kerObj f)) :
    (e ≫ Umap (kerι f)) ≫ Umap f = SSet.const (zeroV B) := by
  ext n x
  change (f.app n).hom ((e.app n x : (kerObj f).obj n).1) =
    (SSet.const (zeroV B) : Q ⟶ U B).app n x
  rw [const_zeroV_app]
  exact (e.app n x).2

/-- **Lifting against a split linear surjection.** -/
theorem hasLiftingProperty_of_split (σ : B ⟶ A) (hσ : σ ≫ f = 𝟙 B) {Y W : SSet.{u}}
    (μ : Y ⟶ W) (eY : U A ≅ Y) (eW : U B ≅ W) (hμ : eY.hom ≫ μ = Umap f ≫ eW.hom)
    {P Q : SSet.{u}} (j : P ⟶ Q) [HasLiftingProperty j (terminal.from (U (kerObj f)))] :
    HasLiftingProperty j μ := by
  refine ⟨fun {a b} sq => ?_⟩
  let a' := a ≫ eY.inv
  let b' := b ≫ eW.inv
  have hμ' : eY.inv ≫ Umap f = μ ≫ eW.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hμ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ha' : a' ≫ Umap f = j ≫ b' := by
    simp only [a', b', Category.assoc, hμ']
    rw [← Category.assoc, sq.w, Category.assoc]
  have hσ' : Umap σ ≫ Umap f = 𝟙 (U B) := by
    rw [← Functor.whiskerRight_comp, hσ, Functor.whiskerRight_id']
  let y₁ := b' ≫ Umap σ
  have hy₁ : y₁ ≫ Umap f = b' := by simp only [y₁, Category.assoc, hσ', Category.comp_id]
  let d := subH a' (j ≫ y₁)
  have hd : d ≫ Umap f = SSet.const (zeroV B) := by
    simp only [d, subH_comp_Umap, Category.assoc, hy₁, ha', subH_self]
  have sqK : CommSq (toKerU f d hd) j (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let e := sqK.lift
  let y := addH y₁ (e ≫ Umap (kerι f))
  have hjy : j ≫ y = a' := by
    have h1 : j ≫ e ≫ Umap (kerι f) = d := by
      rw [← Category.assoc, sqK.fac_left, toKerU_comp]
    rw [comp_addH, h1]
    exact addH_subH _ _
  have hyf : y ≫ Umap f = b' := by
    simp only [y, addH_comp_Umap, hy₁, kerU_comp_zero, addH_const_zero]
  exact ⟨⟨{ l := y ≫ eY.hom
            fac_left := by rw [← Category.assoc, hjy, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]
            fac_right := by rw [Category.assoc, hμ, ← Category.assoc, hyf, Category.assoc,
              Iso.inv_hom_id, Category.comp_id] }⟩⟩

end StableAdams.ArithmeticFractureSquare.BKCompleteness
