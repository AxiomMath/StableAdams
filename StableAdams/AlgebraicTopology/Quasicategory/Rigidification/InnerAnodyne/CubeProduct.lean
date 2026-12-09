module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.CellCube
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products of homs and cubes along a sequence of cells

For cell data `D` of `f : A ⟶ B`, vertices `x, y` of `A` and a list `α = [i₁, …, iⱼ]` of cells:

* `Pr x y α = 𝔖A(x, s₁) × Cub i₁ × 𝔖A(t₁, s₂) × ⋯ × Cub iⱼ × 𝔖A(tⱼ, y)`;
* `π x y α : Pr x y α ⟶ 𝔖B(f x, f y)`, composition of the images (`𝔖 f` on the `A`-factors and
  `κ` on the cubes);
* `Qr x y α ⊆ Pr x y α`: some cube coordinate lies in the cubical horn (empty for `α = []`);
  **anodyne** for `α ≠ []` (`Qr_anod`, a pushout-product with the anodyne cubical horn).
-/

open CategoryTheory Limits Opposite MonoidalCategory

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

/-- Composition of three hom maps (generic, any `K`). -/
def cmp3 {K : SSet.{u}} {P₁ P₂ P₃ : SSet.{u}} {a b c d : K.obj (op (SimplexCategory.mk 0))}
    (g₁ : P₁ ⟶ EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a : Rig K) (Rig.mk b))
    (g₂ : P₂ ⟶ EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk b : Rig K) (Rig.mk c))
    (g₃ : P₃ ⟶ EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk c : Rig K) (Rig.mk d)) :
    MonoidalCategory.tensorObj P₁ (MonoidalCategory.tensorObj P₂ P₃) ⟶
      EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a : Rig K) (Rig.mk d) where
  app U := ↾fun t => (g₁.app U t.1 : mkO K _ a ⟶ mkO K _ b) ≫ (g₂.app U t.2.1 : mkO K _ b ⟶ mkO K _ c) ≫
    (g₃.app U t.2.2 : mkO K _ c ⟶ mkO K _ d)
  naturality U V φ := by
    ext t
    change (g₁.app V ((P₁.map φ) t.1) : mkO K _ a ⟶ mkO K _ b) ≫ g₂.app V ((P₂.map φ) t.2.1) ≫
      g₃.app V ((P₃.map φ) t.2.2) = (opF φ.unop).map ((g₁.app U t.1 : mkO K _ a ⟶ mkO K _ b) ≫
        (g₂.app U t.2.1 : mkO K _ b ⟶ mkO K _ c) ≫ (g₃.app U t.2.2 : mkO K _ c ⟶ mkO K _ d))
    rw [NatTrans.naturality_apply g₁, NatTrans.naturality_apply g₂, NatTrans.naturality_apply g₃]
    exact (((opF φ.unop).map_comp _ _).trans (congrArg _ ((opF φ.unop).map_comp _ _))).symm

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f)

/-- The source vertex of a cell, in `A`. -/
noncomputable abbrev s0 (i : D.I) : A.obj (op (SimplexCategory.mk 0)) := D.av i 0

/-- The target vertex of a cell, in `A`. -/
noncomputable abbrev s1 (i : D.I) : A.obj (op (SimplexCategory.mk 0)) := D.av i (Fin.last _)

/-- **The product of homs and cubes along a list of cells.** -/
noncomputable def Pr : A.obj (op (SimplexCategory.mk 0)) → A.obj (op (SimplexCategory.mk 0)) →
    List D.I → SSet.{u}
  | x, y, [] => HA x y
  | x, y, i :: α => MonoidalCategory.tensorObj (HA x (D.s0 i))
      (MonoidalCategory.tensorObj (D.Cub i) (Pr (D.s1 i) y α))

/-- **The composition map** `Pr x y α ⟶ 𝔖B(f x, f y)`. -/
noncomputable def π : (x y : A.obj (op (SimplexCategory.mk 0))) → (α : List D.I) →
    (D.Pr x y α ⟶ HB (f.app _ x) (f.app _ y))
  | x, y, [] => (rigMap f).map (Rig.mk x) (Rig.mk y)
  | x, y, i :: α => cmp3 ((rigMap f).map (Rig.mk x) (Rig.mk (D.s0 i))) (D.κ i) (π (D.s1 i) y α)

/-- **The horn part** `Qr x y α ⊆ Pr x y α`: some cube coordinate in the cubical horn. -/
noncomputable def Qr : (x y : A.obj (op (SimplexCategory.mk 0))) → (α : List D.I) →
    (D.Pr x y α).Subcomplex
  | _, _, [] => ⊥
  | x, y, i :: α => (⊥ : (HA x (D.s0 i)).Subcomplex).unionProd ((D.H i).unionProd (Qr (D.s1 i) y α))

end CellData

open Simplicial

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f)

lemma Pr_cons (x y : A _⦋0⦌) (i : D.I) (α : List D.I) :
    D.Pr x y (i :: α) = (HA x (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y α)) := rfl

lemma π_nil_app (x y : A _⦋0⦌) {q : ℕ} (w : (D.Pr x y []).obj (op ⦋q⦌)) :
    (D.π x y []).app _ w = ((rigMap f).map (Rig.mk x) (Rig.mk y)).app _ w := rfl

lemma π_cons_app (x y : A _⦋0⦌) (i : D.I) (α : List D.I) {q : ℕ}
    (t : (D.Pr x y (i :: α)).obj (op ⦋q⦌)) :
    (D.π x y (i :: α)).app _ t =
      (((rigMap f).map (Rig.mk x) (Rig.mk (D.s0 i))).app _ t.1 :
        mkO B q (f.app _ x) ⟶ mkO B q (f.app _ (D.s0 i))) ≫ (D.κ i).app _ t.2.1 ≫
        (D.π (D.s1 i) y α).app _ t.2.2 := rfl

lemma mem_Qr_cons (x y : A _⦋0⦌) (i : D.I) (α : List D.I) {U : SimplexCategoryᵒᵖ}
    (t : (HA x (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y α)).obj U) :
    t ∈ (D.Qr x y (i :: α)).obj U ↔ t.2.1 ∈ (D.H i).obj U ∨ t.2.2 ∈ (D.Qr (D.s1 i) y α).obj U := by
  change t ∈ ((⊥ : (HA x (D.s0 i)).Subcomplex).unionProd
    ((D.H i).unionProd (D.Qr (D.s1 i) y α))).obj U ↔ _
  constructor
  · rintro (⟨-, (⟨-, h⟩ | ⟨h, -⟩)⟩ | ⟨h, -⟩)
    · exact Or.inr h
    · exact Or.inl h
    · exact h.elim
  · rintro (h | h)
    · exact Or.inl ⟨trivial, Or.inr ⟨h, trivial⟩⟩
    · exact Or.inl ⟨trivial, Or.inl ⟨trivial, h⟩⟩

/-- **The horn part is anodyne** (for a nonempty list). -/
theorem Qr_anod (x y : A _⦋0⦌) (i : D.I) (α : List D.I) :
    anodyneExtensions (D.Qr x y (i :: α)).ι :=
  anodyneExtensions_unionProd_ι _ _ (anodyneExtensions_unionProd_ι' _ _ (D.H_anod i))

end CellData

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
