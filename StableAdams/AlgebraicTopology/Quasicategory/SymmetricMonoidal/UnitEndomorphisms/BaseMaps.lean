module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base maps of `Fin_*` and their edges and triangles in `N(Fin_*)`

The zero maps `zeroM m n : ⟨m⟩ → ⟨n⟩` of `Fin_*`; the edge `bE f` and the triangle `bT f g` of
`N(Fin_*)` of a map and of two composable maps, with the faces of `bT f g` (`bT_δ2`, `bT_δ0`,
`bT_δ1`); and `fvx`, a vertex of `E` over a vertex `s` of `N(Fin_*)` as a vertex of the fibre of
`p : E ⟶ N(Fin_*)` over `s`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice

/-! ### Maps of `Fin_*` -/

/-- The zero map `⟨m⟩ → ⟨n⟩`. -/
def zeroM (m n : ℕ) : (⟨m⟩ : FinPt) ⟶ ⟨n⟩ := GammaSpaceHomotopyTheory.FinPt.zeroHom _ _

lemma finPt_ext {m n : ℕ} {f g : (⟨m⟩ : FinPt) ⟶ ⟨n⟩} (h : ∀ j, f.1 j = g.1 j) : f = g :=
  GammaSpaceHomotopyTheory.FinPt.hom_ext h

lemma zero_comp_zero : zeroM 1 0 ≫ zeroM 0 1 = zeroM 1 1 := rfl

lemma zero_from (f : (⟨0⟩ : FinPt) ⟶ ⟨1⟩) : f = zeroM 0 1 :=
  finPt_ext fun j => by fin_cases j; exact f.2

lemma comp_id' {m n : ℕ} (f : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) : f ≫ 𝟙 _ = f := rfl
lemma id_comp' {m n : ℕ} (f : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) : 𝟙 _ ≫ f = f := rfl

/-! ### Edges and triangles of `N(Fin_*)` -/

/-- The edge of `N(Fin_*)` of a map. -/
abbrev bE {m n : ℕ} (f : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) : CoCart.NFin.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map f : CoCart.pt.{u} m ⟶ CoCart.pt n)

/-- The triangle of `N(Fin_*)` of two composable maps. -/
abbrev bT {l m n : ℕ} (f : (⟨l⟩ : FinPt) ⟶ ⟨m⟩) (g : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) : CoCart.NFin.{u} _⦋2⦌ :=
  ComposableArrows.mk₂ (AsSmall.up.map f : CoCart.pt.{u} l ⟶ CoCart.pt m) (AsSmall.up.map g)

lemma bT_δ2 {l m n : ℕ} (f : (⟨l⟩ : FinPt) ⟶ ⟨m⟩) (g : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) :
    CoCart.NFin.{u}.δ 2 (bT f g) = bE f := nerve.δ₂_mk₂_eq _ _

lemma bT_δ0 {l m n : ℕ} (f : (⟨l⟩ : FinPt) ⟶ ⟨m⟩) (g : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) :
    CoCart.NFin.{u}.δ 0 (bT f g) = bE g := nerve.δ₀_mk₂_eq _ _

lemma bT_δ1 {l m n : ℕ} (f : (⟨l⟩ : FinPt) ⟶ ⟨m⟩) (g : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) :
    CoCart.NFin.{u}.δ 1 (bT f g) = bE (f ≫ g) := by
  rw [nerve.δ₁_mk₂_eq, ← Functor.map_comp]

lemma bE_δ1 {m n : ℕ} (f : (⟨m⟩ : FinPt) ⟶ ⟨n⟩) : CoCart.NFin.{u}.δ 1 (bE f) = CoCart.vtx m :=
  ComposableArrows.ext₀ rfl

lemma bE_id (m : ℕ) : bE.{u} (𝟙 (⟨m⟩ : FinPt)) = CoCart.NFin.{u}.σ 0 (CoCart.vtx m) :=
  ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-! ### Fibre vertices -/

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})

/-- A vertex of `E` over `s` as a vertex of the fibre. -/
def fvx (s : CoCart.NFin.{u} _⦋0⦌) (v : E _⦋0⦌) (h : p.app _ v = s) : (CoCart.fib p s : SSet.{u}) _⦋0⦌ :=
  ⟨v, by
    change p.app _ v = CoCart.NFin.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s
    rw [h, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
      Functor.map_id_apply]⟩

end StableAdams.PicardFundamentalGroup
