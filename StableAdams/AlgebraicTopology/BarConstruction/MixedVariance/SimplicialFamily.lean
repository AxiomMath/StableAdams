module

public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.CommonSections
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial families of bifunctors and their coefficient inclusions

For fixed small `S`, `T`
and a simplicial bifunctor `K_• : Δᵒᵖ ⥤ (Sᵒᵖ × T ⥤ Type)`, the levelwise zigzag is a zigzag of
maps of bisimplicial sets whose diagonals are weak (`mixed_family_diag_weak` for the family
`K_• ⋙ ofK S T`), and for every selected `(s, t)` the sections `σᵢ` assemble into maps of
bisimplicial sets `famSec i` out of `q ↦ K_q(s, t)` (whose diagonal is the simplicial
coefficient `q ↦ K_q(s, t)`, `coeffIso`), commuting strictly with the levelwise zigzag
(`mixed_family_sections`); no object or contraction depending on `q` is chosen, and the
compatibility homotopies are constant.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData

variable (S T : Type w) [SmallCategory S] [SmallCategory T] (s : S) (t : T)

/-- `K ↦ K(s, t)` as a constant simplicial set. -/
def cK : (Sᵒᵖ × T ⥤ Type w) ⥤ SSet.{w} :=
  (evaluation _ _).obj (op s, t) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A family of natural sections gives a natural transformation over fixed `S, T`. -/
def mkSecNat (N : MData.{w} ⥤ SSet.{w})
    (σ : ∀ (D : MData.{w}) (s : D.S) (t : D.T), cst D s t ⟶ N.obj D)
    (h : ∀ {D D' : MData.{w}} (f : D ⟶ D') (s : D.S) (t : D.T),
      σ D s t ≫ N.map f = cstMap f s t ≫ σ D' _ _) :
    cK S T s t ⟶ ofK S T ⋙ N where
  app K := σ ((ofK S T).obj K) s t
  naturality _ _ φ := (h ((ofK S T).map φ) s t).symm

/-- The natural section of the node `nᵢ`, `i = 1, …, 11`. -/
def secNat (i : Fin 11) : Σ N : MData.{w} ⥤ SSet.{w}, (cK S T s t ⟶ ofK S T ⋙ N) :=
  match i with
  | 0 => ⟨n₁, mkSecNat S T s t n₁ σ₁ fun f s t => (mixed_sections_natural f s t).1⟩
  | 1 => ⟨n₂, mkSecNat S T s t n₂ σ₂ fun f s t => (mixed_sections_natural f s t).2.1⟩
  | 2 => ⟨n₃, mkSecNat S T s t n₃ σ₃ fun f s t => (mixed_sections_natural f s t).2.2.1⟩
  | 3 => ⟨n₄, mkSecNat S T s t n₄ σ₄ fun f s t => (mixed_sections_natural f s t).2.2.2.1⟩
  | 4 => ⟨n₅, mkSecNat S T s t n₅ σ₅ fun f s t => (mixed_sections_natural f s t).2.2.2.2.1⟩
  | 5 => ⟨n₆, mkSecNat S T s t n₆ σ₆ fun f s t =>
      (mixed_sections_natural f s t).2.2.2.2.2.1⟩
  | 6 => ⟨n₇, mkSecNat S T s t n₇ σ₇ fun f s t =>
      (mixed_sections_natural f s t).2.2.2.2.2.2.1⟩
  | 7 => ⟨n₈, mkSecNat S T s t n₈ σ₈ fun f s t =>
      (mixed_sections_natural f s t).2.2.2.2.2.2.2.1⟩
  | 8 => ⟨n₉, mkSecNat S T s t n₉ σ₉ fun f s t =>
      (mixed_sections_natural f s t).2.2.2.2.2.2.2.2.1⟩
  | 9 => ⟨n₁₀, mkSecNat S T s t n₁₀ σ₁₀ fun f s t =>
      (mixed_sections_natural f s t).2.2.2.2.2.2.2.2.2.1⟩
  | 10 => ⟨n₁₁, mkSecNat S T s t n₁₁ σ₁₁ fun f s t =>
      (mixed_sections_natural f s t).2.2.2.2.2.2.2.2.2.2⟩

/-- The section of node `i` of a simplicial family, a map of bisimplicial sets. -/
abbrev famSec (Kq : SimplexCategoryᵒᵖ ⥤ (Sᵒᵖ × T ⥤ Type w)) (i : Fin 11) :
    Kq ⋙ cK S T s t ⟶ Kq ⋙ ofK S T ⋙ (secNat S T s t i).1 :=
  Functor.whiskerLeft Kq (secNat S T s t i).2

/-- **The diagonal of `q ↦ K_q(s, t)` (constant in the inner direction) is the simplicial
coefficient `q ↦ K_q(s, t)`.** -/
def coeffIso (Kq : SimplexCategoryᵒᵖ ⥤ (Sᵒᵖ × T ⥤ Type w)) :
    Bisimplicial.diag.obj (Kq ⋙ cK S T s t) ≅ Kq ⋙ (evaluation _ _).obj (op s, t) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- **The simplicial coefficient inclusions commute strictly with the levelwise zigzag** (maps
of bisimplicial sets, hence also after the diagonal), for a simplicial family of bifunctors over
fixed `S, T` and a selected `(s, t)`. -/
theorem mixed_family_sections (Kq : SimplexCategoryᵒᵖ ⥤ (Sᵒᵖ × T ⥤ Type w)) :
    famSec S T s t Kq 0 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₁ = famSec S T s t Kq 1 ∧
    famSec S T s t Kq 2 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₂ = famSec S T s t Kq 1 ∧
    famSec S T s t Kq 2 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₃ = famSec S T s t Kq 3 ∧
    famSec S T s t Kq 4 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₄ = famSec S T s t Kq 3 ∧
    famSec S T s t Kq 5 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₅ = famSec S T s t Kq 4 ∧
    famSec S T s t Kq 5 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₆ = famSec S T s t Kq 6 ∧
    famSec S T s t Kq 7 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₇ = famSec S T s t Kq 6 ∧
    famSec S T s t Kq 7 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₈ = famSec S T s t Kq 8 ∧
    famSec S T s t Kq 9 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₉ = famSec S T s t Kq 8 ∧
    famSec S T s t Kq 9 ≫ Functor.whiskerLeft (Kq ⋙ ofK S T) z₁₀ = famSec S T s t Kq 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext1 q <;>
    have hq := mixed_common_sections ((ofK S T).obj (Kq.obj q)) s t
  exacts [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2]

lemma diag_tri {A B C : Bisimplicial.BisSet.{w}} {L : SSet.{w}} (e : L ⟶ Bisimplicial.diag.obj A)
    {a : A ⟶ C} {b : C ⟶ B} {c : A ⟶ B} (h : a ≫ b = c) :
    (e ≫ Bisimplicial.diag.map a) ≫ Bisimplicial.diag.map b = e ≫ Bisimplicial.diag.map c := by
  rw [Category.assoc, ← Bisimplicial.diag.map_comp, h]

/-- The diagonal section of node `i` out of the simplicial coefficient `q ↦ K_q(s, t)`. -/
abbrev diagSec (Kq : SimplexCategoryᵒᵖ ⥤ (Sᵒᵖ × T ⥤ Type w)) (i : Fin 11) :=
  (coeffIso S T s t Kq).inv ≫ Bisimplicial.diag.map (famSec S T s t Kq i)

/-- **The diagonal comparison of a simplicial family preserves the simplicial coefficient
inclusion**: the diagonal sections out of the simplicial coefficient `q ↦ K_q(s, t)` commute
strictly (constant homotopies) with the diagonal zigzag, whose maps are weak
(`mixed_family_diag_weak`). -/
theorem mixed_family_diagonal_sections (Kq : SimplexCategoryᵒᵖ ⥤ (Sᵒᵖ × T ⥤ Type w)) :
    diagSec S T s t Kq 0 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₁) =
      diagSec S T s t Kq 1 ∧
    diagSec S T s t Kq 2 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₂) =
      diagSec S T s t Kq 1 ∧
    diagSec S T s t Kq 2 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₃) =
      diagSec S T s t Kq 3 ∧
    diagSec S T s t Kq 4 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₄) =
      diagSec S T s t Kq 3 ∧
    diagSec S T s t Kq 5 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₅) =
      diagSec S T s t Kq 4 ∧
    diagSec S T s t Kq 5 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₆) =
      diagSec S T s t Kq 6 ∧
    diagSec S T s t Kq 7 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₇) =
      diagSec S T s t Kq 6 ∧
    diagSec S T s t Kq 7 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₈) =
      diagSec S T s t Kq 8 ∧
    diagSec S T s t Kq 9 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₉) =
      diagSec S T s t Kq 8 ∧
    diagSec S T s t Kq 9 ≫ Bisimplicial.diag.map (Functor.whiskerLeft (Kq ⋙ ofK S T) z₁₀) =
      diagSec S T s t Kq 10 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := mixed_family_sections S T s t Kq
  exact ⟨diag_tri _ h₁, diag_tri _ h₂, diag_tri _ h₃, diag_tri _ h₄, diag_tri _ h₅,
    diag_tri _ h₆, diag_tri _ h₇, diag_tri _ h₈, diag_tri _ h₉, diag_tri _ h₁₀⟩

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData
