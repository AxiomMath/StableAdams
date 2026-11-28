module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Edge quotients of quasicategories and inverse triangles

The edge-quotient category `h₂X` is functorial in simplicial maps; its hom set `x → y` is
`π₀ Map^R_X(x, y)` (vertices of `Map^R_X(x, y)` are the edges `x → y`, its edges are the triangles
`T(1_x, g, f)`, so its component relation is `R = L`); a triple of edges admits a triangle
`T(f, g, h)` iff `[g] ∘ [f] = [h]`; and an edge is an equivalence iff it has one edge `g` with
triangles `T(f, g, 1_x)` and `T(g, f, 1_y)`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace QCat

universe u

open SSet Truncated

variable {X : SSet.{u}} [X.Quasicategory]

/-- **Triangles are factorizations**: `T(f, g, h)` exists iff `[g] ∘ [f] = [h]`. -/
theorem tri_iff {x y z : X _⦋0⦌} (f : X.Edge x y) (g : X.Edge y z) (h : X.Edge x z) :
    Nonempty (Tri X f g h) ↔ cls f ≫ cls g = cls h := by
  have key := Truncated.Edge.CompStruct.nonempty_iff (X := (truncation 2).obj X)
    (f := f.toTruncated) (g := g.toTruncated) (h := h.toTruncated)
  constructor
  · rintro ⟨t⟩; exact key.1 ⟨t.toTruncated⟩
  · intro e; obtain ⟨t⟩ := key.2 e; exact ⟨SSet.Edge.CompStruct.ofTruncated t⟩

lemma cls_id (x : X _⦋0⦌) : cls (SSet.Edge.id x) = 𝟙 _ := rfl

lemma cls_surjective {x y : X _⦋0⦌} (φ : (HomotopyCategory₂.mk x : h2 X) ⟶ HomotopyCategory₂.mk y) :
    ∃ f : X.Edge x y, cls f = φ := by
  obtain ⟨f, rfl⟩ := HomotopyCategory₂.homMk_surjective φ
  exact ⟨SSet.Edge.ofTruncated f, rfl⟩

/-- **Equivalence edges are those with one inverse edge and two inverse triangles.** -/
theorem isEquivEdge_iff {x y : X _⦋0⦌} (f : X.Edge x y) :
    IsEquivEdge f ↔ ∃ g : X.Edge y x, Nonempty (Tri X f g (SSet.Edge.id x)) ∧
      Nonempty (Tri X g f (SSet.Edge.id y)) := by
  constructor
  · intro hf
    haveI : IsIso (cls f) := hf
    obtain ⟨g, hg⟩ := cls_surjective (inv (cls f))
    refine ⟨g, (tri_iff _ _ _).2 ?_, (tri_iff _ _ _).2 ?_⟩
    · rw [hg, cls_id, IsIso.hom_inv_id]
    · rw [hg, cls_id, IsIso.inv_hom_id]
  · rintro ⟨g, h1, h2⟩
    exact ⟨⟨cls g, by rw [← cls_id, ← (tri_iff _ _ _).1 h1], by rw [← cls_id, ← (tri_iff _ _ _).1 h2]⟩⟩

/-! ### Functoriality -/

variable {Y : SSet.{u}} [Y.Quasicategory]

/-- **`h₂` is functorial in simplicial maps.** -/
noncomputable def hMap (φ : X ⟶ Y) : h2 X ⥤ h2 Y where
  obj a := HomotopyCategory₂.mk (((truncation 2).map φ).app _ a.pt)
  map {a b} := Quotient.lift (fun f => HomotopyCategory₂.homMk (f.map ((truncation 2).map φ))) (fun f g h => by
    obtain ⟨t⟩ := h
    apply Quotient.sound
    have t' := t.map ((truncation 2).map φ)
    rw [Truncated.Edge.map_id] at t'
    exact ⟨t'⟩)
  map_id a := by
    change HomotopyCategory₂.homMk ((Truncated.Edge.id a.pt).map ((truncation 2).map φ)) = 𝟙 _
    rw [Truncated.Edge.map_id]; rfl
  map_comp {a b c} f g := by
    induction f using Quotient.inductionOn with
    | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
    change HomotopyCategory₂.homMk ((Truncated.Edge.comp f g).map ((truncation 2).map φ)) =
      HomotopyCategory₂.homMk (f.map ((truncation 2).map φ)) ≫ HomotopyCategory₂.homMk (g.map ((truncation 2).map φ))
    exact (((Truncated.Edge.compStruct f g).map ((truncation 2).map φ)).homotopyCategory₂_fac).symm

lemma hMap_cls (φ : X ⟶ Y) {x y : X _⦋0⦌} (f : X.Edge x y) : (hMap φ).map (cls f) = cls (f.map φ) := rfl

/-! ### The hom sets are components of the right mapping spaces -/

open MappingSpace

variable (x y : X _⦋0⦌)

lemma L_iff_R {f g : X.Edge x y} : L f g ↔ R f g := by
  unfold L R
  constructor
  · rintro ⟨t⟩
    obtain ⟨t'⟩ := Truncated.homotopicL_iff_homotopicR.1 ⟨t.toTruncated⟩
    exact ⟨SSet.Edge.CompStruct.ofTruncated t'⟩
  · rintro ⟨t⟩
    obtain ⟨t'⟩ := Truncated.homotopicL_iff_homotopicR.2 ⟨t.toTruncated⟩
    exact ⟨SSet.Edge.CompStruct.ofTruncated t'⟩

end QCat

end StableAdams.SectionedFibrationClassification
