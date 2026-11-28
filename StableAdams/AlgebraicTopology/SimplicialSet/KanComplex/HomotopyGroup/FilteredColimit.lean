module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FilteredColimit
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of homotopy groups of Kan complexes: later representatives

For a small filtered `J`, `F : J ⥤ SSet` with Kan values and a vertex `x₀` of one stage `j₀`:
over the filtered category `Under j₀` of later stages with the transported basepoints `F u x₀`,
the homotopy sets `π_r` of the later stages have colimit `π_r(colimit F, [x₀])`
(`isColimit_πUnderCocone`, as types, for every `r`).

This packages `StableAdams.GammaSpaceHomotopyTheory.KanCx.isColimit_πCocone`. The instance
`hasColimitsOfShape_grpCat_filtered` provides filtered colimits in `GrpCat`.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanCx

open SSet

/-- Filtered colimits exist in `GrpCat` (Mathlib's explicit filtered-colimit cocone). -/
instance hasColimitsOfShape_grpCat_filtered {K : Type u} [SmallCategory K] [IsFiltered K] :
    HasColimitsOfShape K GrpCat.{u} :=
  ⟨fun D => ⟨⟨⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} D⟩⟩⟩⟩

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ SSet.{u})
  (x : ∀ j, (F.obj j) _⦋0⦌) (hx : ∀ ⦃j k : J⦄ (u : j ⟶ k), (F.map u).app _ (x j) = x k)
  [∀ j, KanComplex (F.obj j)] (r : ℕ)

/-! ### Later representatives of a vertex -/

section Under

variable {F} (j₀ : J) (x₀ : (F.obj j₀) _⦋0⦌)

omit [∀ j, KanComplex (F.obj j)] in
lemma app_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (a : X.obj n) : (f ≫ g).app n a = g.app n (f.app n a) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- The transported basepoints over the category of later stages. -/
noncomputable def xU (k : Under j₀) : ((Under.forget j₀ ⋙ F).obj k) _⦋0⦌ :=
  (F.map k.hom).app _ x₀

omit [∀ j, KanComplex (F.obj j)] in
omit [IsFiltered J] in
lemma hxU ⦃k k' : Under j₀⦄ (g : k ⟶ k') :
    ((Under.forget j₀ ⋙ F).map g).app _ (xU j₀ x₀ k) = xU j₀ x₀ k' := by
  change (F.map g.right).app _ ((F.map k.hom).app _ x₀) = (F.map k'.hom).app _ x₀
  rw [← app_comp_apply, ← F.map_comp, Under.w g]

instance kanComplex_under (k : Under j₀) : KanComplex ((Under.forget j₀ ⋙ F).obj k) :=
  inferInstanceAs (KanComplex (F.obj k.right))

omit [∀ j, KanComplex (F.obj j)] in
lemma ι_xU (k : Under j₀) :
    (colimit.ι F k.right).app _ ((F.map k.hom).app _ x₀) = (colimit.ι F j₀).app _ x₀ :=
  ι_app_map F k.hom x₀

/-- The cocone of homotopy groups over `Under j₀`, with tip `π_r(colimit F, [x₀])`. -/
noncomputable def πUnderCocone :
    Cocone (πDiagram (Under.forget j₀ ⋙ F) (xU j₀ x₀) (hxU j₀ x₀) r) where
  pt := π (colimit F) r ((colimit.ι F j₀).app _ x₀)
  ι :=
    { app := fun k => TypeCat.ofHom (mapπ (colimit.ι F k.right) (ι_xU j₀ x₀ k))
      naturality := fun k k' g => by
        ext a
        obtain ⟨p, rfl⟩ := π.mk_surjective a
        change π.mk (push _ _ (push _ _ p)) = π.mk (push _ _ p)
        congr 1
        ext : 1
        change (p.map ≫ F.map g.right) ≫ colimit.ι F k'.right = p.map ≫ colimit.ι F k.right
        rw [Category.assoc]; exact congrArg (fun φ => p.map ≫ φ) (colimit.w F g.right) }

omit [∀ j, KanComplex (F.obj j)] in
lemma colimitIso_hom_xInf :
    (Functor.Final.colimitIso (Under.forget j₀) F).hom.app _
        (xInf (Under.forget j₀ ⋙ F) (xU j₀ x₀)) = (colimit.ι F j₀).app _ x₀ := by
  rw [← ι_x_eq (Under.forget j₀ ⋙ F) (xU j₀ x₀) (hxU j₀ x₀) (Under.mk (𝟙 j₀)),
    ← app_comp_apply, Functor.Final.ι_colimitIso_hom]
  exact ι_xU j₀ x₀ (Under.mk (𝟙 j₀))

omit [∀ j, KanComplex (F.obj j)] in
lemma colimitIso_inv_x :
    (Functor.Final.colimitIso (Under.forget j₀) F).inv.app _ ((colimit.ι F j₀).app _ x₀) =
      xInf (Under.forget j₀ ⋙ F) (xU j₀ x₀) := by
  rw [← colimitIso_hom_xInf, ← app_comp_apply, Iso.hom_inv_id]
  rfl

/-- Transport of homotopy groups along `colimit (Under.forget j₀ ⋙ F) ≅ colimit F`. -/
noncomputable def πColimitIsoEquiv :
    π (colimit (Under.forget j₀ ⋙ F)) r (xInf (Under.forget j₀ ⋙ F) (xU j₀ x₀)) ≃
      π (colimit F) r ((colimit.ι F j₀).app _ x₀) where
  toFun := mapπ (Functor.Final.colimitIso (Under.forget j₀) F).hom (colimitIso_hom_xInf j₀ x₀)
  invFun := mapπ (Functor.Final.colimitIso (Under.forget j₀) F).inv (colimitIso_inv_x j₀ x₀)
  left_inv a := by
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    rw [mapπ_mk, mapπ_mk, push_comp, push_congr (Iso.hom_inv_id _), push_id]
  right_inv a := by
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    rw [mapπ_mk, mapπ_mk, push_comp, push_congr (Iso.inv_hom_id _), push_id]

/-- **Later representatives**: for a vertex `x₀` at stage `j₀`, the homotopy groups of the later
representatives `F.map u x₀` (`u : j₀ ⟶ k`) have colimit `π_r(colimit F, [x₀])`, over the filtered
category `Under j₀`. -/
noncomputable def isColimit_πUnderCocone : IsColimit (πUnderCocone r j₀ x₀) :=
  IsColimit.ofIsoColimit (isColimit_πCocone (Under.forget j₀ ⋙ F) (xU j₀ x₀) (hxU j₀ x₀) r)
    (Cocone.ext (πColimitIsoEquiv r j₀ x₀).toIso fun k => by
      ext a
      obtain ⟨p, rfl⟩ := π.mk_surjective a
      change π.mk (push _ _ (push _ _ p)) = π.mk (push _ _ p)
      rw [push_comp, push_congr (Functor.Final.ι_colimitIso_hom (Under.forget j₀) F k)]
      rfl)

end Under

end KanCx

end StableAdams.GammaSpaceHomotopyTheory
