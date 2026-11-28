module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.MixedWord
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Natural transformations as simplicial homotopies, and zigzag inverses

For ordinary
categories in an arbitrary universe (`C : Type u`, `Category.{v} C`; the nerve is in
`SSet.{max u v}`):

* `natHtpy α`: the simplicial homotopy `N C ⊗ Δ[1] ⟶ N D` of a natural transformation (the
  construction of `SignedWordHammockDiagram.ThmA.natHtpy`, without the smallness hypothesis), a
  cylinder from `nerveMap F` to `nerveMap G` (`cyl_natHtpy`);
* `weak_iff_of_zigzag`: two maps joined by a finite zigzag of cylinders are weak equivalences
  together; such zigzags are stable under composition (`zigzag_comp_left`, `zigzag_comp_right`);
* `weak_of_isZigzagInverse`: a map with an inverse up to finite zigzags of simplicial homotopies
  is a weak equivalence.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe v u w

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.NZ

open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

/-! ### Homotopies of natural transformations -/

section NatTrans

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- A natural transformation as a functor to arrows. -/
def arrowFun {F G : C ⥤ D} (α : F ⟶ G) : C ⥤ ComposableArrows D 1 where
  obj c := ComposableArrows.mk₁ (α.app c)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (α.naturality f).symm
  map_id _ := ComposableArrows.hom_ext₁ (F.map_id _) (G.map_id _)
  map_comp _ _ := ComposableArrows.hom_ext₁ (F.map_comp _ _) (G.map_comp _ _)

/-- **The simplicial homotopy of a natural transformation.** -/
def natHtpy {F G : C ⥤ D} (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
      Functor.uncurry.obj (arrowFun α)
  naturality _ _ _ := rfl

lemma ι₀_natHtpy {F G : C ⥤ D} (α : F ⟶ G) : SSet.ι₀ ≫ natHtpy α = nerveMap F := by
  ext q c
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((arrowFun α).map (c.map h)).app 0 ≫ ((arrowFun α).obj (c.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₁_natHtpy {F G : C ⥤ D} (α : F ⟶ G) : SSet.ι₁ ≫ natHtpy α = nerveMap G := by
  ext q c
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((arrowFun α).map (c.map h)).app 1 ≫ ((arrowFun α).obj (c.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma cyl_natHtpy {F G : C ⥤ D} (α : F ⟶ G) : Cyl (nerveMap F) (nerveMap G) :=
  ⟨natHtpy α, ι₀_natHtpy α, ι₁_natHtpy α⟩

end NatTrans

/-! ### Zigzags of cylinders and weak equivalences -/

section Over

variable {X Y B : SSet.{w}}

/-- **Zigzags of homotopies preserve weak equivalences.** -/
theorem weak_iff_of_zigzag {f g : X ⟶ Y} (h : ZigzagHomotopic f g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  induction h with
  | rel f g h =>
    obtain ⟨H, h0, h1⟩ := h
    refine ⟨SignedWordHammockDiagram.ThmA.weak_of_homotopy H h0 h1, fun hg => ?_⟩
    unfold SSetW.IsWeakEquivalence at hg ⊢
    exact (IsWeakHomotopyEquivalence.iff_of_homotopic
      (KanQuillen.homotopic_of_homotopy H h0 h1)).2 hg
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

lemma zigzag_comp_left {Z : SSet.{w}} (a : Z ⟶ X) {f g : X ⟶ Y} (h : ZigzagHomotopic f g) :
    ZigzagHomotopic (a ≫ f) (a ≫ g) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, h0, h1⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨(a ▷ Δ[1]) ≫ H, ?_, ?_⟩
    · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h0]
    · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h1]
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

lemma zigzag_comp_right {Z : SSet.{w}} (b : Y ⟶ Z) {f g : X ⟶ Y} (h : ZigzagHomotopic f g) :
    ZigzagHomotopic (f ≫ b) (g ≫ b) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, h0, h1⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨H ≫ b, ?_, ?_⟩
    · rw [← Category.assoc, h0]
    · rw [← Category.assoc, h1]
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- If `g ≫ f` and `f ≫ g` are weak, so is `f`. -/
theorem weak_of_comp_of_comp {f : X ⟶ Y} {g : Y ⟶ X} (h1 : SSetW.IsWeakEquivalence (f ≫ g))
    (h2 : SSetW.IsWeakEquivalence (g ≫ f)) : SSetW.IsWeakEquivalence f := by
  unfold SSetW.IsWeakEquivalence at *
  rw [Functor.map_comp, TopCat.hom_comp] at h1 h2
  exact IsWeakHomotopyEquivalence.of_comp_of_comp h1 h2

/-- An inverse up to finite zigzags of homotopies makes a map weak. -/
theorem weak_of_isZigzagInverse {f : X ⟶ Y} {g : Y ⟶ X} (h : IsZigzagInverse f g) :
    SSetW.IsWeakEquivalence f :=
  weak_of_comp_of_comp ((weak_iff_of_zigzag h.1).2 (SSetW.isWeakEquivalence_id _))
    ((weak_iff_of_zigzag h.2).2 (SSetW.isWeakEquivalence_id _))

end Over

open SignedWordHammockDiagram.ThmA

variable {T I : Type u} [Category.{v} T] [Category.{v} I]

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.NZ
