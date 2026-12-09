module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerve homotopies in arbitrary universes

Universe-general copies (categories `C : Type u` with `Category.{v}`, nerves in
`SSet.{max u v}`) of the small-category lemmas of `SignedWordHammockDiagram.ThmA` and `RelativeCategoryHammocks.DeltaComma`:

* `natHtpyU`: the simplicial homotopy of a natural transformation; `nerveMap_weak_of_natTransU`,
  `nerveMap_weak_iff_of_natTransU`;
* `nerveMap_weak_of_retractionU`: the nerve of a retraction up to a natural transformation is weak;
* `wcontr_nerve_of_terminalU`: a category with a terminal object has a weakly contractible nerve.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe w v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

section NatTrans

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- A natural transformation as a functor to arrows (general universes). -/
def arrowFunU {F G : C ⥤ D} (α : F ⟶ G) : C ⥤ ComposableArrows D 1 where
  obj c := ComposableArrows.mk₁ (α.app c)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (α.naturality f).symm
  map_id _ := ComposableArrows.hom_ext₁ (F.map_id _) (G.map_id _)
  map_comp _ _ := ComposableArrows.hom_ext₁ (F.map_comp _ _) (G.map_comp _ _)

/-- **The simplicial homotopy of a natural transformation** (general universes). -/
def natHtpyU {F G : C ⥤ D} (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
      Functor.uncurry.obj (arrowFunU α)
  naturality _ _ _ := rfl

lemma ι₀_natHtpyU {F G : C ⥤ D} (α : F ⟶ G) : SSet.ι₀ ≫ natHtpyU α = nerveMap F := by
  ext q c
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((arrowFunU α).map (c.map h)).app 0 ≫ ((arrowFunU α).obj (c.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₁_natHtpyU {F G : C ⥤ D} (α : F ⟶ G) : SSet.ι₁ ≫ natHtpyU α = nerveMap G := by
  ext q c
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((arrowFunU α).map (c.map h)).app 1 ≫ ((arrowFunU α).obj (c.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem nerveMap_weak_of_natTransU {F G : C ⥤ D} (α : F ⟶ G)
    (hF : SSetW.IsWeakEquivalence (nerveMap F)) : SSetW.IsWeakEquivalence (nerveMap G) :=
  weak_of_homotopy (natHtpyU α) (ι₀_natHtpyU α) (ι₁_natHtpyU α) hF

theorem nerveMap_weak_iff_of_natTransU {F G : C ⥤ D} (α : F ⟶ G) :
    SSetW.IsWeakEquivalence (nerveMap F) ↔ SSetW.IsWeakEquivalence (nerveMap G) := by
  refine ⟨nerveMap_weak_of_natTransU α, fun hG => ?_⟩
  unfold SSetW.IsWeakEquivalence at hG ⊢
  exact (IsWeakHomotopyEquivalence.iff_of_homotopic
    (KanQuillen.homotopic_of_homotopy (natHtpyU α) (ι₀_natHtpyU α) (ι₁_natHtpyU α))).2 hG

/-- **The nerve of a retraction up to a natural transformation is weak.** -/
lemma nerveMap_weak_of_retractionU (r : C ⥤ D) (j : D ⥤ C) (hjr : j ⋙ r = 𝟭 D)
    (h : SSetW.IsWeakEquivalence (nerveMap (r ⋙ j))) : SSetW.IsWeakEquivalence (nerveMap r) := by
  have h2 : SSetW.IsWeakEquivalence (nerveMap (j ⋙ r)) := by
    rw [hjr]; exact SSetW.isWeakEquivalence_id _
  unfold SSetW.IsWeakEquivalence at h h2 ⊢
  change IsWeakHomotopyEquivalence (SSet.toTop.map (nerveMap r ≫ nerveMap j)).hom at h
  change IsWeakHomotopyEquivalence (SSet.toTop.map (nerveMap j ≫ nerveMap r)).hom at h2
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at h h2
  exact IsWeakHomotopyEquivalence.of_comp_of_comp h h2

end NatTrans

section Terminal

variable {C : Type u} [Category.{v} C] {T : C} (hT : IsTerminal T)

/-- `c ↦ (c ⟶ T)`. -/
def toTermU : C ⥤ ComposableArrows C 1 where
  obj c := ComposableArrows.mk₁ (hT.from c)
  map f := ComposableArrows.homMk₁ f (𝟙 T) (hT.hom_ext _ _)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl (Category.id_comp _).symm

/-- The contraction of `N C` onto the vertex `T` (general universes). -/
def nerveContractionU : nerve C ⊗ Δ[1] ⟶ nerve C where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙
      Functor.uncurry.obj (toTermU hT)
  naturality _ _ _ := rfl

lemma ι₀_nerveContractionU : SSet.ι₀ ≫ nerveContractionU hT = 𝟙 (nerve C) := by
  ext q F
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((toTermU hT).map (F.map h)).app 0 ≫ ((toTermU hT).obj (F.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₁_nerveContractionU :
    SSet.ι₁ ≫ nerveContractionU hT = SSet.const (ComposableArrows.mk₀ T : (nerve C) _⦋0⦌) := by
  ext q F
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((toTermU hT).map (F.map h)).app 1 ≫ ((toTermU hT).obj (F.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- **A category with a terminal object has a weakly contractible nerve** (general universes). -/
theorem wcontr_nerve_of_terminalU (hT : IsTerminal T) : WContr (nerve C) :=
  RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_toPoint_of_contraction _ (nerveContractionU hT)
    (ι₀_nerveContractionU hT) (ι₁_nerveContractionU hT)

end Terminal

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
