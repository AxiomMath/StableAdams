module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe-general nerve homotopies and weak contractibility

`SignedWordHammockDiagram.ThmA` states its nerve lemmas for `SmallCategory`. Here the same arguments are given for
`C D : Type u` with `Category.{v}` (nerves in `SSet.{max u v}`):

* `natHtpy α` (a natural transformation is a simplicial homotopy of nerve maps),
  `nerveMap_weak_of_natTrans`, `nerveMap_weak_of_equivalence`, `wcontr_of_equivalence`;
* `nerveProdMap` (an isomorphism `N(A × B) ≅ N A × N B`), `wcontr_tensor`, `wcontr_nerve_prod`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Generic

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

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

theorem nerveMap_weak_of_natTrans {F G : C ⥤ D} (α : F ⟶ G)
    (hF : SSetW.IsWeakEquivalence (nerveMap F)) : SSetW.IsWeakEquivalence (nerveMap G) :=
  weak_of_homotopy (natHtpy α) (ι₀_natHtpy α) (ι₁_natHtpy α) hF

/-- **The nerve of an equivalence of categories is weak.** -/
theorem nerveMap_weak_of_equivalence (e : C ≌ D) :
    SSetW.IsWeakEquivalence (nerveMap e.functor) := by
  have h1 : SSetW.IsWeakEquivalence (nerveMap (e.functor ⋙ e.inverse)) :=
    nerveMap_weak_of_natTrans e.unitIso.hom (SSetW.isWeakEquivalence_id _)
  have h2 : SSetW.IsWeakEquivalence (nerveMap (e.inverse ⋙ e.functor)) :=
    nerveMap_weak_of_natTrans e.counitIso.inv (SSetW.isWeakEquivalence_id _)
  unfold SSetW.IsWeakEquivalence at h1 h2 ⊢
  rw [show nerveMap (e.functor ⋙ e.inverse) = nerveMap e.functor ≫ nerveMap e.inverse from rfl,
    CategoryTheory.Functor.map_comp, TopCat.hom_comp] at h1
  rw [show nerveMap (e.inverse ⋙ e.functor) = nerveMap e.inverse ≫ nerveMap e.functor from rfl,
    CategoryTheory.Functor.map_comp, TopCat.hom_comp] at h2
  exact IsWeakHomotopyEquivalence.of_comp_of_comp h1 h2

theorem wcontr_of_equivalence (e : C ≌ D) (hD : WContr (nerve D)) : WContr (nerve C) :=
  wcontr_of_weak _ (nerveMap_weak_of_equivalence e) hD

end NatTrans

/-! ### The nerve preserves binary products -/

section Prod

variable (A B : Type u) [Category.{v} A] [Category.{v} B]

/-- `N(A × B) ⟶ N A × N B`. -/
def nerveProdMap : nerve (A × B) ⟶ nerve A ⊗ nerve B where
  app _ := TypeCat.ofHom fun F =>
    (F ⋙ CategoryTheory.Prod.fst A B, F ⋙ CategoryTheory.Prod.snd A B)
  naturality _ _ _ := rfl

instance : IsIso (nerveProdMap A B) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (nerveProdMap A B) fun n => ?_
  rw [isIso_iff_bijective]
  exact Function.bijective_iff_has_inverse.2
    ⟨fun x => Functor.prod' x.1 x.2, fun F => rfl, fun x => rfl⟩

lemma wcontr_tensor {K L : SSet.{u}} (hK : WContr K) (hL : WContr L) : WContr (K ⊗ L) := by
  have e : toPt (K ⊗ L) = (toPt K ⊗ₘ toPt L) ≫ toPt (Δ[0] ⊗ Δ[0]) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have ht : SSetW.IsWeakEquivalence (toPt (Δ[0] ⊗ Δ[0] : SSet.{u})) := by
    have : IsIso (toPt (Δ[0] ⊗ Δ[0] : SSet.{u})) :=
      ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _ ≫ CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _),
        CartesianMonoidalCategory.hom_ext _ _
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    exact SSetW.isWeakEquivalence_of_isIso _
  unfold WContr
  rw [e]
  exact (SSetW.isWeakEquivalence_tensorHom hK hL).comp ht

theorem wcontr_nerve_prod (hA : WContr (nerve A)) (hB : WContr (nerve B)) :
    WContr (nerve (A × B)) :=
  wcontr_of_weak (nerveProdMap A B) (SSetW.isWeakEquivalence_of_isIso _) (wcontr_tensor hA hB)

end Prod

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Generic
