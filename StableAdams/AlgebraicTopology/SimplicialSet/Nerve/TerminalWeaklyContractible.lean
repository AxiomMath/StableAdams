module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerves of categories with a terminal object are contractible

For a category `C` with a terminal object `t`, the natural transformation `𝟭 ⟶ const t` gives
a functor `M : Fin 2 × C ⥤ C`, hence a simplicial homotopy (`contractHomotopy`) on the
(universe-lifted) nerve from the identity to the constant map at `t`. Consequently the map to
`Δ[0]` is a weak equivalence (`isWeakEquivalence_toPt_of_isTerminal`); in particular every
`N(J/j)` is weakly contractible (`isWeakEquivalence_overNerve_toPt`).
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {C : Type u₁} [Category.{v₁} C] {t : C} (ht : IsTerminal t)

/-- The functor `Fin 2 × C ⥤ C` of the contraction to `t`. -/
def contractM : Fin 2 × C ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (show 𝟭 C ⟶ (Functor.const C).obj t from
    { app := fun c => ht.from c, naturality := fun _ _ _ => ht.hom_ext _ _ }))

/-- The lifted nerve. -/
abbrev LN (C : Type u₁) [Category.{v₁} C] : SSet.{max u₁ v₁ w} :=
  SSet.uliftFunctor.{w}.obj (nerve C)

/-- The chain of the contraction at a simplex `σ` and a path parameter `s`. -/
def contractChain {d : ℕ} (σ : ComposableArrows C d) (s : Fin (d + 1) →o Fin 2) :
    ComposableArrows C d :=
  (s.monotone.functor.prod' σ) ⋙ contractM ht

lemma contractChain_whisker {d d' : ℕ} (σ : ComposableArrows C d) (s : Fin (d + 1) →o Fin 2)
    (θ : ⦋d'⦌ ⟶ ⦋d⦌) :
    contractChain ht (σ.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor)
        (s.comp θ.toOrderHom) =
      (contractChain ht σ s).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor := rfl

/-- **The contraction homotopy** on `N(C)`. -/
def contractHom : LN.{w} C ⊗ Δ[1] ⟶ LN.{w} C where
  app n := TypeCat.ofHom fun q => ULift.up (contractChain ht q.1.down
    (stdSimplex.objEquiv q.2).toOrderHom)
  naturality n m f := ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨⟨d⟩⟩ := n
    obtain ⟨⟨d'⟩⟩ := m
    rfl

lemma contractChain_zero {d : ℕ} (σ : ComposableArrows C d) :
    contractChain ht σ (OrderHom.const _ 0) = σ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i i' φ => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (𝟙 _ : (𝟭 C).obj _ ⟶ _) ≫ σ.map φ = σ.map φ
  exact Category.id_comp _

lemma contractChain_one {d : ℕ} (σ : ComposableArrows C d) :
    contractChain ht σ (OrderHom.const _ 1) = (Functor.const _).obj t := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i i' φ => ?_)
  exact ht.hom_ext _ _

/-- The vertex `t`. -/
def ptAt (t : C) : Δ[0] ⟶ LN.{w} C := yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ t))

lemma ι₀_contractHom : ι₀ ≫ contractHom.{w} ht = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  obtain ⟨⟨d⟩⟩ := n
  have e : (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : LN.{w} C ⟶ Δ[1]).app (op ⦋d⦌) σ)).toOrderHom =
      OrderHom.const _ 0 := by
    rw [objEquiv_const_app]; rfl
  change ULift.up (contractChain ht σ.down (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : LN.{w} C ⟶ Δ[1]).app (op ⦋d⦌) σ)).toOrderHom) = σ
  rw [e]
  exact ULift.ext (contractChain_zero ht σ.down)

lemma ι₁_contractHom : ι₁ ≫ contractHom.{w} ht = stdSimplex.isTerminalObj₀.from _ ≫ ptAt.{w} t := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  obtain ⟨⟨d⟩⟩ := n
  have e : (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : LN.{w} C ⟶ Δ[1]).app (op ⦋d⦌) σ)).toOrderHom =
      OrderHom.const _ 1 := by
    rw [objEquiv_const_app]; rfl
  change ULift.up (contractChain ht σ.down (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : LN.{w} C ⟶ Δ[1]).app (op ⦋d⦌) σ)).toOrderHom) = _
  rw [e]
  refine ULift.ext ((contractChain_one ht _).trans
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ht.hom_ext _ _)))

/-- **The contraction**, a homotopy from the identity to the constant map at `t`. -/
def contractHomotopy : SSet.Homotopy (𝟙 (LN.{w} C)) (stdSimplex.isTerminalObj₀.from _ ≫ ptAt.{w} t) :=
  mkHomotopy (contractHom.{w} ht) (ι₀_contractHom ht) (ι₁_contractHom ht)

include ht in
/-- **The nerve of a category with a terminal object is weakly contractible.** -/
theorem isWeakEquivalence_toPt_of_isTerminal :
    SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (LN.{w} C)) := by
  have hA := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences.{max u₁ v₁ w}
  have hgf : SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (LN.{w} C) ≫ ptAt.{w} t) :=
    isWeakEquivalence_of_homotopy hA (contractHomotopy ht) (SSetW.isWeakEquivalence_id _)
  have hfg : SSetW.IsWeakEquivalence (ptAt.{w} t ≫ stdSimplex.isTerminalObj₀.from (LN.{w} C)) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (ptAt.{w} t ≫ _) (𝟙 _)]
    exact SSetW.isWeakEquivalence_id _
  unfold SSetW.IsWeakEquivalence at hgf hfg ⊢
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hgf hfg
  exact IsWeakHomotopyEquivalence.of_comp_of_comp hgf hfg

/-- **Every `N(J/j)` is weakly contractible.** -/
theorem isWeakEquivalence_overNerve_toPt {J : Type u₁} [Category.{v₁} J] (j : J) :
    SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from ((overNerve.{w} J).obj j)) :=
  isWeakEquivalence_toPt_of_isTerminal.{w} (C := Over j) Over.mkIdTerminal

end HoLim

end StableAdams.EtaleHomotopyType
