module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comma-category cofinality of ordinary simplicial bars

For the bar `𝖡(I, F)` and
its diagonal `𝖻(I, F)` (`StrictSequentialSpectrumModel.RoofConv.Bar`):

* `barReindex u F : 𝖡(A, F u) ⟶ 𝖡(I, F)`: the actual map induced by `u : A ⥤ I`
  (`(a₀ → ⋯ → a_n, x) ↦ (u a₀ → ⋯ → u a_n, x)`);
* `bar_cofinal`: if every comma nerve `N(i ↓ u)` (`StructuredArrow i u`) is weakly contractible,
  then `𝖻(A, F u) ⟶ 𝖻(I, F)` is a weak equivalence, for every `F : I ⥤ sSet`.

Proof: in each inner degree `m` the map is the discrete bar map of `G = F(-)_m`, which is
isomorphic to the nerve of `(u ⋙ G).Elements ⥤ G.Elements` (`ThmA.elToBar`); its comma categories
are equivalent to the comma categories of `u` (`commaEquiv`), so Theorem A applies
(`ThmA.theoremA`); then bisimplicial diagonal invariance.  Empty categories are included (if `I` is
empty there is nothing to check; the hypothesis forces `A` to be empty only through the stated
contractibility).
-/

open CategoryTheory Limits Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {I A : Type w} [SmallCategory I] [SmallCategory A]

/-- **The actual map `𝖡(A, F u) ⟶ 𝖡(I, F)`** induced by `u : A ⥤ I`. -/
def barReindex (u : A ⥤ I) (F : I ⥤ SSet.{w}) : bar (u ⋙ F) ⟶ bar F where
  app n :=
    { app := fun _ => TypeCat.ofHom fun x => ⟨x.1 ⋙ u, x.2⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The comma categories of the induced functor on categories of elements are those of `u`. -/
def commaEquiv (u : A ⥤ I) (G : I ⥤ Type w) (i : I) (x : G.obj i) :
    StructuredArrow i u ≌ StructuredArrow (G.elementsMk i x) (Functor.Elements.precomp u G) where
  functor :=
    { obj X := StructuredArrow.mk (Y := (u ⋙ G).elementsMk X.right (G.map X.hom x))
        (⟨X.hom, rfl⟩ : G.elementsMk i x ⟶ G.elementsMk (u.obj X.right) (G.map X.hom x))
      map {X X'} g := StructuredArrow.homMk ⟨g.right, by
          change G.map (u.map g.right) (G.map X.hom x) = G.map X'.hom x
          rw [← Functor.map_comp_apply, StructuredArrow.w g]⟩
        (Functor.Elements.hom_ext (StructuredArrow.w g))
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  inverse :=
    { obj Y := StructuredArrow.mk (Y := Y.right.1) Y.hom.1
      map {Y Y'} g := StructuredArrow.homMk g.right.1 (congrArg Functor.Elements.Hom.hom (StructuredArrow.w g))
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  unitIso := NatIso.ofComponents (fun X => StructuredArrow.isoMk (Iso.refl _)
      (by rw [Iso.refl_hom, u.map_id, Category.comp_id]; rfl))
    (fun g => by ext; simp)
  counitIso := NatIso.ofComponents (fun Y => StructuredArrow.isoMk
      (Functor.Elements.isoMk (Iso.refl _) (by
        change G.map (u.map (𝟙 _)) (G.map Y.hom.1 x) = Y.right.2
        exact (congrArg (fun f => G.map f (G.map Y.hom.1 x)) (u.map_id _)).trans
          ((Functor.map_id_apply G _ _).trans Y.hom.2)))
      (by
        apply Functor.Elements.hom_ext
        change Y.hom.1 ≫ u.map (𝟙 _) = Y.hom.1
        rw [u.map_id]; exact Category.comp_id _))
    (fun g => by apply StructuredArrow.hom_ext; apply Functor.Elements.hom_ext; simp)
  functor_unitIso_comp X := by
    apply StructuredArrow.hom_ext; apply Functor.Elements.hom_ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

/-- The discrete bar map of `u` is weak when the comma nerves of `u` are weakly contractible. -/
theorem barDReindex_weak (u : A ⥤ I) (G : I ⥤ Type w)
    (hu : ∀ i, WContr (nerve (StructuredArrow i u))) :
    SSetW.IsWeakEquivalence (barDReindex u G) := by
  have hA : SSetW.IsWeakEquivalence (nerveMap (Functor.Elements.precomp u G)) :=
    theoremA _ fun y => wcontr_of_equivalence (commaEquiv u G y.1 y.2).symm (hu y.1)
  have e : barDReindex u G = inv (elToBar (u ⋙ G)) ≫
      nerveMap (Functor.Elements.precomp u G) ≫ elToBar G := by
    rw [IsIso.eq_inv_comp, elToBar_reindex]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hA.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- **Comma-category cofinality of the bar**: if `N(i ↓ u)` is weakly contractible for every `i`,
the actual map `𝖻(A, F u) ⟶ 𝖻(I, F)` is a weak equivalence, for every `F : I ⥤ sSet`. -/
theorem bar_cofinal (u : A ⥤ I) (F : I ⥤ SSet.{w})
    (hu : ∀ i, SSetW.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (nerve (StructuredArrow i u)))) :
    SSetW.IsWeakEquivalence (diag.map (barReindex u F)) :=
  Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun m =>
    barDReindex_weak u (F ⋙ (evaluation _ _).obj m) hu

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof
