module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of a category of elements is the discrete bar

A chain in the element category is
determined by its base chain and its first coefficient: for any small `I` and `G : I ⥤ Type w`,
`elToBar G : N(∫ G) ⟶ 𝖻(I, G)` (chain ↦ (base chain, first coefficient)) is an isomorphism
(`isIso_elToBar`). This generalizes `SkeletalCoendPresentation.SpecialCommaU.elToB` (index `Δᵒᵖ`) to any index.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.ElBar

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

variable {I : Type w} [SmallCategory I] (G : I ⥤ Type w)

/-- **`N(∫ G) ⟶ 𝖻(I, G)`**: a chain of elements goes to its base chain and first element. -/
def elToBar : nerve G.Elements ⟶ real (discrete G) where
  app _ := TypeCat.ofHom fun c => ⟨c ⋙ Functor.Elements.π G, (c.obj 0).2⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change (⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Functor.Elements.π G,
        (c.obj (θ.unop.toOrderHom 0)).2⟩ :
          Σ τ : ComposableArrows I n'.unop.len, G.obj (τ.obj 0)) =
      ⟨(SimplexCategory.toCat.map θ.unop).toFunctor ⋙ c ⋙ Functor.Elements.π G,
        G.map (c.map (homOfLE (Fin.zero_le _))).1 (c.obj 0).2⟩
    exact Sigma.ext rfl (heq_of_eq (c.map (homOfLE (Fin.zero_le _))).2.symm)

/-- The inverse chain of elements. -/
def barToElChain {n : ℕ} (τ : ComposableArrows I n) (x : G.obj (τ.obj 0)) :
    ComposableArrows G.Elements n where
  obj k := G.elementsMk (τ.obj k) (G.map (τ.map (homOfLE (Fin.zero_le k))) x)
  map {k l} h := ⟨τ.map h, by
    change G.map (τ.map h) (G.map (τ.map (homOfLE (Fin.zero_le k))) x) =
      G.map (τ.map (homOfLE (Fin.zero_le l))) x
    rw [← Functor.map_comp_apply, ← τ.map_comp]
    rfl⟩
  map_id k := Functor.Elements.hom_ext (τ.map_id k)
  map_comp f g := Functor.Elements.hom_ext (τ.map_comp f g)

instance isIso_elToBar : IsIso (elToBar G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (elToBar G) fun n => ?_
  rw [isIso_iff_bijective]
  refine Function.bijective_iff_has_inverse.2
    ⟨fun x => barToElChain G x.1 x.2, fun c => ?_, fun x => ?_⟩
  · refine SignedWordHammockDiagram.ThmA.functor_ext_of_faithful (Functor.Elements.π G) (fun k => ?_) rfl
    exact congrArg (G.elementsMk _) (c.map (homOfLE (Fin.zero_le k))).2
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change G.map (x.1.map (homOfLE (Fin.zero_le 0))) x.2 = x.2
    rw [show homOfLE (Fin.zero_le (0 : Fin (n.unop.len + 1))) = 𝟙 _ from Subsingleton.elim _ _,
      x.1.map_id]
    rw [CategoryTheory.Functor.map_id]; rfl

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.ElBar
