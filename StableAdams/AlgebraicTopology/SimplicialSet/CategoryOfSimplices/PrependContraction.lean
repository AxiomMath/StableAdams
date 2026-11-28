module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem nerve_weakly_contractible_of_prepend {C : Type u} [SmallCategory C]
    (seed : C) (P : C ⥤ C) (tail : P ⟶ 𝟭 C) (head : P ⟶ (Functor.const C).obj seed) :
    WContr (nerve C) := by
  have hP := (nerveMap_weak_iff_of_natTrans tail).mpr (SSetW.isWeakEquivalence_id (nerve C))
  have hConst := nerveMap_weak_of_natTrans head hP
  let g : SSet.stdSimplex.obj ⦋0⦌ ⟶ nerve C := SSet.const (RelativeCategoryHammocks.DeltaComma.termVertex seed)
  have hComp : nerveMap ((Functor.const C).obj seed) = toPt (nerve C) ≫ g := by
    ext U z
    exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; change 𝟙 seed = 𝟙 seed ≫ 𝟙 seed ≫ 𝟙 seed; simp)
  have hOther : SSetW.IsWeakEquivalence (g ≫ toPt (nerve C)) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ toPt (nerve C)) (𝟙 _)]
    exact SSetW.isWeakEquivalence_id _
  rw [hComp] at hConst
  change IsWeakHomotopyEquivalence (SSet.toTop.map _).hom at hConst hOther ⊢
  rw [Functor.map_comp, TopCat.hom_comp] at hConst hOther
  exact IsWeakHomotopyEquivalence.of_comp_of_comp hConst hOther

end StableAdams.EvenPicardSpectrum.MayRectification
