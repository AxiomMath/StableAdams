module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial

noncomputable section
set_option autoImplicit false
universe u

namespace StableAdams.RankOneFiberDegree

theorem constantInclusion_base_natural
    {F E B F' E' B' : SSet.{u}}
    (j : F ⟶ E) (p : E ⟶ B) (j' : F' ⟶ E') (p' : E' ⟶ B')
    (aF : F ⟶ F') (aE : E ⟶ E') (aB : B ⟶ B')
    (b : B.obj (Opposite.op ⦋0⦌)) (b' : B'.obj (Opposite.op ⦋0⦌))
    (hz : j ≫ p = SSet.const b) (hz' : j' ≫ p' = SSet.const b')
    (hj : aF ≫ j' = j ≫ aE) (hp : aE ≫ p' = p ≫ aB)
    (x : F.obj (Opposite.op ⦋0⦌)) :
    aB.app (Opposite.op ⦋0⦌) b = b' := by
  have hs : SSet.const b ≫ aB = aF ≫ SSet.const b' := by
    rw [← hz, Category.assoc, ← hp, ← Category.assoc, ← hj, Category.assoc, hz']
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hs (Opposite.op ⦋0⦌)) x
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.const_app_zero] using hx

end StableAdams.RankOneFiberDegree
