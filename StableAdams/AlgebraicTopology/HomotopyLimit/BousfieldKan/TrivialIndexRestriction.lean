module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TrivialIndex
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Restriction
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Restriction between trivial index categories, after evaluation
-/

universe w v₁ u₁

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {J : Type u₁} [Category.{v₁} J] [Unique J] [Quiver.IsThin J] (F : J ⥤ SSet.{w})

variable {J' : Type u₁} [Category.{v₁} J'] [Unique J'] [Quiver.IsThin J']

/-- Evaluation after restriction along a functor between trivial index categories. -/
lemma evalH_restrict (G : J' ⥤ J) :
    holimRestrict G F ≫ evalH (G ⋙ F) =
      evalH F ≫ SSet.uliftFunctor.map (F.map (uMap (G.obj default))) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
  let η' : cyl.{w} (J := J) n.unop ⟶ lift F := η
  have h := ConcreteCategory.congr_hom
    (congrArg (fun φ => NatTrans.app φ n) (η'.naturality (uMap (G.obj default)))) (gen default n)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  change ((η'.app (G.obj default)).app n)
      (((restrictNerve.{w} G).app default ▷ SSet.stdSimplex.obj n.unop).app n (gen default n)) =
    (SSet.uliftFunctor.map (F.map (uMap (G.obj default)))).app n ((η'.app default).app n
      (gen default n))
  have harg : ((restrictNerve.{w} G).app default ▷ SSet.stdSimplex.obj n.unop).app n
      (gen default n) = (((cyl.{w} (J := J) n.unop).map (uMap (G.obj default))).app n)
        (gen default n) :=
    Prod.ext ((subsingleton_overNerve_obj.{w} (G.obj default) n).elim _ _) rfl
  rw [harg, h]
  rfl

end HoLim

end StableAdams.EtaleHomotopyType
