module

public import StableAdams.CategoryTheory.Sites.Hypercover.AugmentedCechNerve
public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Mixing two maps into a Čech nerve over the base

For an arrow `F : U ⟶ X`, a simplicial object `W` over `X` and two maps
`f g : W ⟶ cechOver F` of simplicial objects over `X`, `CechMapHomotopy.app` is the map
`W_m ⟶ (cechOver F)_m` attached to an `m`-simplex `t : [m] → [1]` of `Δ[1]` whose `k`-th
component is `f_k` where `t k = 0` and `g_k` where `t k = 1` (`CechMapHomotopy.app_π`).
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : Arrow C)
  [HasFiniteProducts (Over F.right)]
  [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]

namespace CechMapHomotopy

/-- The projections of the Čech nerve, typed by its terms. -/
abbrev πc (c : SimplexCategoryᵒᵖ) (k : Fin (c.unop.len + 1)) :
    ((cechOver F).obj c).left ⟶ F.left :=
  WidePullback.π (fun _ : Fin (c.unop.len + 1) => F.hom) k

lemma πc_arrow (c : SimplexCategoryᵒᵖ) (k : Fin (c.unop.len + 1)) :
    πc F c k ≫ F.hom = ((cechOver F).obj c).hom :=
  WidePullback.π_arrow _ k

lemma hom_ext_c {Z : C} (c : SimplexCategoryᵒᵖ) (a b : Z ⟶ ((cechOver F).obj c).left)
    (h : ∀ k, a ≫ πc F c k = b ≫ πc F c k) : a = b := by
  apply WidePullback.hom_ext
  · exact h
  · have h0 := h 0
    change a ≫ WidePullback.base _ = b ≫ WidePullback.base _
    rw [← WidePullback.π_arrow _ 0]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.hom) h0).trans (Category.assoc _ _ _))

lemma map_π {c d : SimplexCategoryᵒᵖ} (φ : c ⟶ d) (k : Fin (d.unop.len + 1)) :
    ((cechOver F).map φ).left ≫ πc F d k = πc F c (φ.unop.toOrderHom k) :=
  WidePullback.lift_π _ _ _ _ _

variable {W : SimplicialObject (Over F.right)} (f g : W ⟶ cechOver F)

/-- The mixed component. -/
def comp (c : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj c) (k : Fin (c.unop.len + 1)) :
    (W.obj c).left ⟶ F.left :=
  if (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 then (f.app c).left ≫ πc F c k
  else (g.app c).left ≫ πc F c k

lemma comp_arrow (c : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj c)
    (k : Fin (c.unop.len + 1)) : comp F f g c t k ≫ F.hom = (W.obj c).hom := by
  unfold comp
  split_ifs
  · rw [Category.assoc, πc_arrow]
    exact Over.w (f.app c)
  · rw [Category.assoc, πc_arrow]
    exact Over.w (g.app c)

/-- The homotopy at a simplex of `Δ[1]`. -/
def app (c : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj c) : W.obj c ⟶ (cechOver F).obj c :=
  Over.homMk (WidePullback.lift (W.obj c).hom (comp F f g c t) (comp_arrow F f g c t))
    (WidePullback.lift_base _ _ _ _)

lemma app_π (c : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{v}).obj c) (k : Fin (c.unop.len + 1)) :
    (app F f g c t).left ≫ πc F c k = comp F f g c t k :=
  WidePullback.lift_π _ _ _ _ _

end CechMapHomotopy

end StableAdams.EtaleHomotopyType
