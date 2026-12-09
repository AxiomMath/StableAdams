module

public import StableAdams.CategoryTheory.Sites.Hypercover.CechNerveMapHomotopy
public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.TruncatedHomotopy
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Any two truncated maps into a truncated Čech nerve are truncated-homotopic

For an arrow `F : U ⟶ X`, an `n`-truncated
simplicial object `V` over `X` and two maps `f g : V ⟶ tr_n (cechOver F)`, there is a truncated
homotopy from `f` to `g` (`cechOverTrunc_homotopy`), given componentwise by `f_k` where `t k = 0`
and `g_k` where `t k = 1`.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : Arrow C)
  [HasFiniteProducts (Over F.right)]
  [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]

namespace CechMapHomotopyTrunc

open CechMapHomotopy

variable {n : ℕ} {V : SimplicialObject.Truncated (Over F.right) n}
  (f g : V ⟶ (SimplicialObject.truncation n).obj (cechOver F))

/-- The inclusion of truncated indices. -/
abbrev ι (c : (SimplexCategory.Truncated n)ᵒᵖ) : SimplexCategoryᵒᵖ :=
  (SimplexCategory.Truncated.inclusion n).op.obj c

/-- The projections of the truncated Čech nerve, typed by its terms. -/
abbrev πt (c : (SimplexCategory.Truncated n)ᵒᵖ) (k : Fin ((ι c).unop.len + 1)) :
    (((SimplicialObject.truncation n).obj (cechOver F)).obj c).left ⟶ F.left :=
  πc F (ι c) k

lemma πt_arrow (c : (SimplexCategory.Truncated n)ᵒᵖ) (k : Fin ((ι c).unop.len + 1)) :
    πt F c k ≫ F.hom = (((SimplicialObject.truncation n).obj (cechOver F)).obj c).hom :=
  πc_arrow F (ι c) k

lemma hom_ext_t {Z : C} (c : (SimplexCategory.Truncated n)ᵒᵖ)
    (a b : Z ⟶ (((SimplicialObject.truncation n).obj (cechOver F)).obj c).left)
    (h : ∀ k, a ≫ πt F c k = b ≫ πt F c k) : a = b :=
  hom_ext_c F (ι c) a b h

lemma map_πt {c d : (SimplexCategory.Truncated n)ᵒᵖ} (φ : c ⟶ d) (k : Fin ((ι d).unop.len + 1)) :
    (((SimplicialObject.truncation n).obj (cechOver F)).map φ).left ≫ πt F d k =
      πt F c (((SimplexCategory.Truncated.inclusion n).op.map φ).unop.toOrderHom k) :=
  map_π F _ k

lemma nat_π' (h : V ⟶ (SimplicialObject.truncation n).obj (cechOver F))
    {c d : (SimplexCategory.Truncated n)ᵒᵖ} (φ : c ⟶ d) (k : Fin ((ι d).unop.len + 1)) :
    (V.map φ).left ≫ (h.app d).left ≫ πt F d k =
      (h.app c).left ≫ πt F c (((SimplexCategory.Truncated.inclusion n).op.map φ).unop.toOrderHom k) := by
  rw [← Category.assoc, ← Over.comp_left, h.naturality, Over.comp_left, Category.assoc, map_πt]

/-- The mixed component. -/
def comp (c : (SimplexCategory.Truncated n)ᵒᵖ) (t : (trΔ1.{v} n).obj c)
    (k : Fin ((ι c).unop.len + 1)) : (V.obj c).left ⟶ F.left :=
  if (SSet.stdSimplex.objEquiv t).toOrderHom k = 0 then (f.app c).left ≫ πt F c k
  else (g.app c).left ≫ πt F c k

lemma comp_arrow (c : (SimplexCategory.Truncated n)ᵒᵖ) (t : (trΔ1.{v} n).obj c)
    (k : Fin ((ι c).unop.len + 1)) : comp F f g c t k ≫ F.hom = (V.obj c).hom := by
  unfold comp
  split_ifs
  · rw [Category.assoc, πt_arrow]
    exact Over.w (f.app c)
  · rw [Category.assoc, πt_arrow]
    exact Over.w (g.app c)

/-- The homotopy at a simplex of the truncated `Δ[1]`. -/
def app (c : (SimplexCategory.Truncated n)ᵒᵖ) (t : (trΔ1.{v} n).obj c) :
    V.obj c ⟶ ((SimplicialObject.truncation n).obj (cechOver F)).obj c :=
  Over.homMk (WidePullback.lift (V.obj c).hom (comp F f g c t) (comp_arrow F f g c t))
    (WidePullback.lift_base _ _ _ _)

lemma app_π (c : (SimplexCategory.Truncated n)ᵒᵖ) (t : (trΔ1.{v} n).obj c)
    (k : Fin ((ι c).unop.len + 1)) :
    (app F f g c t).left ≫ πt F c k = comp F f g c t k :=
  WidePullback.lift_π _ _ _ _ _

/-- The truncated homotopy family. -/
def homObj : Functor.HomObj V ((SimplicialObject.truncation n).obj (cechOver F)) (trΔ1.{v} n) where
  app := app F f g
  naturality {c d} φ t := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    refine hom_ext_t F d _ _ fun k => ?_
    rw [Category.assoc, app_π, Category.assoc, map_πt, app_π]
    unfold comp
    have ht : (SSet.stdSimplex.objEquiv ((trΔ1.{v} n).map φ t)).toOrderHom k =
        (SSet.stdSimplex.objEquiv t).toOrderHom
          (((SimplexCategory.Truncated.inclusion n).op.map φ).unop.toOrderHom k) := rfl
    rw [ht]
    split_ifs
    · exact nat_π' F f φ k
    · exact nat_π' F g φ k

end CechMapHomotopyTrunc

open CechMapHomotopyTrunc in
/-- **Any two truncated maps into a truncated Čech nerve over the base are truncated-homotopic.** -/
def cechOverTrunc_homotopy {n : ℕ} {V : SimplicialObject.Truncated (Over F.right) n}
    (f g : V ⟶ (SimplicialObject.truncation n).obj (cechOver F)) : TPHomotopy f g where
  H := homObj F f g
  h₀ c := by
    apply Over.OverMorphism.ext
    refine hom_ext_t F c _ _ fun k => ?_
    refine (CechMapHomotopyTrunc.app_π F f g c _ k).trans ?_
    unfold CechMapHomotopyTrunc.comp
    have h0 : (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 0 (ι c))).toOrderHom k = 0 := rfl
    rw [ite_eq_left h0]
  h₁ c := by
    apply Over.OverMorphism.ext
    refine hom_ext_t F c _ _ fun k => ?_
    refine (CechMapHomotopyTrunc.app_π F f g c _ k).trans ?_
    unfold CechMapHomotopyTrunc.comp
    have h1 : (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 1 (ι c))).toOrderHom k = 1 := rfl
    rw [ite_eq_right (by rw [h1]; decide)]

end StableAdams.EtaleHomotopyType
