module

public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.FiberContraction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The nerve of a category with a terminal object contracts onto it

For a small category `D` with a terminal object `T`, the natural transformation from the identity to
the constant functor at `T` gives a simplicial contraction `c : N D × Δ[1] → N D`: a simplex
`(x, ε)` (a chain `x` and a flag `ε : [q] → [1]`) goes to the chain equal to `x` where `ε = 0` and to
`T` where `ε = 1`, the crossing arrows being the unique arrows to `T`. It is the identity at time `0`,
constant at `T` at time `1`, and constant on the vertex `T`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe v u

namespace NerveContr

open SSet

variable {D : Type u} [Category.{v} D] {T : D} (hT : IsTerminal T)

include hT in
lemma eq_of_tgt {X Y : D} (e : Y = T) (f g : X ⟶ Y) : f = g := by
  subst e; exact hT.hom_ext f g

/-- The functor `G : D × [1] → D`, `(d, 0) ↦ d`, `(d, 1) ↦ T`, crossing arrows the maps to `T`. -/
noncomputable def G : D × Fin 2 ⥤ D where
  obj p := if p.2 = 0 then p.1 else T
  map {p q} f :=
    if h' : q.2 = 0 then
      eqToHom (ite_eq_left (Fin.le_zero_iff.1 (h' ▸ leOfHom f.2))) ≫ f.1 ≫ eqToHom (ite_eq_left h').symm
    else hT.from _ ≫ eqToHom (ite_eq_right h').symm
  map_id p := by
    by_cases h : p.2 = 0
    · rw [dite_eq_left h]
      simp
    · exact eq_of_tgt hT (ite_eq_right h) _ _
  map_comp {p q r} f g := by
    by_cases h : r.2 = 0
    · have h' : q.2 = 0 := Fin.le_zero_iff.1 (h ▸ leOfHom g.2)
      rw [dite_eq_left h, dite_eq_left h', dite_eq_left h]
      simp
    · exact eq_of_tgt hT (ite_eq_right h) _ _

lemma G_obj (p : D × Fin 2) : (G hT).obj p = if p.2 = 0 then p.1 else T := rfl

lemma G_map_zero {p q : D × Fin 2} (f : p ⟶ q) (hq : q.2 = 0) :
    (G hT).map f = eqToHom (ite_eq_left (Fin.le_zero_iff.1 (hq ▸ leOfHom f.2))) ≫ f.1 ≫ eqToHom (ite_eq_left hq).symm :=
  dite_eq_left hq

/-- The chain `k ↦ x k` if `ε k = 0`, else `T`. -/
noncomputable def cchain {n : ℕ} (x : ComposableArrows D n) (ε : Fin (n + 1) →o Fin 2) : ComposableArrows D n :=
  x.prod' ε.monotone.functor ⋙ G hT

lemma cchain_obj {n : ℕ} (x : ComposableArrows D n) (ε : Fin (n + 1) →o Fin 2) (k : Fin (n + 1)) :
    (cchain hT x ε).obj k = if ε k = 0 then x.obj k else T := rfl

include hT in
/-- Chains with all objects `T` are equal. -/
lemma ext_of_obj_terminal {n : ℕ} (x y : ComposableArrows D n) (hx : ∀ k, x.obj k = T) (hy : ∀ k, y.obj k = T) :
    x = y :=
  CategoryTheory.Functor.ext (fun k => (hx k).trans (hy k).symm) (fun _ k' _ => eq_of_tgt hT (hx k') _ _)

lemma cchain_whisker {n m : ℕ} (x : ComposableArrows D n) (ε : Fin (n + 1) →o Fin 2) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    cchain hT (x.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor) (ε.comp θ.toOrderHom) =
      (cchain hT x ε).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor := rfl

/-- **The contraction** of `N D` onto `T`. -/
noncomputable def contr : nerve D ⊗ Δ[1] ⟶ nerve D where
  app U := ↾fun p => cchain hT (p.1 : ComposableArrows D U.unop.len)
    (stdSimplex.objEquiv (p.2 : (Δ[1] : SSet.{max u v}).obj U)).toOrderHom
  naturality U V θ := by
    ext p
    exact cchain_whisker hT _ _ θ.unop

/-- The vertex `T` of `N D`. -/
abbrev vT : (nerve D) _⦋0⦌ := ComposableArrows.mk₀ T

lemma dv_obj (U : SimplexCategoryᵒᵖ) (k : Fin (U.unop.len + 1)) :
    (BaseContr.dv (vT (T := T)) U : ComposableArrows D U.unop.len).obj k = T := rfl

/-- **`c` is a contraction of `N D` onto `T`.** -/
theorem isContraction : BaseContr.IsContraction (vT (T := T)) (contr hT) where
  zero {U} x ε hε := CategoryTheory.Functor.ext (fun k => ite_eq_left (hε k))
    (fun k k' f => by
      change (G hT).map _ = _
      rw [G_map_zero hT _ (hε k')]
      simp
      rfl)
  fix {U} ε := ext_of_obj_terminal hT _ _ (fun k => by
      change (if _ = _ then _ else T) = T; split_ifs <;> rfl) (dv_obj U)
  one {U} x ε hε := ext_of_obj_terminal hT _ _ (fun k => by
      exact ite_eq_right (fun h => absurd ((hε k).symm.trans h) (by decide))) (dv_obj U)

end NerveContr

end StableAdams.SectionedFibrationClassification
