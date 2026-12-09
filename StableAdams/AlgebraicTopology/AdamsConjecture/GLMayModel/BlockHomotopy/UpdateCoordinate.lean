module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ConjugationTransformation
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ConjugateFunctor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Replacing one sphere coordinate of a functor into a rigid section

For a continuous internal functor `R : C → E_J^S(GL)` (`rigidGL`), a coordinate `v` and a continuous
`φ : C₀ → X_v` equivariant along the `v`-th label of `R`:

* **`updFun R v φ`**: the functor with object `R(c)` whose `v`-th sphere coordinate is replaced by `φ(c)`, and the
  labels of `R`;
* `updFun_self`: replacing a coordinate by itself gives `R`;
* `continuous_updOb`: the replacement on objects, `updOb`, is jointly continuous in the object and
  the new coordinate.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.ContArrowFunctor

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {C : ContArrowCat.{0}} {n : ℕ} {J : Fin n → ℕ} {S : Finset (Fin n)}

/-- The object with the `v`-th coordinate replaced. -/
def updOb (p : (∀ t, (rigidFam n J S).X t) × GLPlus n J) (v : Fin n) (z : (rigidFam n J S).X v) :
    (∀ t, (rigidFam n J S).X t) × GLPlus n J :=
  (Function.update p.1 v z, p.2)

theorem continuous_updOb (v : Fin n) :
    Continuous fun q : ((∀ t, (rigidFam n J S).X t) × GLPlus n J) × (rigidFam n J S).X v => updOb q.1 v q.2 :=
  (continuous_pi fun t => by
    by_cases h : t = v
    · subst h
      simp only [Function.update_self]
      exact continuous_snd
    · simp only [Function.update_of_ne h]
      exact (continuous_apply t).comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)

theorem act_updOb (p : (∀ t, (rigidFam n J S).X t) × GLPlus n J) (v : Fin n) (z : (rigidFam n J S).X v)
    (g : (∀ t, (rigidFam n J S).G t) × GLPlus n J) :
    (rigidGL n J S).act (updOb p v z) g = updOb ((rigidGL n J S).act p g) v (((rigidFam n J S).β v).act z (g.1 v)) := by
  refine Prod.ext (funext fun t => ?_) rfl
  by_cases h : t = v
  · subst h
    change ((rigidFam n J S).β t).act (Function.update p.1 t z t) (g.1 t) = Function.update _ t _ t
    simp only [Function.update_self]
  · change ((rigidFam n J S).β t).act (Function.update p.1 v z t) (g.1 t) = Function.update _ v _ t
    simp only [Function.update_of_ne h]
    rfl

/-- **The functor with one coordinate replaced.** -/
def updFun (R : ContArrowFunctor C (rigidGL n J S).actionCat) (v : Fin n) (φ : C.Ob → (rigidFam n J S).X v)
    (hφ : Continuous φ)
    (heq : ∀ f : C.Mor, ((rigidFam n J S).β v).act (φ (C.src f)) ((lab _ (R.morMap f)).1 v) = φ (C.tgt f)) :
    ContArrowFunctor C (rigidGL n J S).actionCat where
  obMap c := updOb (R.obMap c) v (φ c)
  morMap f := show _ × _ from (updOb (R.obMap (C.src f)) v (φ (C.src f)), lab _ (R.morMap f))
  continuous_obMap := (continuous_updOb v).comp (R.continuous_obMap.prodMk hφ)
  continuous_morMap := by
    refine continuous_toActMor _ _ ?_ _ ((continuous_lab _).comp R.continuous_morMap)
    exact (continuous_updOb v).comp ((R.continuous_obMap.comp C.continuous_src).prodMk (hφ.comp C.continuous_src))
  src_morMap _ := rfl
  tgt_morMap f := by
    have hy : (rigidGL n J S).act (R.obMap (C.src f)) (lab _ (R.morMap f)) = R.obMap (C.tgt f) := by
      rw [← R.tgt_morMap f, ← R.src_morMap f]; rfl
    exact (act_updOb (R.obMap (C.src f)) v (φ (C.src f)) (lab _ (R.morMap f))).trans
      (congrArg₂ (fun p z => updOb p v z) hy (heq f))
  morMap_ident c := by
    change (show _ × _ from (updOb (R.obMap (C.src (C.ident c))) v (φ (C.src (C.ident c))),
      lab _ (R.morMap (C.ident c)))) = show _ × _ from (updOb (R.obMap c) v (φ c), 1)
    rw [R.morMap_ident, C.src_ident]
    rfl
  morMap_comp f g h := by
    change (show _ × _ from (updOb (R.obMap (C.src (C.comp f g h))) v (φ (C.src (C.comp f g h))),
      lab _ (R.morMap (C.comp f g h)))) = show _ × _ from (updOb (R.obMap (C.src f)) v (φ (C.src f)),
        lab _ (R.morMap f) * lab _ (R.morMap g))
    rw [R.morMap_comp, C.src_comp]
    rfl

theorem updOb_self (p : (∀ t, (rigidFam n J S).X t) × GLPlus n J) (v : Fin n) : updOb p v (p.1 v) = p :=
  Prod.ext (Function.update_eq_self v p.1) rfl

/-- **Replacing a coordinate by itself.** -/
theorem updFun_self (R : ContArrowFunctor C (rigidGL n J S).actionCat) (v : Fin n) (φ : C.Ob → (rigidFam n J S).X v)
    (hφ : Continuous φ) (heq) (hR : ∀ c, φ c = (R.obMap c).1 v) : updFun R v φ hφ heq = R := by
  refine caf_ext (funext fun c => ?_) (funext fun f => ?_)
  · change updOb (R.obMap c) v (φ c) = R.obMap c
    rw [hR]; exact updOb_self (R.obMap c) v
  · change (show _ × _ from (updOb (R.obMap (C.src f)) v (φ (C.src f)), lab _ (R.morMap f))) = R.morMap f
    rw [hR]
    erw [updOb_self]
    rw [← R.src_morMap f]
    rfl

end StableAdams.SectionedFibrationClassification.FracQ
