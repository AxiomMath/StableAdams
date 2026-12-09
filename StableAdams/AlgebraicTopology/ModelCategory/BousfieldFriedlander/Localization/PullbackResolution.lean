module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.LocalObjectFibration
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `Q`-local pullback resolution

The setting is `PuncturedCellRetraction.QLocalData` (a left and right proper model category with chosen
factorizations, a functor `Q` and `η : 𝟭 ⟶ Q`).

Assume (A4) and (A5). For `f : X ⟶ Y` and *any* old (trivial cofibration, fibration)
factorization `Q X --u--> Z --v--> Q Y` of `Q f`:

* `Z` and `Q Y` are local;
* `v` is an old fibration and a `Q`-fibration, and so is its pullback
  `p : T = Y ×_{QY} Z ⟶ Y` (along `η_Y`);
* the comparison `c : X ⟶ T` is the unique map with `p c = f` and `a c = u η_X`
  (`a : T ⟶ Z` the other projection);
* if the unit square of `f` is old homotopy cartesian, `c` is old weak (replacement
  independence, `PuncturedCellRetraction.isHomotopyCartesian_iff_of_factorization`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- The unit square of `f` commutes. -/
lemma unit_square {X Y : C} (f : X ⟶ Y) : f ≫ D.η.app Y = D.η.app X ≫ D.Q.map f :=
  D.η.naturality f

/-- **The `Q`-local pullback resolution.** -/
theorem q_old_model_pullback_resolution (h4 : D.A4) (h5 : D.A5) {X Y Z : C} (f : X ⟶ Y)
    (u : D.Q.obj X ⟶ Z) (v : Z ⟶ D.Q.obj Y) (hu : trivialCofibrations C u)
    (hv : fibrations C v) (huv : u ≫ v = D.Q.map f) :
    D.IsLocal Z ∧ D.IsLocal (D.Q.obj Y) ∧ fibrations C v ∧ D.FibQ v ∧
    fibrations C (pullback.fst (D.η.app Y) v) ∧ D.FibQ (pullback.fst (D.η.app Y) v) ∧
    ∃ c : X ⟶ pullback (D.η.app Y) v,
      c ≫ pullback.fst _ _ = f ∧ c ≫ pullback.snd _ _ = D.η.app X ≫ u ∧
      (∀ c' : X ⟶ pullback (D.η.app Y) v,
        c' ≫ pullback.fst _ _ = f → c' ≫ pullback.snd _ _ = D.η.app X ≫ u → c' = c) ∧
      (D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) →
        weakEquivalences C c) := by
  -- locality
  have hQY : D.IsLocal (D.Q.obj Y) := (h5 Y).2
  have hZ : D.IsLocal Z := by
    have hnat : u ≫ D.η.app Z = D.η.app (D.Q.obj X) ≫ D.Q.map u := D.η.naturality u
    have h1 : weakEquivalences C (D.η.app (D.Q.obj X) ≫ D.Q.map u) :=
      (weakEquivalences C).comp_mem _ _ (h5 X).2 (h4 u hu.2)
    rw [← hnat] at h1
    exact (weakEquivalences C).of_precomp _ _ hu.2 h1
  -- fibrations
  have hvQ : D.FibQ v := fibQ_of_fibration_of_local D h4 v hv hZ hQY
  have hp : fibrations C (pullback.fst (D.η.app Y) v) :=
    (fibrations C).pullback_fst _ _ hv
  have hpQ : D.FibQ (pullback.fst (D.η.app Y) v) :=
    QLocalData.fibQ_of_isPullback D (IsPullback.of_hasPullback _ _) hvQ
  -- the comparison
  have hw : f ≫ D.η.app Y = (D.η.app X ≫ u) ≫ v := by
    rw [Category.assoc, huv, unit_square]
  refine ⟨hZ, hQY, hv, hvQ, hp, hpQ, pullback.lift f (D.η.app X ≫ u) hw,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, fun c' h1 h2 => ?_, fun hc => ?_⟩
  · exact pullback.hom_ext (h1.trans (pullback.lift_fst _ _ _).symm)
      (h2.trans (pullback.lift_snd _ _ _).symm)
  · have : WeakEquivalence u := (weakEquivalence_iff u).2 hu.2
    have : Fibration v := (fibration_iff v).2 hv
    have := (isHomotopyCartesian_iff_of_factorization D.factTrivCof (D.η.app Y) (D.Q.map f) f
      (D.η.app X) (unit_square D f) u v huv).1 hc
    exact (weakEquivalence_iff _).1 this

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison
