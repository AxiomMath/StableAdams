module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ForwardRigidSection
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward rigid maps are the Graded coordinate resets

For a rigid arrow `f : S ⟶ T` with support `U`, the forward rigid map `rigMap f` (the reset `r_U`) corresponds,
under `nerveIso`, to the Graded coordinate reset `resetMayF S U` followed by `resetMayF U T`:

* `rInter_of_le`: `r_T r_U = r_U` for `U ⊆ T`;
* `frToRMOb_rigMap`, `frToRMMor_rigMap`: the records agree (`resetMayF_obMap_val`, `resetMayF_morMap_val`,
  `resetFwd_resetFwd`, `resetMor_resetMor`);
* **`nerveIso_rigMap`**: `N(rigMap f) ≫ nerveIso T = nerveIso S ≫ N(resetMayF S U ≫ resetMayF U T)`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : PointedLabels P) {n : ℕ} (I : JJ n → ℕ)
  (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))
  (hWY : IsWeakHausdorff (YP P n I)) (hWM : IsWeakHausdorff (MP P n I))

theorem rInter_of_le {U T : RigidSubset (Fin (n + 1)) 0} (h : U.carrier ⊆ T.carrier) : rInter T U = U :=
  RigidSubset.ext (Finset.inter_eq_right.2 h)

/-- The Graded functor of a rigid arrow: reset to the support, then to the target. -/
abbrev resetMayG {S T : RigidSubset (Fin (n + 1)) 0} (f : S ⟶ T) : ContArrowFunctor (RM P I S) (RM P I T) :=
  (resetMayF P I hV hpt hWY hWM S (suppRS f)).comp (resetMayF P I hV hpt hWY hWM (suppRS f) T)

theorem frToRMOb_rigMap {S T : RigidSubset (Fin (n + 1)) 0} (f : S ⟶ T) (a : (FR hC hpt I S).Ob) :
    frToRMOb hC hpt I T ((rigMap (toFixedSmash hC hpt) (extGrade I) f).obMap a) =
      (resetMayG hpt I hV hWY hWM f).obMap (frToRMOb hC hpt I S a) := by
  have h1 := resetMayF_obMap_val hC hpt I hV hWY hWM (suppRS f) (show rigidSet P n I S from frToRMOb hC hpt I S a)
  have e1 : fwdOf hC hpt I (show rigidSet P n I (suppRS f) from
      (resetMayF P I hV hpt hWY hWM S (suppRS f)).obMap (frToRMOb hC hpt I S a)) =
      resetFwd (suppRS f) a.1 := Subtype.ext h1
  have h2 := resetMayF_obMap_val hC hpt I hV hWY hWM T (show rigidSet P n I (suppRS f) from
    (resetMayF P I hV hpt hWY hWM S (suppRS f)).obMap (frToRMOb hC hpt I S a))
  have h3 := (h2.trans (congrArg (fun b => (resetFwd T b).1) e1)).trans
    ((congrArg Subtype.val (resetFwd_resetFwd T (suppRS f) a.1)).trans
      (congrArg (fun R => (resetFwd R a.1).1) (rInter_of_le f.le_tgt)))
  exact Subtype.ext h3.symm

theorem frToRMMor_rigMap {S T : RigidSubset (Fin (n + 1)) 0} (f : S ⟶ T) (g : (FR hC hpt I S).Mor) :
    frToRMMor hC hpt I T ((rigMap (toFixedSmash hC hpt) (extGrade I) f).morMap g) =
      (resetMayG hpt I hV hWY hWM f).morMap (frToRMMor hC hpt I S g) := by
  have h1 := resetMayF_morMap_val hC hpt I hV hWY hWM (suppRS f)
    (show subMor (mayCat P n) (rigidSet P n I S) from frToRMMor hC hpt I S g)
  have e1 : fwdMorOf hC hpt I (show subMor (mayCat P n) (rigidSet P n I (suppRS f)) from
      (resetMayF P I hV hpt hWY hWM S (suppRS f)).morMap (frToRMMor hC hpt I S g)) =
      resetMor (suppRS f) g.1 := Subtype.ext h1
  have h2 := resetMayF_morMap_val hC hpt I hV hWY hWM T (show subMor (mayCat P n) (rigidSet P n I (suppRS f)) from
    (resetMayF P I hV hpt hWY hWM S (suppRS f)).morMap (frToRMMor hC hpt I S g))
  have h3 := (h2.trans (congrArg (fun b => (resetMor T b).1) e1)).trans
    ((congrArg Subtype.val (resetMor_resetMor T (suppRS f) g.1)).trans
      (congrArg (fun R => (resetMor R g.1).1) (rInter_of_le f.le_tgt)))
  exact Subtype.ext h3.symm

/-- **The forward rigid map is the Graded coordinate reset, on internal nerves.** -/
theorem nerveIso_rigMap {S T : RigidSubset (Fin (n + 1)) 0} (f : S ⟶ T) :
    (rigMap (toFixedSmash hC hpt) (extGrade I) f).nerveMap ≫ (nerveIso hC hpt I hV T).hom =
      (nerveIso hC hpt I hV S).hom ≫ (resetMayG hpt I hV hWY hWM f).nerveMap := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun F => ?_)
  exact ContArrowCat.coords_injective (A := RM P I T) _ (Prod.ext
    (funext fun i => frToRMOb_rigMap hC hpt I hV hWY hWM f _)
    (funext fun i => frToRMMor_rigMap hC hpt I hV hWY hWM f _))

end StableAdams.ArithmeticFractureSquare.Coherent
