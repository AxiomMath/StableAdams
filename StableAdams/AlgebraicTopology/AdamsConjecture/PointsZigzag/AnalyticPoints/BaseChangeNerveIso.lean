module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.DiscreteComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.IntegralComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.Cartesian
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The analytic model of the integral rigid nerves is the analytic nerve of the `ℂ`-form

The pullback squares `diagBC_isPullback` (for `bcSN πZ`) identify, in every degree, the rigid nerve
`D_J^S` of the `ℂ`-form `fixedSN = (sphereSN Spec ℂ)` with the base change, along `Spec ℂ ⟶ Spec ℤ`, of the
integral rigid nerve of `PZ = (sphereSN Spec ℤ)`, as objects over `Spec ℂ` (`bcCmp`, an isomorphism), naturally in
the simplicial degree (`bcNerveIso`). Hence the analytic model `E0an` on the integral rigid sections is
the analytic nerve `diag Sing P(·)` of the `ℂ`-form rigid nerves (`E0anRigIso`), the object on which
`oiPtHomeo`, `kiPt` and the realized May/rigid comparisons act.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The base-change comparison of the `ℂ`-form rigid nerve with the base change of the integral one, in degree `s`:
`x ↦ (diagBC x, structure map)`. -/
def bcCmp (s : SimplexCategoryᵒᵖ) :
    (rigN fixedSN J S).obj s ⟶ (Over.pullback piZ).obj ((rigN PZ J S).obj s) :=
  Over.homMk (pullback.lift (diagBC (bcSN πZ) J S s).left ((rigN fixedSN J S).obj s).hom
    (Over.w (diagBC (bcSN πZ) J S s))) (pullback.lift_snd _ _ _)

instance isIso_bcCmp (s : SimplexCategoryᵒᵖ) : IsIso (bcCmp J S s) := by
  have h := diagBC_isPullback (bcSN πZ) (bcSN_isPullback_X πZ) (bcSN_isPullback_G πZ) J S s
  have e : (bcCmp J S s).left = h.isoPullback.hom := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  have : IsIso ((Over.forget _).map (bcCmp J S s)) := by
    change IsIso (bcCmp J S s).left
    rw [e]; infer_instance
  exact isIso_of_reflects_iso _ (Over.forget _)

lemma bcCmp_natural {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) :
    (rigN fixedSN J S).map α ≫ bcCmp J S t = bcCmp J S s ≫ (Over.pullback piZ).map ((rigN PZ J S).map α) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have hn := congrArg CommaMorphism.left (diagBC_natural (bcSN πZ) J S α)
    simp only [Over.comp_left, Over.map_map_left] at hn
    simp only [bcCmp, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst, Over.pullback_map_left,
      pullback.lift_fst_assoc, hn]
  · simp only [bcCmp, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd, Over.pullback_map_left]
    exact Over.w ((rigN fixedSN J S).map α)

/-- **The `ℂ`-form rigid nerve is the base change of the integral rigid nerve**, as simplicial objects over `Spec ℂ`. -/
def bcNerveIso : rigN fixedSN J S ≅ bcC.obj (rigN PZ J S) :=
  NatIso.ofComponents (fun s => asIso (bcCmp J S s)) fun α => bcCmp_natural J S α

/-- **The analytic model of the integral rigid section is the analytic nerve of the `ℂ`-form**:
`E0an(D_J^S) ≅ diag Sing P((D_J^S)_ℂ)`. -/
def E0anRigIso :
    E0an.obj (rigC PZ CT hRT J S) ≅ (singBisimp ⋙ bisimplicialDiag).obj (rigN fixedSN J S) :=
  ((singBisimp ⋙ bisimplicialDiag).mapIso (bcNerveIso J S)).symm

end StableAdams.ArithmeticFractureSquare.PointNerve
