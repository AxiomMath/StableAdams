module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SingletonNormalizer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general-linear zero-section factor category at one point

For a one-point grade `I : Vec 1` with rank `k = Iv I 0` (including `k = 0`), the zero-section
factor space has the unique point `zX I` (`zX_unique`), and `toPtGL`, `fromPtGL` compare the
action-bar zero-section factor category `B(∏_{Fin 1} {∞}, ∏_{Fin 1} GL_k)` with the singular-bar
category `barCat GL_k` (unique index, `MulEquiv.piUnique`); `isIso_toPtGL`: the singular nerve map
of `toPtGL` is an isomorphism.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

variable (I : Vec 1)

lemma not_mem_Sv_zero (t : Fin 1) : t ∉ Sv (zeroRS 1) := fun h =>
  Fin.succ_ne_zero t (Finset.mem_singleton.1 ((mem_Sv (zeroRS 1) t).1 h))

/-- The unique point of the zero-section factor space. -/
def zX : ∀ t, (rigidFam 1 (Iv I) (Sv (zeroRS 1))).X t := fun t => ⟨sphBase _, sphBase_mem _ _⟩

lemma zX_unique (x : ∀ t, (rigidFam 1 (Iv I) (Sv (zeroRS 1))).X t) : x = zX I :=
  funext fun t => Subtype.ext (mem_sphSet_false (decide_eq_false (not_mem_Sv_zero t)) (x t).2)

/-! ### General linear -/

/-- `B(∏ {∞}, ∏ GL_k) → B_sing GL_k`. -/
abbrev toPtGL : ContArrowFunctor (rigidFam 1 (Iv I) (Sv (zeroRS 1))).piβ.actionCat (barCat (MatrixUnits (Iv I 0))) :=
  actHomFunctor _ (pointAction _) (fun _ => PUnit.unit) continuous_const
    (MulEquiv.piUnique fun t : Fin 1 => MatrixUnits (Iv I t)).toMonoidHom (continuous_apply _) (fun _ _ => rfl)

/-- `B_sing GL_k → B(∏ {∞}, ∏ GL_k)`. -/
abbrev fromPtGL : ContArrowFunctor (barCat (MatrixUnits (Iv I 0))) (rigidFam 1 (Iv I) (Sv (zeroRS 1))).piβ.actionCat :=
  actHomFunctor (pointAction _) _ (fun _ => zX I) continuous_const
    (MulEquiv.piUnique fun t : Fin 1 => MatrixUnits (Iv I t)).symm.toMonoidHom
    (Homeomorph.piUnique fun t : Fin 1 => MatrixUnits (Iv I t)).symm.continuous (fun _ _ => (zX_unique I _).symm)

theorem isIso_toPtGL : IsIso (toPtGL I).singNerveMap :=
  ⟨⟨(fromPtGL I).singNerveMap,
    actBar_ext _ _ (fun _ _ _ => (zX_unique I _).trans (zX_unique I _).symm)
      (fun _ _ _ => funext fun _ => (MulEquiv.piUnique _).symm_apply_apply _),
    actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => funext fun _ => (MulEquiv.piUnique _).apply_symm_apply _)⟩⟩

end StableAdams.ConnectiveComplexKTheory.GammaBar
