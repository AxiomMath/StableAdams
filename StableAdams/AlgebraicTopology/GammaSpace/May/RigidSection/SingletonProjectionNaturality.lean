module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonComparison
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.FixedSmashHom
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singleton projections are natural in maps of fixed-smash data

For a map `φ : FixedSmashHom P Q` of continuous fixed-smash action data:

* `vcoord_pushFwd`, `singleLabel_pushMor`: on forward records `φ` acts by `fV` on singleton points and by `fM` on
  singleton labels;
* `singPush φ I : V_I^P ⋊ M_P^I → V_I^Q ⋊ M_Q^I` (coordinatewise `fV`, `fM`) and its rigid restriction `singPushS`;
* **`fwdProjS_push`**: `fwdProj_Q ∘ φ = singPush φ ∘ fwdProj_P` on every rigid section (strict equality of continuous
  internal functors).
-/

open CategoryTheory CategoryTheory.Limits Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

/-! ### Forward coordinates of pushed records -/

variable {P Q : FixedSmashData.{u}} (φ : FixedSmashHom P Q) {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A}
  {I : NatGrade A a₀}

lemma fV_cast {k k' : ℕ} (e : k = k') (x : P.V k) : (e ▸ φ.fV k x : Q.V k') = φ.fV k' (e ▸ x) := by
  subst e; rfl

lemma vcoord_pushFwd (a : FwdOb P I) (t : {t : A // t ≠ a₀}) : vcoord (pushFwd φ a) t = φ.fV _ (vcoord a t) := by
  rw [vcoord_eq_fwdRec, vcoord_eq_fwdRec, fwdRec_pushFwd]
  exact fV_cast φ _ _

lemma singleLabel_pushMor (f : FwdMor P I) (t : {t : A // t ≠ a₀}) :
    (outCoord (pushMor φ f)).1 t = φ.fM _ ((outCoord f).1 t) :=
  φ.labelAt_morMap _ _ _

/-! ### The singleton push -/

instance instCgSingOb : UCompactlyGeneratedSpace.{u} (singK P I).Ob := (singK P I).cgOb

variable (I) in
/-- `φ` on the singleton action category: `fV` on points, `fM` on labels. -/
def singPush : KArrowFunctor (singK P I) (singK Q I) where
  obMap v := show SOb Q I from fun t => φ.fV _ ((show VI P I from v) t)
  morMap y := show SOb Q I × MI Q I from
    ((show SOb Q I from fun t => φ.fV _ ((show VI P I from (show SOb P I × MI P I from y).1) t)),
      (show MI Q I from fun t => φ.fM _ ((show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from
        (show SOb P I × MI P I from y).2) t)))
  continuous_obMap := continuous_to_sob fun t => (φ.continuous_fV _).comp (continuous_sob_apply t)
  continuous_morMap := by
    have hy : Continuous fun y : (singK P I).Mor => (show SOb P I × MI P I from y) := continuous_kspace_val
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (singK P I).Mor (SOb Q I × MI Q I) _).1 ?_
    exact (continuous_to_sob fun t => (φ.continuous_fV _).comp ((continuous_sob_apply t).comp (continuous_fst.comp hy))).prodMk
      (continuous_toKPi _ fun t => (φ.continuous_fM _).comp ((continuous_kpi_apply t).comp (continuous_snd.comp hy)))
  src_morMap _ := rfl
  tgt_morMap y := funext fun t => (φ.fV_act _ _ _).symm
  morMap_ident v := Prod.ext rfl (funext fun t => map_one (φ.fM _))
  morMap_comp f g h := Prod.ext rfl (funext fun t => map_mul (φ.fM _) _ _)

lemma singPush_mem (S : RigidSubset A a₀) (v : SOb P I) (hv : v ∈ singSet P I S) :
    (singPush φ I).obMap v ∈ singSet Q I S := by
  funext t
  change (if (t : A) ∈ S.carrier then φ.fV _ ((show VI P I from v) t) else Q.pt (I t)) = φ.fV _ ((show VI P I from v) t)
  by_cases h : (t : A) ∈ S.carrier
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ← congrFun hv t]
    change Q.pt (I t) = φ.fV _ (if (t : A) ∈ S.carrier then _ else P.pt (I t))
    rw [ite_eq_right h, φ.fV_pt]

variable [Fintype A]

variable (I) in
/-- The singleton push on a rigid section. -/
def singPushS (S : RigidSubset A a₀) : KArrowFunctor (singRigidK P I S) (singRigidK Q I S) :=
  restrictF (singPush φ I) _ _ _ _ fun v hv => singPush_mem φ S v hv

/-- **The singleton projection is natural in maps of fixed-smash data.** -/
theorem fwdProjS_push (S : RigidSubset A a₀) :
    (pushRigidK φ I S).comp (fwdProjS Q I S) = (fwdProjS P I S).comp (singPushS φ I S) :=
  kfext (fun a => Subtype.ext (funext fun t => vcoord_pushFwd φ a.1 t))
    fun f => Subtype.ext (Prod.ext (funext fun t => vcoord_pushFwd φ f.1.srcOb t)
      (funext fun t => singleLabel_pushMor φ f.1 t))

end StableAdams.ConnectiveComplexKTheory.GammaBar
