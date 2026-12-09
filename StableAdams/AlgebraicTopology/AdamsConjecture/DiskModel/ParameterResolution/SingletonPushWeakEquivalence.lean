module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonProjectionNaturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singleton pushes of coordinatewise homotopy equivalences are weak

For a map `φ : FixedSmashHom P Q` of continuous fixed-smash action data whose point maps are homotopy equivalences
`e k : P.V k ≃ₕ Q.V k` (no equivariant inverse) and whose label maps are homeomorphisms `ψ k`:

* `miHomeo`, `sobHE`: the induced homeomorphism of singleton labels and homotopy equivalence of singleton points;
* **`singLevelHE`**, `singLevelHE_apply`: every nerve level of the singleton action category is
  `X ×_k Gⁿ` (`KRightAction.levelHomeomorph`), and the level map of the singleton push is the homotopy
  equivalence `sobHE × miHomeoⁿ`;
* **`isWeak_singPush_of_he`**: the full singleton push is weak;
* `singResetF`: the reset `r_S` as a continuous internal functor onto the rigid singleton category, a retraction of
  the inclusion (`singResetF_incl`), natural for `φ` (`singResetF_push`);
* **`isWeak_singPushS_of_full`**: weak equivalences pass to every rigid section (retract argument,
  `IsWeakHomotopyEquivalence.of_retract`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.GammaBar
open scoped Simplicial ContinuousMap

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P Q : FixedSmashData.{0}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {J : NatGrade A a₀}

/-- The homeomorphism of singleton labels induced by label homeomorphisms. -/
def miHomeo (ψ : ∀ k, P.M k ≃ₜ Q.M k) : MI P J ≃ₜ MI Q J where
  toFun g := show MI Q J from fun t => ψ _ ((show ∀ t : {t : A // t ≠ a₀}, P.M (J t) from g) t)
  invFun g := show MI P J from fun t => (ψ _).symm ((show ∀ t : {t : A // t ≠ a₀}, Q.M (J t) from g) t)
  left_inv g := funext fun _ => (ψ _).symm_apply_apply _
  right_inv g := funext fun _ => (ψ _).apply_symm_apply _
  continuous_toFun := continuous_toKPi _ fun t => (ψ _).continuous.comp (continuous_kpi_apply t)
  continuous_invFun := continuous_toKPi _ fun t => (ψ _).symm.continuous.comp (continuous_kpi_apply t)

/-- The homotopy equivalence of singleton points induced by pointwise homotopy equivalences. -/
def sobHE (e : ∀ k, P.V k ≃ₕ Q.V k) : ContinuousMap.HomotopyEquiv (SOb P J) (SOb Q J) :=
  StableAdams.ArithmeticFractureSquare.DiskSphere.kHomotopyEquiv
    (ContinuousMap.HomotopyEquiv.piCongrRight fun t : {t : A // t ≠ a₀} => e (J t))

/-- **The level homotopy equivalence of the singleton action nerves.** -/
def singLevelHE (e : ∀ k, P.V k ≃ₕ Q.V k) (ψ : ∀ k, P.M k ≃ₜ Q.M k) (n : ℕ) :
    ContinuousMap.HomotopyEquiv ((singK P J).Level n) ((singK Q J).Level n) :=
  ((singAction P J).levelHomeomorph n).toHomotopyEquiv.trans
    ((StableAdams.ArithmeticFractureSquare.DiskSphere.kHomotopyEquiv ((sobHE (J := J) e).prodCongr
      (ContinuousMap.HomotopyEquiv.piCongrRight fun _ : Fin n => (miHomeo (J := J) ψ).toHomotopyEquiv))).trans
      ((singAction Q J).levelHomeomorph n).symm.toHomotopyEquiv)

theorem singLevelHE_apply (φ : FixedSmashHom P Q) (e : ∀ k, P.V k ≃ₕ Q.V k) (he : ∀ k x, e k x = φ.fV k x)
    (ψ : ∀ k, P.M k ≃ₜ Q.M k) (hψ : ∀ k g, ψ k g = φ.fM k g) (n : ℕ) :
    ⇑(singLevelHE (J := J) e ψ n).toFun = (singPush φ J).levelMap n := by
  funext F
  apply ((singAction Q J).levelHomeomorph n).injective
  refine (((singAction Q J).levelHomeomorph n).apply_symm_apply _).trans ?_
  exact Prod.ext (funext fun _ => he _ _) (funext fun _ => funext fun _ => hψ _ _)

/-- **The full singleton push of coordinatewise homotopy equivalences is weak.** -/
theorem isWeak_singPush_of_he (φ : FixedSmashHom P Q) (e : ∀ k, P.V k ≃ₕ Q.V k) (he : ∀ k x, e k x = φ.fV k x)
    (ψ : ∀ k, P.M k ≃ₜ Q.M k) (hψ : ∀ k g, ψ k g = φ.fM k g) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singPush φ J).singNerveMap := by
  have hrw : (singPush φ J).singNerveMap =
      StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (Functor.whiskerRight (singPush φ J).nerveMap TopCat.toSSet) := rfl
  rw [hrw]
  refine StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ fun m => ?_
  induction m using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ p =>
  refine StableAdams.ConnectiveComplexKTheory.isWeakEquivalence_toSSet_map _ ?_
  have h := StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (singLevelHE (J := J) e ψ p)
  have hfun : (singLevelHE (J := J) e ψ p).toFun = ((singPush φ J).nerveMap.app (op ⦋p⦌)).hom :=
    ContinuousMap.ext fun x => congrFun (singLevelHE_apply φ e he ψ hψ p) x
  rw [hfun] at h
  exact h

/-! ### Rigid sections as retracts -/

/-- **The reset onto the rigid singleton category**, a continuous internal functor. -/
def singResetF (S : RigidSubset A a₀) : KArrowFunctor (singK P J) (singRigidK P J S) where
  obMap v := singRetr S v
  morMap y := singMorRetr S y
  continuous_obMap := (singRetr S).continuous
  continuous_morMap := (singMorRetr S).continuous
  src_morMap _ := rfl
  tgt_morMap y := Subtype.ext (singReset_act S _ _).symm
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The inclusion of the rigid singleton category. -/
abbrev singInclF (S : RigidSubset A a₀) : KArrowFunctor (singRigidK P J S) (singK P J) :=
  inclF (A := singK P J) (singSet P J S) (cg_singSet S) (cg_singMorSet S)

theorem singResetF_incl (S : RigidSubset A a₀) :
    (singInclF (P := P) (J := J) S).comp (singResetF S) = KArrowFunctor.id _ :=
  kfext (fun a => Subtype.ext a.2) fun f => Subtype.ext (by
    show @Eq (SOb P J × MI P J) (singReset S (show SOb P J × MI P J from f.1).1, (show SOb P J × MI P J from f.1).2)
      (show SOb P J × MI P J from f.1)
    exact Prod.ext f.2.1 rfl)

theorem singInclF_push (φ : FixedSmashHom P Q) (S : RigidSubset A a₀) :
    (singInclF (P := P) (J := J) S).comp (singPush φ J) = (singPushS φ J S).comp (singInclF S) :=
  kfext (fun _ => rfl) fun _ => rfl

lemma singReset_push (φ : FixedSmashHom P Q) (S : RigidSubset A a₀) (v : SOb P J) :
    singReset S ((singPush φ J).obMap v) = (singPush φ J).obMap (singReset S v) := by
  funext t
  change (if (t : A) ∈ S.carrier then φ.fV _ ((show VI P J from v) t) else Q.pt (J t)) =
    φ.fV _ (if (t : A) ∈ S.carrier then (show VI P J from v) t else P.pt (J t))
  by_cases h : (t : A) ∈ S.carrier
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, φ.fV_pt]

theorem singResetF_push (φ : FixedSmashHom P Q) (S : RigidSubset A a₀) :
    (singResetF (J := J) S).comp (singPushS φ J S) = (singPush φ J).comp (singResetF S) :=
  kfext (fun v => Subtype.ext (singReset_push φ S v).symm)
    fun y => Subtype.ext (Prod.ext (singReset_push φ S _).symm rfl)

/-- **Weak equivalences of full singleton pushes pass to every rigid section** (retract argument). -/
theorem isWeak_singPushS_of_full (φ : FixedSmashHom P Q) (S : RigidSubset A a₀)
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singPush φ J).singNerveMap) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singPushS φ J S).singNerveMap := by
  have e1 : (singInclF (P := P) (J := J) S).singNerveMap ≫ (singPush φ J).singNerveMap =
      (singPushS φ J S).singNerveMap ≫ (singInclF S).singNerveMap := by
    rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp, singInclF_push]
  have e2 : (singResetF (P := P) (J := J) S).singNerveMap ≫ (singPushS φ J S).singNerveMap =
      (singPush φ J).singNerveMap ≫ (singResetF S).singNerveMap := by
    rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp, singResetF_push]
  have e3 : (singInclF (P := P) (J := J) S).singNerveMap ≫ (singResetF S).singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, singResetF_incl, KArrowFunctor.singNerveMap_id]
  have e4 : (singInclF (P := Q) (J := J) S).singNerveMap ≫ (singResetF S).singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, singResetF_incl, KArrowFunctor.singNerveMap_id]
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence at h ⊢
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_retract (SSet.toTop.map (singInclF S).singNerveMap).hom
    (SSet.toTop.map (singInclF S).singNerveMap).hom (SSet.toTop.map (singResetF S).singNerveMap).hom
    (SSet.toTop.map (singResetF S).singNerveMap).hom (StableAdams.GammaSpaceHomotopyTheory.SSetW.toTop_apply_of_comp_eq e1)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.toTop_apply_of_comp_eq e2) (StableAdams.GammaSpaceHomotopyTheory.SSetW.toTop_apply_of_comp_eq_id e3)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.toTop_apply_of_comp_eq_id e4) h

end StableAdams.ArithmeticFractureSquare.Coherent
