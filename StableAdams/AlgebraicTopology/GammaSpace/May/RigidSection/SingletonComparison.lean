module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.SingletonProjection
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Nerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singleton comparison on every rigid section, and the rigid forgetful comparison

For continuous fixed-smash action data `P`, a finite linearly ordered pointed set `A`, a grade `I` and a pointed subset
`S` (no inversion on the forward topology):

* `singReset S`, `singSet S`, **`singRigidK P I S`**: the singleton rigid category `𝒞_I^S` — the full subcategory of
  `V_I ⋊ M^I` on the points whose coordinates outside `S` are basepoints (all monoid labels retained); its object and
  arrow spaces are continuous retracts, hence compactly generated;
* `vcoord_mem`, `fwdSec_mem`: the singleton projection and the ordered-tensor section preserve rigidity
  (`vcoord_resetFwd`, `hcoord_congr`, `cmpLabel_resetFwd`; the reset keeps every comparison label);
* `fwdProjS`, `fwdSecS`, `fwdGammaS`: their restrictions to `𝓜_I^S(A)` and `𝒞_I^S`, with `fwdSecS ≫ fwdProjS = 1`
  and the forward comparison transformation restricted (`isWeak_fwdProjS`);
* the inverse-pair rigid section `rigidK P I S`: `WS`, `enrSecS`, `enrProjS = WS ≫ fwdProjS`,
  `enrGammaS` (`isWeak_enrProjS`);
* **`isWeak_WS`**: the forgetful `W : 𝓜_I^{±,S}(A) → 𝓜_I^S(A)` is a Kan–Quillen weak equivalence after the singular
  nerve, at every `(A, I, S)` — in particular at the zero section `S = {a₀}` and at full support.
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {I : NatGrade A a₀}

/-! ### The singleton rigid category -/

/-- Basepoints at the singletons outside `S`. -/
def singReset (S : RigidSubset A a₀) (v : SOb P I) : SOb P I :=
  show VI P I from fun t => if (t : A) ∈ S.carrier then (show VI P I from v) t else P.pt (I t)

lemma continuous_singReset (S : RigidSubset A a₀) : Continuous (singReset (P := P) (I := I) S) := by
  refine continuous_to_sob (X := SOb P I) fun t => ?_
  by_cases h : (t : A) ∈ S.carrier
  · simp only [singReset, ite_eq_left h]; exact continuous_sob_apply t
  · simp only [singReset, ite_eq_right h]; exact continuous_const

lemma singReset_idem (S : RigidSubset A a₀) (v : SOb P I) : singReset S (singReset S v) = singReset S v := by
  funext t
  by_cases h : (t : A) ∈ S.carrier
  · simp only [singReset, ite_eq_left h]
  · simp only [singReset, ite_eq_right h]

lemma singReset_act (S : RigidSubset A a₀) (v : SOb P I) (g : MI P I) :
    singReset S ((singAction P I).act v g) = (singAction P I).act (singReset S v) g := by
  funext t
  change (if (t : A) ∈ S.carrier then P.act _ ((show VI P I from v) t) ((show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from g) t)
      else P.pt (I t)) =
    P.act _ (if (t : A) ∈ S.carrier then (show VI P I from v) t else P.pt (I t))
      ((show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from g) t)
  by_cases h : (t : A) ∈ S.carrier
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, P.act_pt]

instance : UCompactlyGeneratedSpace.{u} (singK P I).Mor := (singK P I).cgMor

variable (P I) in
/-- The rigid singleton points. -/
def singSet (S : RigidSubset A a₀) : Set (singK P I).Ob := {v | singReset S v = v}

/-- The reset as a retraction onto the rigid singleton points. -/
def singRetr (S : RigidSubset A a₀) : C(SOb P I, singSet P I S) :=
  ⟨fun v => ⟨singReset S v, singReset_idem S v⟩, (continuous_singReset S).subtype_mk _⟩

theorem cg_singSet (S : RigidSubset A a₀) : UCompactlyGeneratedSpace.{u} (singSet P I S) := by
  have hq : IsQuotientMap (singRetr (P := P) (I := I) S) :=
    IsQuotientMap.of_inverse continuous_subtype_val (singRetr S).continuous fun v => Subtype.ext v.2
  exact uCompactlyGeneratedSpace_of_coinduced (singRetr S).continuous hq.eq_coinduced

/-- The reset on arrows `(v, g) ↦ (r_S v, g)`. -/
def singMorReset (S : RigidSubset A a₀) (y : (singK P I).Mor) : (singK P I).Mor :=
  show SOb P I × MI P I from (singReset S (show SOb P I × MI P I from y).1, (show SOb P I × MI P I from y).2)

lemma continuous_singMorReset (S : RigidSubset A a₀) : Continuous (singMorReset (P := P) (I := I) S) := by
  have hy : Continuous fun y : (singK P I).Mor => (show SOb P I × MI P I from y) := continuous_kspace_val
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (singK P I).Mor (SOb P I × MI P I) _).1
    (((continuous_singReset S).comp (continuous_fst.comp hy)).prodMk (continuous_snd.comp hy))

/-- The reset as a retraction onto the both-endpoint rigid arrows. -/
def singMorRetr (S : RigidSubset A a₀) : C((singK P I).Mor, subMorK (singK P I) (singSet P I S)) :=
  ⟨fun y => ⟨singMorReset S y, singReset_idem S _, by
      change singReset S ((singAction P I).act (singReset S _) _) = (singAction P I).act (singReset S _) _
      rw [← singReset_act, singReset_idem]⟩,
    (continuous_singMorReset S).subtype_mk _⟩

theorem cg_singMorSet (S : RigidSubset A a₀) :
    UCompactlyGeneratedSpace.{u} (subMorK (singK P I) (singSet P I S)) := by
  have hq : IsQuotientMap (singMorRetr (P := P) (I := I) S) :=
    IsQuotientMap.of_inverse continuous_subtype_val (singMorRetr S).continuous fun y => Subtype.ext (by
      show @Eq (SOb P I × MI P I) (singReset S (show SOb P I × MI P I from y.1).1, (show SOb P I × MI P I from y.1).2)
        (show SOb P I × MI P I from y.1)
      exact Prod.ext y.2.1 rfl)
  exact uCompactlyGeneratedSpace_of_coinduced (singMorRetr S).continuous hq.eq_coinduced

variable (P I) in
/-- **The singleton rigid category `𝒞_I^S`**: singleton points outside `S` are basepoints; all labels kept. -/
def singRigidK (S : RigidSubset A a₀) : KArrowCat.{u} :=
  fullSubSp (singK P I) (singSet P I S) (cg_singSet S) (cg_singMorSet S)

/-! ### Rigidity of the projection and the section -/

lemma vcoord_mem (S : RigidSubset A a₀) (a : FwdOb P I) (ha : a ∈ fwdSet P I S) :
    (fwdProj P I).obMap a ∈ singSet P I S :=
  funext fun t => (vcoord_resetFwd S a t).symm.trans (congrFun (congrArg vcoord ha) t)

lemma fwdSec_mem (S : RigidSubset A a₀) (v : SOb P I) (hv : v ∈ singSet P I S) :
    (fwdSec P I).obMap v ∈ fwdSet P I S := by
  refine eq_of_coords (funext fun t => ?_) (hcoord_congr (cmpLabel_resetFwd S _))
  refine (vcoord_resetFwd S _ t).trans ?_
  change (if (t : A) ∈ S.carrier then vcoord ((fwdSec P I).obMap v) t else P.pt (I t)) =
    vcoord ((fwdSec P I).obMap v) t
  rw [vcoord_fwdSec]
  exact congrFun hv t

/-! ### The forward rigid comparison -/

variable (P I) in
/-- The singleton projection of the forward rigid section. -/
def fwdProjS (S : RigidSubset A a₀) : KArrowFunctor (fwdRigidK P I S) (singRigidK P I S) :=
  restrictF (fwdProj P I) _ _ _ _ fun a ha => vcoord_mem S a ha

variable (P I) in
/-- The ordered-tensor section of the forward rigid section. -/
def fwdSecS (S : RigidSubset A a₀) : KArrowFunctor (singRigidK P I S) (fwdRigidK P I S) :=
  restrictF (fwdSec P I) _ _ _ _ fun v hv => fwdSec_mem S v hv

theorem fwdSecS_fwdProjS (S : RigidSubset A a₀) : (fwdSecS P I S).comp (fwdProjS P I S) = KArrowFunctor.id _ :=
  functor_ext (funext fun v => Subtype.ext (congrArg (fun F => KArrowFunctor.obMap F v.1) fwdSec_fwdProj))
    (funext fun y => Subtype.ext (congrArg (fun F => KArrowFunctor.morMap F y.1) fwdSec_fwdProj))

variable (P I) in
/-- **The forward comparison transformation on a rigid section** (same records, same forward labels). -/
def fwdGammaS (S : RigidSubset A a₀) :
    KArrowFunctor.ContNatTrans (KArrowFunctor.id (fwdRigidK P I S)) ((fwdProjS P I S).comp (fwdSecS P I S)) where
  app a := ⟨(fwdGamma P I).app a.1, by rw [(fwdGamma P I).src_app]; exact a.2,
    by rw [(fwdGamma P I).tgt_app]; exact fwdSec_mem S _ (vcoord_mem S a.1 a.2)⟩
  continuous_app := (continuous_gammaFwd.comp continuous_subtype_val).subtype_mk _
  src_app a := Subtype.ext (srcOb_gammaFwd a.1)
  tgt_app a := Subtype.ext (tgtOb_gammaFwd a.1)
  naturality f := Subtype.ext ((fwdGamma P I).naturality f.1)

theorem isWeak_fwdProjS (S : RigidSubset A a₀) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fwdProjS P I S).singNerveMap ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fwdSecS P I S).singNerveMap :=
  weak_of_retraction _ _ (fwdSecS_fwdProjS S) (fwdGammaS P I S)

/-! ### The inverse-pair rigid comparison -/

variable (P I) in
/-- **The rigid forgetful functor** `W : 𝓜_I^{±,S}(A) → 𝓜_I^S(A)`. -/
def WS (S : RigidSubset A a₀) : KArrowFunctor (rigidK P I S) (fwdRigidK P I S) :=
  restrictF (WFunctor P I) _ _ _ _ fun _ ha => ha

variable (P I) in
/-- The singleton projection of the inverse-pair rigid section. -/
def enrProjS (S : RigidSubset A a₀) : KArrowFunctor (rigidK P I S) (singRigidK P I S) := (WS P I S).comp (fwdProjS P I S)

variable (P I) in
/-- The section of the inverse-pair rigid section. -/
def enrSecS (S : RigidSubset A a₀) : KArrowFunctor (singRigidK P I S) (rigidK P I S) :=
  restrictF (enrSec P I) _ _ _ _ fun v hv => fwdSec_mem S v hv

theorem enrSecS_enrProjS (S : RigidSubset A a₀) : (enrSecS P I S).comp (enrProjS P I S) = KArrowFunctor.id _ :=
  functor_ext (funext fun v => Subtype.ext (congrArg (fun F => KArrowFunctor.obMap F v.1) fwdSec_fwdProj))
    (funext fun y => Subtype.ext (congrArg (fun F => KArrowFunctor.morMap F y.1) fwdSec_fwdProj))

variable (P I) in
/-- The comparison transformation on the inverse-pair rigid section (inverse-pair topology). -/
def enrGammaS (S : RigidSubset A a₀) :
    KArrowFunctor.ContNatTrans (KArrowFunctor.id (rigidK P I S)) ((enrProjS P I S).comp (enrSecS P I S)) where
  app a := ⟨(enrGamma P I).app a.1, by rw [(enrGamma P I).src_app]; exact a.2,
    by rw [(enrGamma P I).tgt_app]; exact fwdSec_mem S _ (vcoord_mem S (show FwdOb P I from a.1) a.2)⟩
  continuous_app := (continuous_gammaEnr.comp continuous_subtype_val).subtype_mk _
  src_app a := Subtype.ext (srcOb_gammaFwd (show FwdOb P I from a.1))
  tgt_app a := Subtype.ext (tgtOb_gammaFwd (show FwdOb P I from a.1))
  naturality f := Subtype.ext ((fwdGamma P I).naturality (show FwdMor P I from f.1))

theorem isWeak_enrProjS (S : RigidSubset A a₀) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (enrProjS P I S).singNerveMap ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (enrSecS P I S).singNerveMap :=
  weak_of_retraction _ _ (enrSecS_enrProjS S) (enrGammaS P I S)

/-- **The rigid forgetful comparison is weak at every `(A, I, S)`** (two out of three, `P_forward W = P_±`). -/
theorem isWeak_WS (S : RigidSubset A a₀) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (WS P I S).singNerveMap := by
  have h : (WS P I S).singNerveMap ≫ (fwdProjS P I S).singNerveMap = (enrProjS P I S).singNerveMap :=
    (KArrowFunctor.singNerveMap_comp _ _).symm
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (isWeak_fwdProjS S).1 (h ▸ (isWeak_enrProjS S).1)

end StableAdams.ConnectiveComplexKTheory.MayGamma
