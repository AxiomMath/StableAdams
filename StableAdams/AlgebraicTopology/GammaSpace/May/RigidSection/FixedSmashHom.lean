module

public import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceFunctoriality
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.KSpaceGradedGammaSpace
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of continuous fixed-smash action data give maps of Γ-spaces with rigid sections

For `φ : FixedSmashHom P Q` (in particular a projection to discrete-object data, or a simplicial operator of a
simplicial family), with no inversion hypothesis:

* `fwdRec_pushFwd`, `compLabel_pushMor`: on forward coordinates `φ` acts by `fV` on subset points and by `fM` on all
  comparison and component labels;
* `continuous_pushFwd`, `continuous_pushMor`: hence `φ` is continuous in the **forward** topology; `pushK φ I` is a
  continuous internal functor `𝓜_I^P(A) → 𝓜_I^Q(A)`, and `pushRigidK φ I S` its restriction to every rigid section
  (`pushFwd_resetFwd`);
* `fiberIso_push`: under `fiberIso` the graded map `gradedMapK φ` is `sdiag(pushK φ I)` on every grading fiber;
* **`rigHomK φ : RigSHom (mayRigSK P) (mayRigSK Q)`**: a morphism of Γ-spaces with rigid sections, natural for all
  inclusions and retractions of the rigid category (`φ_natural`, from the reset compatibility), commuting with the
  embeddings (`φ_emb`) and hence with every lift.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

variable {P Q : FixedSmashData.{u}} (φ : FixedSmashHom P Q) {A : Type} [DecidableEq A] {a₀ : A} {I : NatGrade A a₀}

lemma ptAt_obMap (x : P.Ob) {k : ℕ} (e : Q.grade (φ.obMap x) = k) (e' : P.grade x = k) :
    Q.ptAt (φ.obMap x) e = φ.fV k (P.ptAt x e') := by
  have h := (Q.obEquiv_eq_ptAt (φ.obMap x) e).symm.trans (φ.obEquiv_obMap' x (P.obEquiv_eq_ptAt x e'))
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- **`φ` on forward coordinates**: `fV` on subset points, `fM` on comparison labels. -/
lemma fwdRec_pushFwd (a : FwdOb P I) :
    fwdRec (pushFwd φ a) = (fun T => φ.fV _ ((fwdRec a).1 T), fun p => φ.fM _ ((fwdRec a).2 p)) :=
  Prod.ext (funext fun T => ptAt_obMap φ _ _ _) (funext fun p => φ.labelAt_morMap _ _ (cmp_grade a p))

lemma compLabel_pushMor (f : FwdMor P I) (T : RigidSubset A a₀) :
    (pushMor φ f).compLabel T = φ.fM _ (f.compLabel T) :=
  φ.labelAt_morMap _ _ (f.comp_grade T)

/-- **`φ` is continuous in the forward topology** (objects). -/
theorem continuous_pushFwd : Continuous (pushFwd (I := I) φ) := by
  refine continuous_to_fwdOb ?_
  rw [show (fun a => fwdRec (pushFwd φ a)) = _ from funext (fwdRec_pushFwd φ)]
  exact (continuous_pi fun T => (φ.continuous_fV (mu I T)).comp ((continuous_apply T).comp
    (continuous_fst.comp (continuous_fwdRec (P := P) (I := I))))).prodMk (continuous_pi fun p => (φ.continuous_fM _).comp
      (continuous_cmpLabel p))

/-- **`φ` is continuous in the forward topology** (total arrows). -/
theorem continuous_pushMor : Continuous (pushMor (I := I) φ) := by
  refine continuous_to_fwdMor ?_
  have e : (fun f => arrRec (pushMor (I := I) φ f)) =
      fun f => (pushFwd φ f.srcOb, pushFwd φ f.tgtOb, fun T => φ.fM _ (f.compLabel T)) :=
    funext fun f => Prod.ext rfl (Prod.ext rfl (funext fun T => compLabel_pushMor φ f T))
  rw [e]
  exact ((continuous_pushFwd φ).comp continuous_srcOb).prodMk (((continuous_pushFwd φ).comp continuous_tgtOb).prodMk
    (continuous_pi fun T => (φ.continuous_fM _).comp (continuous_compLabel T)))

variable (I) in
/-- **The pushed forward May functor** `φ : 𝓜_I^P(A) → 𝓜_I^Q(A)`. -/
def pushK : KArrowFunctor (fwdK P I) (fwdK Q I) where
  obMap := pushFwd φ
  morMap := pushMor φ
  continuous_obMap := continuous_pushFwd φ
  continuous_morMap := continuous_pushMor φ
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := Subtype.ext (pushArr_ident φ a.1)
  morMap_comp f g h := Subtype.ext (pushArr_comp φ f.1 g.1 (congrArg Subtype.val h))

variable [Fintype A]

lemma pushFwd_mem (S : RigidSubset A a₀) (a : FwdOb P I) (ha : a ∈ fwdSet P I S) :
    pushFwd φ a ∈ fwdSet Q I S :=
  (pushFwd_resetFwd φ S a).symm.trans (congrArg (pushFwd φ) ha)

variable (I) in
/-- **The pushed functor on a rigid section** `𝓜_I^{P,S}(A) → 𝓜_I^{Q,S}(A)`. -/
def pushRigidK (S : RigidSubset A a₀) : KArrowFunctor (fwdRigidK P I S) (fwdRigidK Q I S) :=
  restrictF (pushK φ I) _ _ _ _ fun a ha => pushFwd_mem φ S a ha

/-! ### The morphism of Γ-spaces with rigid sections -/

/-- **On grading fibers the graded map is the pushed forward May functor.** -/
theorem fiberIso_push {n : ℕ} (J : Vec n) :
    (gradedMapK φ).fiberMap n J ≫ (fiberIso Q J).hom = (fiberIso P J).hom ≫ sdiag.map (pushK φ (toNG J)).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((fwdK Q (toNG J)).internalNerve.obj K) K).injective
  ext w
  exact KArrowCat.coords_injective (A := fwdK Q (toNG J)) _ (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem fiberIso_inv_push {n : ℕ} (J : Vec n) :
    (fiberIso P J).inv ≫ (gradedMapK φ).fiberMap n J = sdiag.map (pushK φ (toNG J)).nerveMap ≫ (fiberIso Q J).inv := by
  refine (Iso.eq_comp_inv (fiberIso Q J)).2 ?_
  rw [Category.assoc, fiberIso_push]
  exact Iso.inv_hom_id_assoc (fiberIso P J) _

/-- **A map of continuous fixed-smash action data is a morphism of Γ-spaces with rigid sections.** -/
def rigHomK : RigSHom (mayRigSK P) (mayRigSK Q) where
  base := gradedMapK φ
  φ n J S := sdiag.map (pushRigidK φ (toNG J) S).nerveMap
  φ_emb n J S := by
    have H : sdiag.map (pushRigidK φ (toNG J) S).nerveMap ≫ sdiag.map (inclFwd Q (toNG J) S).nerveMap =
        sdiag.map (inclFwd P (toNG J) S).nerveMap ≫ sdiag.map (pushK φ (toNG J)).nerveMap :=
      sdiag_comp_eq _ _ _ _ (kfext (fun a => rfl) fun f => rfl)
    change _ ≫ (rigidEmb Q (toNG J) S ≫ (fiberIso Q J).inv) = (rigidEmb P (toNG J) S ≫ (fiberIso P J).inv) ≫ _
    rw [Category.assoc, fiberIso_inv_push]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIso Q J).inv) H).trans (Category.assoc _ _ _))
  φ_natural n J S T g := sdiag_comp_eq _ _ _ _ (kfext (fun a => Subtype.ext (pushFwd_resetFwd φ _ a.1))
    fun f => Subtype.ext (pushMor_resetMor φ _ f.1))

theorem rigHomK_base : (rigHomK φ).base = gradedMapK φ := rfl

end StableAdams.ConnectiveComplexKTheory.MayGamma
