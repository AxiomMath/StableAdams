module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SingletonGL
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.KSpaceGradedGammaSpace
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Arbitrary finite pointed maps on the singleton presentation

For continuous fixed-smash action data `P`, a pointed map `f : 𝐧 → 𝐦`, a grade `I` and a rigid support `S`:

* `phiS P f I S = J_S ≫ F_f ≫ P_{f_I S}`: the forward reindex `F_f = reindexFwdK` (into the actual grade `push f I`
  and the actual rigid image `imageRS f I S`) transported to the singleton presentation through the ordered-tensor
  section `J = fwdSecS` and the projection `P = fwdProjS`;
* `phiS_ob`: on points `phiS f` is the ordered tensor over each fibre of `f`
  (`Wpt v (ordList (f⁻¹ u))`; an empty fibre gives the unit `pt 0`);
* `phiBarGL`: `phiS` for the general linear data, transported to the action-bar categories `barG`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
  StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

variable (P : FixedSmashData.{0}) {n m : ℕ} (f : StableAdams.GammaSpaceHomotopyTheory.FinPt.of n ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of m) (I : Vec n) (S : RS n)

/-- **The transported pointed map** `J_S ≫ F_f ≫ P` on singleton presentations. -/
def phiS : KArrowFunctor (singRigidK P (MayGamma.toNG I) S)
    (singRigidK P (MayGamma.toNG (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I)) (imageRS f I S)) :=
  (fwdSecS P (MayGamma.toNG I) S).comp
    ((reindexFwdK P (MayGamma.toNG I) f.toFun 0 S).comp
      (fwdProjS P (MayGamma.toNG (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I)) (imageRS f I S)))

theorem lift_eq : (mayRigSK P).lift f I S = (reindexFwdK P (MayGamma.toNG I) f.toFun 0 S).singNerveMap := rfl

/-! ### The ordered-fibre tensor formulas -/

section Formulas

variable {P : FixedSmashData.{0}} {A B : Type} [DecidableEq A] [LinearOrder A] [Fintype A] [DecidableEq B]
  [LinearOrder B] [Fintype B] {a₀ : A} {b₀ : B} {J : NatGrade A a₀}

/-- **Points of a reindexed section record**: the ordered tensor of the singleton points over the fibre. -/
lemma vcoord_reindex_sec (d : A → B) (hd : d a₀ = b₀) (v : SOb P J) (u : {t : B // t ≠ b₀}) :
    (⟨_, vcoord (reindexOb' d b₀ rfl ((fwdSec P J).obMap v)) u⟩ : Σ k, P.V k) =
      ⟨_, Wpt (show VI P J from v) (ordList (pullback (a₀ := a₀) d b₀ (single u)))⟩ := by
  rw [vcoord_sigma]
  change P.obEquiv (((fwdSec P J).obMap v).1.ob (pullback d b₀ (single u))) = _
  rw [P.obEquiv_eq_ptAt _ (((fwdSec P J).obMap v).2 _)]
  change (⟨_, (fwdRec ((fwdSec P J).obMap v)).1 (pullback d b₀ (single u))⟩ : Σ k, P.V k) = _
  refine (congrArg (fun z => (⟨mu J (pullback (a₀ := a₀) d b₀ (single u)), z⟩ : Σ k, P.V k))
    (fwdRec_fst_eq ((fwdSec P J).obMap v) _)).trans ?_
  refine (congrArg (fun c => (⟨mu J (pullback (a₀ := a₀) d b₀ (single u)), PtF c _⟩ : Σ k, P.V k))
    (toSp_fwdSec v)).trans ?_
  unfold PtF
  split_ifs with h
  · change (⟨_, P.act _ _ (1 : P.M _)⟩ : Σ k, P.V k) = _
    rw [P.act_one, sig_cast]
    rfl
  · rw [sig_cast]
    rfl

end Formulas

/-- **`phiS f` on points**: the `u`-th singleton point is the ordered tensor over the fibre `f⁻¹(u)`
(the unit `pt 0` on an empty fibre). -/
theorem phiS_ob (v : (singRigidK P (MayGamma.toNG I) S).Ob) (u : {t : Fin (m + 1) // t ≠ 0}) :
    (⟨_, (show VI P (MayGamma.toNG (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I)) from ((phiS P f I S).obMap v).1) u⟩ :
        Σ k, P.V k) =
      ⟨_, Wpt (show VI P (MayGamma.toNG I) from v.1) (ordList (pullback (a₀ := (0 : Fin (n + 1))) f.toFun 0 (single u)))⟩ :=
  vcoord_reindex_sec f.toFun f.2 v.1 u

/-! ### The action-bar presentations -/

/-- **The pointed map `f` on the action-bar factor categories** (general linear). -/
def phiBarGL : KArrowFunctor (barG I S) (barG (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I) (imageRS f I S)) :=
  (psiG' I S).comp ((phiS PGL f I S).comp (psiG (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push f I) (imageRS f I S)))

end StableAdams.ConnectiveComplexKTheory.GammaBar
