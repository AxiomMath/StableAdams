module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
open Topology

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}}
variable {A B : Type} [DecidableEq A] [DecidableEq B] [LinearOrder A] [LinearOrder B]
variable {a₀ : A} {b₀ : B} {I : NatGrade A a₀} {J : NatGrade B b₀}
variable {D : Type u} [TopologicalSpace D] [UCompactlyGeneratedSpace.{u} D]

/-- Inverse singleton comparison on the source fibre, followed by the carried arrow
and the forward comparison at the target. -/
def transportedLabel (S : RigidSubset A a₀) (T : RigidSubset B b₀)
    (h : mu I S = mu J T) (s : EnrOb P I) (f : EnrMor P J) : P.M (mu J T) :=
  mcast h (InvLabT (show FwdOb P I from s) S) *
    ((show FwdMor P J from f).compLabel T * LabT (show FwdOb P J from enrTgt f) T)

theorem continuous_transportedLabel
    (S : RigidSubset A a₀) (T : RigidSubset B b₀) (h : mu I S = mu J T)
    {s : D → EnrOb P I} {f : D → EnrMor P J}
    (hs : Continuous s) (hf : Continuous f) :
    Continuous fun t ↦ transportedLabel S T h (s t) (f t) :=
  continuous_mul_fam _ ((continuous_mcast h).comp ((continuous_InvLabT S).comp hs))
    (continuous_mul_fam _ ((continuous_enrCompLabel T).comp hf)
      (((continuous_LabT T).comp continuous_W).comp (continuous_enrTgt.comp hf)))

theorem transportedLabel_small_target
    (S : RigidSubset A a₀) (T : RigidSubset B b₀) (h : mu I S = mu J T)
    (hT : T.deg ≤ 1) (s : EnrOb P I) (f : EnrMor P J) :
    transportedLabel S T h s f =
      mcast h (InvLabT (show FwdOb P I from s) S) * (show FwdMor P J from f).compLabel T := by
  unfold transportedLabel
  rw [LabT_of_deg_le _ _ hT, mul_one]

end StableAdams.EvenPicardSpectrum.MayRectification
