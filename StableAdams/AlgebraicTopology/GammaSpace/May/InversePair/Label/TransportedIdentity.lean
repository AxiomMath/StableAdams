module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.Transported
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A]
variable {a₀ : A} {I : NatGrade A a₀}

theorem transportedLabel_singletons {B : Type} [DecidableEq B] [LinearOrder B]
    {b₀ : B} {J : NatGrade B b₀} (S : RigidSubset A a₀) (T : RigidSubset B b₀)
    (h : mu I S = mu J T) (hs : S.deg ≤ 1) (ht : T.deg ≤ 1)
    (a : EnrOb P I) (f : EnrMor P J) :
    transportedLabel S T h a f = (show FwdMor P J from f).compLabel T := by
  have hInv := (LabT_mul_InvLabT (show FwdOb P I from a) S).1
  rw [LabT_of_deg_le _ _ hs, one_mul] at hInv
  rw [transportedLabel_small_target _ _ _ ht, hInv, mcast_one, one_mul]

theorem transportedLabel_ident (S : RigidSubset A a₀) (a : EnrOb P I) :
    transportedLabel S S rfl a ((enrK P I).ident a) = 1 := by
  let a' : FwdOb P I := a
  let e : FwdMor P I := (enrK P I).ident a
  have h : e.compLabel S = 1 := P.labelAt_ident _ _
  change InvLabT a' S * (e.compLabel S * LabT a' S) = 1
  rw [h, one_mul]
  exact (LabT_mul_InvLabT a' S).2

end StableAdams.EvenPicardSpectrum.MayRectification
