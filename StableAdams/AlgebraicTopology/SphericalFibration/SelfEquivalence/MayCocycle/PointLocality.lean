module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.PointCocycle
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.PrincipalizationUnitCorrection
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.MaySectionCocycle

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] [LinearOrder A]
  {a₀ : A} (I : NatGrade A a₀)

theorem Wpt_congr_on
    (v w : ∀ t : {t : A // t ≠ a₀}, P.V (I t)) :
    ∀ (l : List {t : A // t ≠ a₀}), (∀ t ∈ l, v t = w t) →
      Wpt v l = Wpt w l
  | [], _ => rfl
  | t :: l, he => by
    change P.tV _ _ (v t) (Wpt v l) = P.tV _ _ (w t) (Wpt w l)
    rw [he t List.mem_cons_self, Wpt_congr_on v w l
      (fun s hs ↦ he s (List.mem_cons_of_mem t hs))]

theorem PtF_congr_on (v w : ∀ t : {t : A // t ≠ a₀}, P.V (I t))
    (h : HigherUnits P a₀ I) (S : RigidSubset A a₀)
    (he : ∀ t ∈ ordList S, v t = w t) :
    PtF (v, h) S = PtF (w, h) S := by
  have hv := Wpt_congr_on P I v w (ordList S) he
  unfold PtF
  split_ifs <;> rw [hv]

theorem pointA_singleton {X Y : GrPt} (d : X ⟶ Y)
    (v : ∀ t : {t : Fin (X.n + 1) // t ≠ 0}, P.V (X.I t))
    (h : HigherUnits P 0 X.I) (s : {s : Fin (Y.n + 1) // s ≠ 0}) :
    pointA P d v h s =
      ((mu_pb d.1 0 d.2.2 (single s)).trans (mu_single' s)) ▸
        PtF (v, h) (pullback d.1 0 (single s)) := by
  change vcoord (reindexOb' d.1 0 d.2.2
    (show FwdOb P X.I from fromSp (show ObSp P X.I from (v, h)))) s = _
  rw [vcoord_reindex, toSp_fromSp]

end StableAdams.MaySectionCocycle
