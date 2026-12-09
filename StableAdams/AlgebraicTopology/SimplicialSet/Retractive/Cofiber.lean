module

public import StableAdams.AlgebraicTopology.HomotopyLimit.RetractiveBar.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.ArithmeticFractureSquare.RetBar
noncomputable section
set_option maxHeartbeats 1600000
namespace StableAdams.RetractiveCofiber.RetractiveSpanBar
variable {B : SSet.{0}} {L E : Ret B} (i : L ⟶ E)

def strictPushout : Ret B where
  E := pushout i.f L.p
  s := pushout.inr _ _
  p := pushout.desc E.p (𝟙 _) (i.hp.trans (Category.comp_id _).symm)
  sp := pushout.inr_desc _ _ _

def strictLeft : E ⟶ strictPushout i where
  f := pushout.inl _ _
  hs := by
    change E.s ≫ pushout.inl i.f L.p = pushout.inr i.f L.p
    rw [← i.hs, Category.assoc, pushout.condition, ← Category.assoc, L.sp, Category.id_comp]
  hp := pushout.inl_desc _ _ _

def strictBase : retB (B := B) ⟶ strictPushout i where
  f := pushout.inr _ _
  hs := Category.id_comp _
  hp := pushout.inr_desc _ _ _

end StableAdams.RetractiveCofiber.RetractiveSpanBar
