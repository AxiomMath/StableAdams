module



public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.LiftingFunction

/-!
# The identity fibration `B → B`

The identity map `ContinuousMap.id B` carries the lifting function `idLifting B` whose lift of a
lifting problem `(b, γ)` (with `γ 0 = b`) is the path `γ` itself.  Its fibres are singletons
(`fiberId_subsingleton`), and the lift of a constant path is constant.  The skeletal filtration of
`Sing B` is the Serre filtration of this fibration.
-/

@[expose] public section

open scoped ContinuousMap

namespace StableAdams.EtaleHomotopyType.OddSphere.Fibration

universe u

variable (B : Type u) [TopologicalSpace B]

/-- The lifting function of the identity map: the lift of `(b, γ)` is the path `γ`. -/
def idLifting : LiftingFunction (ContinuousMap.id B) where
  lift := ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩
  lift_zero q := q.2
  proj_lift _ _ := rfl

variable {B}

@[simp] theorem idLifting_lift_apply (q : mapPath (ContinuousMap.id B)) (t : unitInterval) :
    (idLifting B).lift q t = q.1.2 t := rfl

/-- The fibre of the identity map over `b` has exactly one point. -/
instance fiberId_subsingleton (b : B) : Subsingleton (fiber (ContinuousMap.id B) b) :=
  ⟨fun e e' => Subtype.ext (e.2.trans e'.2.symm)⟩

/-- The point of the fibre of the identity map over `b`. -/
def fiberIdPoint (b : B) : fiber (ContinuousMap.id B) b := ⟨b, rfl⟩

instance fiberId_unique (b : B) : Unique (fiber (ContinuousMap.id B) b) where
  default := fiberIdPoint b
  uniq e := Subsingleton.elim e _

/-- The lift of a constant path for the identity fibration is constant. -/
theorem idLifting_lift_const (b : B) :
    (idLifting B).lift ⟨(b, ContinuousMap.const unitInterval b), rfl⟩ =
      ContinuousMap.const unitInterval b :=
  rfl

end StableAdams.EtaleHomotopyType.OddSphere.Fibration
