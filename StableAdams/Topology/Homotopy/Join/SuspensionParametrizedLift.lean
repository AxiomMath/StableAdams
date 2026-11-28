module

public import StableAdams.Topology.Homotopy.Join.Suspension
public import Mathlib.Topology.CompactOpen

@[expose] public section

/-!
# Jointly continuous lifts through the suspension quotient
-/

noncomputable section

namespace Suspension

variable {X P Z : Type} [TopologicalSpace X]
variable [TopologicalSpace P] [LocallyCompactSpace P]
variable [TopologicalSpace Z]

/-- A continuous family of suspension lifts, with the parameter preceding
the suspension point. -/
def liftParam (g : C(P × (unitInterval × X), Z))
    (h : ∀ p : P, ∀ a b : unitInterval × X,
      Rel X a b → g (p, a) = g (p, b)) :
    C(P × Suspension X, Z) := by
  let out : P × Suspension X → Z := fun q =>
    Quot.lift (fun a => g (q.1, a)) (h q.1) q.2
  have hout : Continuous out := by
    have hq : Topology.IsQuotientMap
        (fun a : unitInterval × X => (Quot.mk (Rel X) a : Suspension X)) :=
      isQuotientMap_quot_mk
    apply hq.continuous_lift_prod_right
    exact g.continuous
  exact ⟨out, hout⟩

@[simp] theorem liftParam_mk (g : C(P × (unitInterval × X), Z))
    (h : ∀ p : P, ∀ a b : unitInterval × X,
      Rel X a b → g (p, a) = g (p, b))
    (p : P) (t : unitInterval) (x : X) :
    liftParam g h (p, mk t x) = g (p, (t, x)) := rfl

end Suspension
