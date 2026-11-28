module

public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.Span
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.WeakEquivalenceGluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
noncomputable section
universe u
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Attach both faces of the cylinder to the same vertex space. -/
def endpointAttach (f : C(X,X)) : C(endSet X,X) :=
  (⟨Sum.elim id id,continuous_id.sumElim continuous_id⟩ : C(X ⊕ X,X)).comp (gAtt (ContinuousMap.id X) f)

private def fromTorus (f : C(X,X)) : C(Torus f, Pushout (endpointAttach f)) :=
  desc f (Pushout.inX _) ((Pushout.inB _).comp ContinuousMap.prodSwap)
    (fun x => by
      change Pushout.inB _ (x,0) = Pushout.inX _ x
      simpa [endpointAttach,gAtt] using Pushout.inB_eq_inX (f := endpointAttach f) ⟨(x,0),⟨trivial,Or.inl rfl⟩⟩)
    (fun x => by
      change Pushout.inB _ (x,1) = Pushout.inX _ (f x)
      have h := Pushout.inB_eq_inX (f := endpointAttach f) ⟨(x,1),⟨trivial,Or.inr rfl⟩⟩
      simpa [endpointAttach,gAtt] using h)

private def toTorus (f : C(X,X)) : C(Pushout (endpointAttach f), Torus f) := by
  let F := (cylinder f).comp ContinuousMap.prodSwap
  have h (p : endSet X) : F p.1 = vertex f (endpointAttach f p) := by
    obtain ⟨⟨x,t⟩,_,ht⟩ := p
    rcases ht with h | h
    · change t = 0 at h
      subst t
      simp [F,endpointAttach,gAtt]
    · change t = 1 at h
      subst t
      simp [F,endpointAttach,gAtt]
  exact ⟨Pushout.desc F (vertex f) h, Pushout.continuous_of F.continuous (vertex f).continuous⟩

def endpointPushoutHomeo (f : C(X,X)) : Torus f ≃ₜ Pushout (endpointAttach f) where
  toFun := fromTorus f
  invFun := toTorus f
  continuous_toFun := (fromTorus f).continuous
  continuous_invFun := (toTorus f).continuous
  left_inv z := by induction z using Quot.ind with | mk z => cases z <;> rfl
  right_inv := Pushout.ind (fun _ => rfl) (fun _ => rfl)

theorem endpointAttach_comm (f : C(X,X)) (g : C(Y,Y)) (i : C(X,Y))
    (h : ∀ x, i (f x) = g (i x)) (p : endSet X) :
    i (endpointAttach f p) = endpointAttach g ⟨cylMap i p, cylMap_end i p.1 p.2⟩ := by
  by_cases ht : p.1.2 = 0 <;> simp [endpointAttach,gAtt,cylMap,ht,h]

theorem endpointPushoutHomeo_naturality (f : C(X,X)) (g : C(Y,Y)) (i : C(X,Y))
    (h : ∀ x, i (f x) = g (i x)) (z : Torus f) :
    endpointPushoutHomeo g (map f g i h z) =
      pushMap (endpointAttach f) (endpointAttach g) i (cylMap i) (cylMap_end i)
        (endpointAttach_comm f g i h) (endpointPushoutHomeo f z) := by
  induction z using Quot.ind with | mk z => cases z <;> rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
