module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import StableAdams.Tactic.Extensions

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X, Y))

def restrict {A : Set X} {B : Set Y} (h : MapsTo f A B) : C(A, B) :=
  ⟨fun x => ⟨f x, h x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def WeakOn (A : Set X) (B : Set Y) : Prop :=
  ∃ h : MapsTo f A B, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrict f h)

theorem WeakOn.congr {A C : Set X} {B D : Set Y}
    (h : WeakOn f A B) (hA : A = C) (hB : B = D) : WeakOn f C D := by
  subst hA; subst hB; exact h

theorem weakOn_empty : WeakOn f ∅ ∅ := by
  refine ⟨fun _ h => h.elim, ?_⟩
  exact isWeak_of_isEmpty _

theorem WeakOn.union {A C : Set X} {B D : Set Y}
    (hA : IsClosed A) (hC : IsClosed C) (hB : IsClosed B) (hD : IsClosed D)
    (hAC : IsClosedHEP.{u} (Subtype.val ⁻¹' C : Set A))
    (hBD : IsClosedHEP.{u} (Subtype.val ⁻¹' D : Set B))
    (h1 : WeakOn f A B) (h2 : WeakOn f C D) (h3 : WeakOn f (A ∩ C) (B ∩ D)) :
    WeakOn f (A ∪ C) (B ∪ D) := by
  obtain ⟨hm1, hw1⟩ := h1
  obtain ⟨hm2, hw2⟩ := h2
  obtain ⟨hm3, hw3⟩ := h3
  have hm : MapsTo f (A ∪ C) (B ∪ D) := fun _ h => h.elim (fun hx => Or.inl (hm1 hx)) (fun hx => Or.inr (hm2 hx))
  refine ⟨hm, ?_⟩
  let phiB := restrict f hm1
  let phiX := restrict f hm2
  have hphi : ∀ x ∈ (Subtype.val ⁻¹' C : Set A),
      phiB x ∈ (Subtype.val ⁻¹' D : Set B) := fun x hx => hm2 hx
  have hcomm : ∀ x : (Subtype.val ⁻¹' C : Set A),
      phiX (unionAtt A C x) = unionAtt B D ⟨phiB x, hphi x x.2⟩ := fun _ => rfl
  let e : (A ∩ C : Set X) ≃ₜ (Subtype.val ⁻¹' C : Set A) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e' : (B ∩ D : Set Y) ≃ₜ (Subtype.val ⁻¹' D : Set B) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hwI : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (φAmap phiB hphi) :=
    isWeak_of_homeo_square e e' (φ := restrict f hm3) (fun _ => rfl) hw3
  have hw := isWeak_pushMap (unionAtt A C) (unionAtt B D) phiX phiB hphi hcomm
    (hC.preimage continuous_subtype_val) (hD.preimage continuous_subtype_val)
    hw2 hwI hw1 hAC hBD
  refine isWeak_of_homeo_square (unionPushHomeo hA hC) (unionPushHomeo hB hD)
    (φ := pushMap (unionAtt A C) (unionAtt B D) phiX phiB hphi hcomm) (fun p => ?_) hw
  induction p using Pushout.ind with
  | hB x => rfl
  | hX x => rfl

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
