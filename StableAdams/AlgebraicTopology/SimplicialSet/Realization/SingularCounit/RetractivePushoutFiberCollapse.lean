module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CollapsedFiniteUnion
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RetractivePushoutFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

variable (D : Diagram.{u}) (b : D.B)

def fibreCollapseSet : Set (D.FE b) := {x | x.1 ∈ Set.range D.i}

abbrev fibreAttach := collapseAttach (D.FE b) (fibreCollapseSet D b)

theorem fibreMap_left_eq_point (x : fibreCollapseSet D b) :
    D.fibreMap b (Sum.inl x.1) = D.fibreMap b (Sum.inr PUnit.unit) := by
  apply Subtype.ext
  obtain ⟨a, ha⟩ := x.2
  change D.q x.1.1 = D.s b
  rw [← ha]
  exact (ConcreteCategory.congr_hom D.pushout.w a).trans
    (congrArg D.s ((D.r_apply a).trans (ha ▸ x.1.2)))

def fibrePushForward : C(pushP (fibreAttach D b), D.FQ b) :=
  ⟨Pushout.desc (fun x => D.fibreMap b (Sum.inl x))
      (fun x => D.fibreMap b (Sum.inr x)) (fibreMap_left_eq_point D b),
    Pushout.continuous_of ((D.fibreMap b).continuous.comp continuous_inl)
      ((D.fibreMap b).continuous.comp continuous_inr)⟩

def fibrePushBackSum : C(D.FE b ⊕ PUnit.{u + 1}, pushP (fibreAttach D b)) :=
  ⟨Sum.elim (Pushout.inB _) (Pushout.inX _),
    continuous_sum_dom.2 ⟨(Pushout.inB _).continuous, (Pushout.inX _).continuous⟩⟩

theorem fibrePushBackSum_collapse (x : D.FE b ⊕ PUnit.{u + 1}) (h : D.InCollapse b x) :
    fibrePushBackSum D b x = Pushout.inX (fibreAttach D b) PUnit.unit := by
  cases x with
  | inl x => exact Pushout.inB_eq_inX (f := fibreAttach D b) ⟨x, h⟩
  | inr x => cases x; rfl

theorem fibrePushBackSum_respects (hi : Function.Injective D.i)
    (x y : D.FE b ⊕ PUnit.{u + 1}) (h : Setoid.ker (D.fibreMap b) x y) :
    fibrePushBackSum D b x = fibrePushBackSum D b y := by
  rcases (D.fibreMap_eq_iff hi b x y).1 h with rfl | ⟨hx, hy⟩
  · rfl
  · exact (fibrePushBackSum_collapse D b x hx).trans (fibrePushBackSum_collapse D b y hy).symm

def fibrePushBackQuot (hi : Function.Injective D.i) :
    C(Quotient (Setoid.ker (D.fibreMap b)), pushP (fibreAttach D b)) :=
  ⟨Quotient.lift (fibrePushBackSum D b) (fibrePushBackSum_respects D b hi),
    continuous_quot_lift _ (fibrePushBackSum D b).continuous⟩

variable [T2Space D.B]

def fibrePushBack (hi : Function.Injective D.i) : C(D.FQ b, pushP (fibreAttach D b)) :=
  (fibrePushBackQuot D b hi).comp (D.fibreHomeo b).symm

theorem fibrePushBack_map (hi : Function.Injective D.i) (x : D.FE b ⊕ PUnit.{u + 1}) :
    fibrePushBack D b hi (D.fibreMap b x) = fibrePushBackSum D b x := by
  change fibrePushBackQuot D b hi ((D.fibreHomeo b).symm (D.fibreMap b x)) = _
  rw [← D.fibreHomeo_mk b, Homeomorph.symm_apply_apply]
  rfl

def fibrePushoutHomeo (hi : Function.Injective D.i) :
    pushP (fibreAttach D b) ≃ₜ D.FQ b where
  toFun := fibrePushForward D b
  invFun := fibrePushBack D b hi
  left_inv z := by
    induction z using Pushout.ind with
    | hB x => exact fibrePushBack_map D b hi (Sum.inl x)
    | hX x => exact fibrePushBack_map D b hi (Sum.inr x)
  right_inv z := by
    obtain ⟨x, rfl⟩ := D.fibreMap_surjective b z
    rw [fibrePushBack_map]
    cases x <;> rfl
  continuous_toFun := (fibrePushForward D b).continuous
  continuous_invFun := (fibrePushBack D b hi).continuous

theorem fibrePushoutHomeo_left (hi : Function.Injective D.i) (x : D.FE b) :
    (fibrePushoutHomeo D b hi (Pushout.inB _ x)).1 = D.q x.1 := rfl

theorem fibrePushoutHomeo_point (hi : Function.Injective D.i) :
    (fibrePushoutHomeo D b hi (Pushout.inX _ PUnit.unit)).1 = D.s b := rfl

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
