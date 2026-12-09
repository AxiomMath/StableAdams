module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Preimage
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMapWeakEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ComparisonTrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

variable {Yf : CWFactors.{u} 1} {E : Rig 1 ⥤ TopCat.{u}}
  [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

def inverseCoordinate (S : Rig 1) : C(Kobj E S, E.obj S) :=
  ⟨fun z ↦ lowVal S (subset_refl _) (kt z),
    (continuous_lowVal S (subset_refl _)).comp WithGeneratedByTopology.continuous_equiv⟩

def inverseFamily (q : NatSet Yf (Kfun E)) : NatSet Yf E :=
  ⟨fun S ↦ homComp (q.1 S)
      ⟨inverseCoordinate S, (inverseCoordinate S).continuous.continuousGeneratedBy⟩,
    fun S T f x ↦ by
      change E.map f (lowVal S (subset_refl _) (kt (q.1 S x))) =
        lowVal T (subset_refl _) (kt (q.1 T (Fmap Yf f x)))
      rw [lowVal_natural (deg_le_n S) (deg_le_n T)]
      exact congrArg (fun z ↦ lowVal T (subset_refl _) (kt z)) (q.2 f x)⟩

theorem rho_inverseFamily (q : NatSet Yf (Kfun E)) :
    rhoSet (inverseFamily q) = q := by
  apply Subtype.ext
  funext S
  apply ContinuousMapGeneratedBy.ext
  funext x
  apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := KSet E S)).injective
  exact rSet_lowVal (deg_le_n S) (kt (q.1 S x))

theorem inverseFamily_rho (p : NatSet Yf E) : inverseFamily (rhoSet p) = p := by
  apply Subtype.ext
  funext S
  apply ContinuousMapGeneratedBy.ext
  funext x
  exact lowVal_self (deg_le_n S) (p.1 S x)

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem continuous_inverseFamily : Continuous (inverseFamily (Yf := Yf) (E := E)) := by
  refine Continuous.subtype_mk (continuous_pi fun S ↦ ?_) _
  exact (continuous_homPost (inverseCoordinate S)).comp
    ((continuous_apply S).comp continuous_subtype_val)

theorem base_inverseFamily (q : NatSet Yf (Kfun E)) : bF (inverseFamily q) = bK q := by
  have h := bK_rhoSet (inverseFamily q)
  rw [rho_inverseFamily] at h
  exact h.symm

theorem singleton_inverseFamily (q : NatSet Yf (Kfun E)) (i : Fin 1) (y : Yf.Y i) :
    (inverseFamily q).1 (sing i) (ins Yf i y) = fSing q i y := by
  have h := fSing_rhoSet (inverseFamily q) i y
  rw [rho_inverseFamily] at h
  exact h.symm

def frameHomeo (H : RigidHyp Yf E) : PE Yf E ≃ₜ QK Yf E :=
  kifyHomeomorph
    { toFun p := ⟨rhoSet p.1, (mem_PSet_iff H p.1).1 p.2⟩
      invFun q := ⟨inverseFamily q.1, (mem_PSet_iff H _).2 (by
        rw [rho_inverseFamily]
        exact q.2)⟩
      left_inv p := Subtype.ext (inverseFamily_rho p.1)
      right_inv q := Subtype.ext (rho_inverseFamily q.1)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun S ↦ ?_) _) _
        exact (continuous_homPost (rmap E S)).comp
          ((continuous_apply S).comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_invFun :=
        (continuous_inverseFamily.comp continuous_subtype_val).subtype_mk _ }

theorem frameHomeo_inverse_base (H : RigidHyp Yf E) (q : QK Yf E) :
    bP Yf E ((frameHomeo H).symm q) = bK (WithGeneratedByTopology.equiv q).1 :=
  base_inverseFamily _

theorem frameHomeo_inverse_singleton (H : RigidHyp Yf E) (q : QK Yf E)
    (i : Fin 1) (y : Yf.Y i) :
    (WithGeneratedByTopology.equiv ((frameHomeo H).symm q)).1.1
      (sing i) (ins Yf i y) = fSing (WithGeneratedByTopology.equiv q).1 i y :=
  singleton_inverseFamily _ i y

theorem frame_ext {p q : PE Yf E} (hb : bP Yf E p = bP Yf E q)
    (hf : ∀ (i : Fin 1) (y : Yf.Y i),
      (WithGeneratedByTopology.equiv p).1.1 (sing i) (ins Yf i y) =
        (WithGeneratedByTopology.equiv q).1.1 (sing i) (ins Yf i y)) : p = q := by
  apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := PSet Yf E)).injective
  apply Subtype.ext
  rw [← inverseFamily_rho (WithGeneratedByTopology.equiv p).1,
    ← inverseFamily_rho (WithGeneratedByTopology.equiv q).1]
  apply congrArg inverseFamily
  rw [← ofTup_toTup (rhoSet (WithGeneratedByTopology.equiv p).1),
    ← ofTup_toTup (rhoSet (WithGeneratedByTopology.equiv q).1)]
  apply congrArg ofTup
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · change bK (rhoSet _) = bK (rhoSet _)
    rw [bK_rhoSet, bK_rhoSet]
    exact hb
  · apply ContinuousMapGeneratedBy.ext
    funext y
    change fSing (rhoSet _) i y = fSing (rhoSet _) i y
    rw [fSing_rhoSet, fSing_rhoSet]
    exact hf i y

theorem actF_ins (g : GK Yf) (i : Fin 1) (y : Yf.Y i) :
    actF (ins Yf i y) g = ins Yf i (gt g i y) := by
  apply (insHomeo Yf i).symm.injective
  change coord Yf (actF (ins Yf i y) g) (ci i) =
    coord Yf (ins Yf i (gt g i y)) (ci i)
  rw [coord_actF, coord_ins_ci, coord_ins_ci]
  rfl

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem actP_singleton (g : GK Yf) (p : PE Yf E) (i : Fin 1) (y : Yf.Y i) :
    (WithGeneratedByTopology.equiv (actP g p)).1.1 (sing i) (ins Yf i y) =
      (WithGeneratedByTopology.equiv p).1.1 (sing i) (ins Yf i (gt g i y)) := by
  change (WithGeneratedByTopology.equiv p).1.1 (sing i) (actF (ins Yf i y) g) = _
  rw [actF_ins]

end StableAdams.RankOneFiberDegree
