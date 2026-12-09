module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The singleton component of the sectioned product comparison. -/

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SlicedFibre StableAdams.ArithmeticFractureSquare.SerreSingularTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedSmashFibration.SectionedGammaSpace

private def singletonCoordinate {n : ℕ} (i : Fin n) : Crd (sing i) :=
  ⟨i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private theorem eq_singletonCoordinate {n : ℕ} (i : Fin n) (k : Crd (sing i)) :
    k = singletonCoordinate i := by
  apply Subtype.ext
  rcases Finset.mem_insert.1 k.property with h | h
  · exact (Fin.succ_ne_zero _ h).elim
  · exact Fin.succ_injective _ (Finset.mem_singleton.1 h)

private def singletonCoordinateHomeomorph {n : ℕ} (Y : CWFactors.{u} n) (i : Fin n) :
    Fobj Y (sing i) ≃ₜ Y.Y i where
  toFun x := coord Y x (singletonCoordinate i)
  invFun y k := cast (congrArg (fun j : Crd (sing i) ↦ Y.Y j.val)
    (eq_singletonCoordinate i k).symm) y
  left_inv x := by
    funext k
    obtain rfl := eq_singletonCoordinate i k
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coord Y _
  continuous_invFun := by
    apply continuous_toF
    intro k
    obtain rfl := eq_singletonCoordinate i k
    exact continuous_id

variable {G : GradedGamma.{u}} (A : RigS G) (n : ℕ) (J : Vec n) (i : Fin n)
  (b : Bse (A.sec n J ⋙ SSet.toTop))

theorem singleton_realized_projection :
    SSet.toTop.map (singletonMap A n J i) ≫ SSet.toTop.map (singletonProjection A n J i) =
      SSet.toTop.map ((A.sec n J).map (retr0 (sing i))) ≫ SSet.toTop.map (singletonBaseMap A n J i) := by
  rw [← Functor.map_comp, singleton_base, Functor.map_comp]

/-- The actual projection from the strict singleton fibre to the strict unary fibre. -/
def singletonFibreMap :
    C(Fib (A.sec n J ⋙ SSet.toTop) (sing i) b,
      PointFibre (singletonProjection A n J i) (SSet.toTop.map (singletonBaseMap A n J i) b)) :=
  (fiberTopMap (SSet.toTop.map (singletonMap A n J i)) (SSet.toTop.map (singletonBaseMap A n J i))
    (singleton_realized_projection A n J i) b).hom

/-- Clause 2 on a singleton gives a weak equivalence for the actual unary projection. -/
theorem singletonFibreMap_weak (H : Clause2 A n J) :
    IsCubicalWeakEquivalence (singletonFibreMap A n J i b) := by
  let Y := SingletonFamily.factors (singletonProjection A n J)
    (singletonSection A n J) (singleton_section_projection A n J) (singletonBaseMap A n J) b
  let e := singletonCoordinateHomeomorph Y i
  let c : C(Fobj Y (sing i), Y.Y i) := ⟨e, e.continuous⟩
  have he : (c.comp ((productFibreMap A n J b).app (sing i)).hom) =
      singletonFibreMap A n J i b := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    have hr : retrS (sing i) (singletonCoordinate i) = 𝟙 (sing i) :=
      StableAdams.SectionedFibrationClassification.RigidSubset.hom_ext rfl
    change (coord Y ((productFibreMap A n J b).app (sing i) x) (singletonCoordinate i)).val =
      SSet.toTop.map (singletonMap A n J i) x.val
    rw [productFibreMap_coord]
    change SSet.toTop.map (singletonMap A n J i)
      (SSet.toTop.map ((A.sec n J).map (retrS (sing i) (singletonCoordinate i))) x.val) = _
    have hid : SSet.toTop.map ((A.sec n J).map (𝟙 (sing i))) =
        𝟙 (SSet.toTop.obj ((A.sec n J).obj (sing i))) :=
      (congrArg SSet.toTop.map ((A.sec n J).map_id (sing i))).trans (SSet.toTop.map_id _)
    rw [hr, hid]
    rfl
  rw [← he]
  exact (isCubicalWeakEquivalence_homeomorph e).comp (H (sing i) b)

end StableAdams.SectionedSmashFibration.SectionedGammaSpace
