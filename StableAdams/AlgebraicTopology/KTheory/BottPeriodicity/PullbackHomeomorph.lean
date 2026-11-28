module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.ReducedExternalProduct
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.VirtualClassGammaSpace
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace StableAdams.BottProductSplitting

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y]

def pullHomeomorph (e : X ≃ₜ Y) : KZeroS Y ≃+ KZeroS X where
  toFun := kpullS ⟨e, e.continuous⟩
  invFun := kpullS ⟨e.symm, e.symm.continuous⟩
  left_inv a := by
    rw [← kpullS_comp]
    have h : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
    rw [h, StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.Op.kpullS_id']
  right_inv a := by
    rw [← kpullS_comp]
    have h : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id X := ContinuousMap.ext e.symm_apply_apply
    rw [h, StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.Op.kpullS_id']
  map_add' := map_add _

variable [PreconnectedSpace X]

end StableAdams.BottProductSplitting
