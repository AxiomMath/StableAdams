module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.TensorColumn
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.ProjectionFamilyTensor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensoring finite projection isomorphisms

The rectangular Kronecker product of two continuous partial isometries
implements an isomorphism of their finite tensor projection families.
This will carry explicit Bott line frames to a parameterized family `P ⊗ B`.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X]
variable {m m' n n' : ℕ}
variable {p : ProjectionFamily X (Fin m)}
variable {p' : ProjectionFamily X (Fin m')}
variable {q : ProjectionFamily X (Fin n)}
variable {q' : ProjectionFamily X (Fin n')}

/-- Tensor two finite projection isomorphisms, including rectangular ones. -/
def ProjectionIso.tensorFin (e : ProjectionIso p p') (f : ProjectionIso q q') :
    ProjectionIso (p.tensor q) (p'.tensor q') where
  hom x := tensorMatrix (e.hom x) (f.hom x)
  continuous_hom := continuous_tensorMatrix e.continuous_hom f.continuous_hom
  adjoint_mul x := by
    change (tensorMatrix (e.hom x) (f.hom x))ᴴ *
      tensorMatrix (e.hom x) (f.hom x) =
        kron (multiplicationPairing ℂ) (p x) (q x)
    rw [tensorMatrix_conjTranspose, tensorMatrix_mul,
      e.adjoint_mul, f.adjoint_mul, tensorMatrix_eq_kron]
  mul_adjoint x := by
    change tensorMatrix (e.hom x) (f.hom x) *
      (tensorMatrix (e.hom x) (f.hom x))ᴴ =
        kron (multiplicationPairing ℂ) (p' x) (q' x)
    rw [tensorMatrix_conjTranspose, tensorMatrix_mul,
      e.mul_adjoint, f.mul_adjoint, tensorMatrix_eq_kron]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
