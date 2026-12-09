module

public import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.TelescopeToBU
public import StableAdams.Topology.Homotopy.MappingTorus.DescReparametrization
public import StableAdams.Topology.Homotopy.Cube.UnitInterval
public import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyStableRange
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianEdge
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.BottRoof
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams.KuXVp
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open scoped unitInterval
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private def conjugateTorus {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,X)) (g : C(Y,Y)) (e : X ≃ₜ Y) (h : ∀ x, e (f x) = g (e x)) :
    Torus f ≃ₜ Torus g := by
  have k (y) : e.symm (g y) = f (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  let F := map f g ⟨e,e.continuous⟩ h
  let G := map g f ⟨e.symm,e.symm.continuous⟩ k
  refine ⟨⟨F,G,?_,?_⟩,F.continuous,G.continuous⟩
  · intro x
    induction x using Quot.ind with
    | mk x => rcases x with x | ⟨t,x⟩
              · exact congrArg (vertex f) (e.symm_apply_apply x)
              · exact congrArg (fun y => cylinder f (t,y)) (e.symm_apply_apply x)
  · intro y
    induction y using Quot.ind with
    | mk y => rcases y with y | ⟨t,y⟩
              · exact congrArg (vertex g) (e.apply_symm_apply y)
              · exact congrArg (fun x => cylinder g (t,x)) (e.apply_symm_apply y)

variable {p q : ℕ} (D : ClassicalBottRoof p q) (hq : 1 ≤ q)

end StableAdams.PLocalStableAdamsConjecture
