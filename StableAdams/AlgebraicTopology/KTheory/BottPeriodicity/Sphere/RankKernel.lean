module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.ReducedK0
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.ComparisonEquiv
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.PullbackHomeomorph
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.ComparisonRank
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ProjectionKZeroComparison
open StableAdams.ProjectionModelKZero
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

namespace StableAdams.SphereBottPeriodicity

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]

theorem theta_rank_zero_iff (x : X) (a : KZeroSpace X) :
    rankKS (theta x a) = 0 ↔ KZeroSpace.pointEval x a = 0 := by
  constructor
  · intro h
    apply scalarKZeroEquivInt.injective
    have h' := congrFun h x
    rw [theta_rank] at h'
    exact h'.trans (map_zero scalarKZeroEquivInt).symm
  · intro h
    funext y
    rw [theta_rank, KZeroSpace.pointRank_apply_eq_of_preconnected y x]
    change scalarKZeroEquivInt (KZeroSpace.pointEval x a) = 0
    rw [h, map_zero]

def nativeReducedEquiv (x : X) : ReducedKZeroSpace X x ≃+ redK X where
  toFun a := ⟨theta x a.1, (theta_rank_zero_iff x a.1).mpr a.2⟩
  invFun a := ⟨(thetaEquiv x).symm a.1, (theta_rank_zero_iff x _).mp (by
    change rankKS ((thetaEquiv x) ((thetaEquiv x).symm a.1)) = 0
    rw [AddEquiv.apply_symm_apply]
    exact a.2)⟩
  left_inv a := Subtype.ext ((thetaEquiv x).symm_apply_apply a.1)
  right_inv a := Subtype.ext ((thetaEquiv x).apply_symm_apply a.1)
  map_add' a b := Subtype.ext (map_add (theta x) a.1 b.1)

theorem nativeReducedEquiv_apply (x : X) (a : ReducedKZeroSpace X x) :
    (nativeReducedEquiv x a : KZeroS X) = theta x a.1 := rfl

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

def redPull (f : C(Y, X)) : redK X →+ redK Y where
  toFun a := ⟨kpullS f a.1, by
    funext y
    rw [rankKS_natural]
    exact congrFun a.2 (f y)⟩
  map_zero' := Subtype.ext (map_zero (kpullS f))
  map_add' a b := Subtype.ext (map_add (kpullS f) a.1 b.1)

omit [PreconnectedSpace X] in
theorem redPull_apply (f : C(Y, X)) (a : redK X) :
    (redPull f a : KZeroS Y) = kpullS f a.1 := rfl

def redHomeomorph (e : Y ≃ₜ X) : redK X ≃+ redK Y where
  toFun := redPull ⟨e, e.continuous⟩
  invFun := redPull ⟨e.symm, e.symm.continuous⟩
  left_inv a := Subtype.ext ((StableAdams.BottProductSplitting.pullHomeomorph e).symm_apply_apply a.1)
  right_inv a := Subtype.ext ((StableAdams.BottProductSplitting.pullHomeomorph e).apply_symm_apply a.1)
  map_add' a b := map_add (redPull ⟨e, e.continuous⟩) a b

omit [PreconnectedSpace X] in
theorem redHomeomorph_apply (e : Y ≃ₜ X) (a : redK X) :
    (redHomeomorph e a : KZeroS Y) = kpullS ⟨e, e.continuous⟩ a.1 := rfl

omit [PreconnectedSpace X] in
theorem redHomeomorph_symm_apply (e : Y ≃ₜ X) (a : redK Y) :
    ((redHomeomorph e).symm a : KZeroS X) = kpullS ⟨e.symm, e.symm.continuous⟩ a.1 := rfl

end StableAdams.SphereBottPeriodicity
