module

public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality

@[expose] public section

set_option backward.privateInPublic true

/-!
# Pointed homeomorphism transport for projection-cycle reduced K₀

The equivalence is induced by pullback along the actual homeomorphism and
its inverse. It applies to any pointed spaces with no compactness premise.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def homeomorphForward (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

private def homeomorphBackward (e : X ≃ₜ Y) : C(Y, X) :=
  ⟨e.symm, e.symm.continuous⟩

/-- A homeomorphism transports the genuine pointed reduced projection-cycle
K₀ group, with the specified basepoint mapped by the homeomorphism. -/
def ReducedKZeroSpace.homeomorphEquiv (e : X ≃ₜ Y) (x : X) :
    ReducedKZeroSpace X x ≃+ ReducedKZeroSpace Y (e x) where
  toFun a := ⟨KZeroSpace.map (homeomorphBackward e) a.1, by
    change KZeroSpace.pointEval (e x)
      (KZeroSpace.map (homeomorphBackward e) a.1) = 0
    rw [KZeroSpace.pointEval_map]
    change KZeroSpace.pointEval (e.symm (e x)) a.1 = 0
    rw [e.symm_apply_apply]
    exact a.2⟩
  invFun b := ⟨KZeroSpace.map (homeomorphForward e) b.1, by
    change KZeroSpace.pointEval x
      (KZeroSpace.map (homeomorphForward e) b.1) = 0
    rw [KZeroSpace.pointEval_map]
    exact b.2⟩
  left_inv a := by
    apply Subtype.ext
    have h : (homeomorphBackward e).comp (homeomorphForward e) =
        ContinuousMap.id X := by
      apply ContinuousMap.ext
      intro z
      exact e.symm_apply_apply z
    calc
      KZeroSpace.map (homeomorphForward e)
          (KZeroSpace.map (homeomorphBackward e) a.1) =
        KZeroSpace.map
          ((homeomorphBackward e).comp (homeomorphForward e)) a.1 := by
            exact (DFunLike.congr_fun
              (KZeroSpace.map_comp (homeomorphForward e) (homeomorphBackward e)) a.1).symm
      _ = a.1 := by rw [h, KZeroSpace.map_id]; rfl
  right_inv b := by
    apply Subtype.ext
    have h : (homeomorphForward e).comp (homeomorphBackward e) =
        ContinuousMap.id Y := by
      apply ContinuousMap.ext
      intro z
      exact e.apply_symm_apply z
    calc
      KZeroSpace.map (homeomorphBackward e)
          (KZeroSpace.map (homeomorphForward e) b.1) =
        KZeroSpace.map
          ((homeomorphForward e).comp (homeomorphBackward e)) b.1 := by
            exact (DFunLike.congr_fun
              (KZeroSpace.map_comp (homeomorphBackward e) (homeomorphForward e)) b.1).symm
      _ = b.1 := by rw [h, KZeroSpace.map_id]; rfl
  map_add' a b := by
    apply Subtype.ext
    exact map_add (KZeroSpace.map (homeomorphBackward e)) a.1 b.1

/-- A zero reduced K₀ group transfers along a pointed homeomorphism. -/
theorem ReducedKZeroSpace.zero_of_homeomorph_zero (e : X ≃ₜ Y) (x : X)
    (hzero : ∀ b : ReducedKZeroSpace Y (e x), b = 0) :
    ∀ a : ReducedKZeroSpace X x, a = 0 := by
  intro a
  apply (ReducedKZeroSpace.homeomorphEquiv e x).injective
  simpa only [map_zero] using hzero ((ReducedKZeroSpace.homeomorphEquiv e x) a)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
