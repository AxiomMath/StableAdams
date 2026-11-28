module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.AttachingRestriction
import StableAdams.AlgebraicTopology.KTheory.K0.Space.PullbackHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The genuine reduced projection-cycle K₀ cofiber complex

The real cone cylinder and the suspension meridian give two consecutive-zero
identities for the actual reduced `KZeroSpace` groups.  Exactness in the
opposite direction, injectivity of the suspension arrow, and the Bott group
calculations are separate obligations.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The values of any projection-cycle K₀ class at the two suspension poles
are equal.  The meridian is an explicit homotopy with compact one-point
source; no connectedness or separation hypothesis on `X` is needed. -/
theorem KZeroSpace.pointEval_suspension_poles (x : X)
    (a : KZeroSpace (Suspension X)) :
    KZeroSpace.pointEval (Suspension.mk 0 x) a =
      KZeroSpace.pointEval (Suspension.mk 1 x) a := by
  let H : C(PUnit.{1} × unitInterval, Suspension X) :=
    ⟨fun p => Suspension.mk p.2 x,
      Suspension.continuous_mk.comp (continuous_snd.prodMk continuous_const)⟩
  have h := DFunLike.congr_fun (KZeroSpace.map_homotopy H) a
  have hv := congrArg (KZeroSpace.pointEval (PUnit.unit : PUnit.{1})) h
  rw [KZeroSpace.pointEval_map, KZeroSpace.pointEval_map] at hv
  change KZeroSpace.pointEval (Suspension.mk 0 x) a =
    KZeroSpace.pointEval (Suspension.mk 1 x) a at hv
  exact hv

/-- For compact attaching source, point evaluation at the cone apex agrees
with evaluation at the base image of any point in the attaching image. -/
theorem KZeroSpace.pointEval_base_attach_eq_apex (f : C(X, Y))
    [CompactSpace X] (x : X) (a : KZeroSpace (Space f)) :
    KZeroSpace.pointEval (base f (f x)) a =
      KZeroSpace.pointEval (apex f) a := by
  calc
    KZeroSpace.pointEval (base f (f x)) a =
        KZeroSpace.pointEval (f x) (restriction f a) :=
      (KZeroSpace.pointEval_map (base f) (f x) a).symm
    _ = KZeroSpace.pointEval x (KZeroSpace.map f (restriction f a)) :=
      (KZeroSpace.pointEval_map f x (restriction f a)).symm
    _ = KZeroSpace.pointEval x
        (KZeroSpace.constant X (KZeroSpace.pointEval (apex f) a)) := by
      rw [attaching_restriction_eq_constant]
    _ = KZeroSpace.pointEval (apex f) a := by
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using
        DFunLike.congr_fun (KZeroSpace.pointEval_constant x)
          (KZeroSpace.pointEval (apex f) a)

/-- Collapse pulls reduced suspension K₀ at the upper pole back into reduced
cone K₀ at its apex. -/
def reducedCollapse (f : C(X, Y)) [Nonempty X] (x : X) :
    ReducedKZeroSpace (Suspension X) (Suspension.mk 1 x) →+
      ReducedKZeroSpace (Space f) (apex f) where
  toFun a := ⟨suspensionPullback f a.1, by
    change KZeroSpace.pointEval (apex f)
        (KZeroSpace.map (collapse f) a.1) = 0
    rw [KZeroSpace.pointEval_map, collapse_apex f x]
    exact a.2⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (suspensionPullback f)
  map_add' a b := by
    apply Subtype.ext
    exact map_add (suspensionPullback f) a.1 b.1

/-- Restriction takes an apex-reduced cone K₀ class to a class reduced at
`f x` in the base sphere. -/
def reducedRestriction (f : C(X, Y)) [CompactSpace X] (x : X) :
    ReducedKZeroSpace (Space f) (apex f) →+
      ReducedKZeroSpace Y (f x) where
  toFun a := ⟨restriction f a.1, by
    have h : KZeroSpace.pointEval (f x) (restriction f a.1) =
        KZeroSpace.pointEval (apex f) a.1 := by
      calc
        _ = KZeroSpace.pointEval (base f (f x)) a.1 :=
          KZeroSpace.pointEval_map (base f) (f x) a.1
        _ = KZeroSpace.pointEval (apex f) a.1 :=
          KZeroSpace.pointEval_base_attach_eq_apex f x a.1
    exact h.trans a.2⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (restriction f)
  map_add' a b := by
    apply Subtype.ext
    exact map_add (restriction f) a.1 b.1

/-- The reduced attaching-map pullback is the already checked pointed
projection-cycle K₀ pullback. -/
def reducedAttach (f : C(X, Y)) (x : X) :
    ReducedKZeroSpace Y (f x) →+
      ReducedKZeroSpace X x :=
  ReducedKZeroSpace.map f x

/-- The first pair of arrows in the genuine reduced K₀ cofiber complex
compose to zero.  This is one proved inclusion at the cone term. -/
theorem reducedRestriction_comp_reducedCollapse (f : C(X, Y))
    [CompactSpace X] [Nonempty X] (x : X) :
    (reducedRestriction f x).comp (reducedCollapse f x) = 0 := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  change restriction f (suspensionPullback f a.1) = 0
  rw [restriction_suspensionPullback f x a.1,
    KZeroSpace.pointEval_suspension_poles x a.1, a.2, map_zero]

/-- The next pair of arrows in the genuine reduced K₀ cofiber complex
compose to zero.  Its proof is the actual cone-cylinder homotopy. -/
theorem reducedAttach_comp_reducedRestriction (f : C(X, Y))
    [CompactSpace X] (x : X) :
    (reducedAttach f x).comp (reducedRestriction f x) = 0 := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  change KZeroSpace.map f (restriction f a.1) = 0
  rw [attaching_restriction_eq_constant f a.1, a.2, map_zero]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
