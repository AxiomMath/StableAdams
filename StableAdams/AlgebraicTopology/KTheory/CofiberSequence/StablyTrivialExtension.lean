module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionExtension
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.PullbackSplitting
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableHomotopyOfKZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cone extension from stable equality to a full projection

If an attaching pullback has the same genuine projection-cycle K₀ class as a
full trivial projection, the checked stabilizer criterion and rotation give
an actual finite projection homotopy to a constant endpoint. Gluing this
homotopy produces an extension of the stabilized base projection. Subtracting
the same full trivial class gives an extension of the original K₀ class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A full-rank K₀ comparison of the attaching pullback produces an actual
finite projection family on the cone whose restriction is the stabilized
base family. -/
theorem projectionExtension_of_attaching_toKZero_eq_full {m : ℕ}
    (f : C(X, Y)) [Nonempty X]
    (p : ProjectionFamily Y (Fin m)) (r : ℕ)
    (h : (ProjectionFamily.pullback f p).toKZero =
      (fullFamily X r).toKZero) :
    ∃ k : ℕ, ∃ E : ProjectionFamily (Space f)
        (Fin ((m + k) + (r + k))),
      ProjectionFamily.pullback (base f) E =
        (p.blockDirectSum (fullFamily Y k)).leftPad (r + k) := by
  obtain ⟨k, H, hzero, hone⟩ :=
    stableProjectionHomotopy_of_toKZero_eq
      (ProjectionFamily.pullback f p) (fullFamily X r) h
  let P : ProjectionFamily Y (Fin ((m + k) + (r + k))) :=
    (p.blockDirectSum (fullFamily Y k)).leftPad (r + k)
  let x₀ : X := Classical.choice inferInstance
  let q : Matrix (Fin ((m + k) + (r + k))) (Fin ((m + k) + (r + k))) ℂ :=
    H (x₀, 1)
  have hq : IsStarProjection q := H.isStarProjection (x₀, 1)
  have hpull (x : X) :
      P (f x) =
        (((ProjectionFamily.pullback f p).blockDirectSum
          (fullFamily X k)).leftPad (r + k)) x := by
    simp only [P, ProjectionFamily.leftPad_apply,
      ProjectionFamily.blockDirectSum_apply,
      ProjectionFamily.pullback_apply, fullFamily_apply]
  have hattach (x : X) : P (f x) = H (x, 0) := by
    calc
      P (f x) =
          (((ProjectionFamily.pullback f p).blockDirectSum
            (fullFamily X k)).leftPad (r + k)) x := hpull x
      _ = H (x, 0) := by
        have hx := congrArg
          (fun T : ProjectionFamily X (Fin ((m + k) + (r + k))) => T x)
          hzero
        exact hx.symm
  have hconstant (x : X) :
      (ProjectionFamily.rightPad (m + k)
        ((fullFamily X r).blockDirectSum (fullFamily X k))) x =
      (ProjectionFamily.rightPad (m + k)
        ((fullFamily X r).blockDirectSum (fullFamily X k))) x₀ := by
    simp only [ProjectionFamily.rightPad_apply,
      ProjectionFamily.blockDirectSum_apply, fullFamily_apply]
  have hapex (x : X) : H (x, 1) = q := by
    calc
      H (x, 1) =
          (ProjectionFamily.rightPad (m + k)
            ((fullFamily X r).blockDirectSum (fullFamily X k))) x :=
        congrArg
          (fun T : ProjectionFamily X (Fin ((m + k) + (r + k))) => T x)
          hone
      _ = (ProjectionFamily.rightPad (m + k)
            ((fullFamily X r).blockDirectSum (fullFamily X k))) x₀ :=
        hconstant x
      _ = q := by
        have hx := congrArg
          (fun T : ProjectionFamily X (Fin ((m + k) + (r + k))) => T x₀)
          hone
        exact hx.symm
  refine ⟨k, ProjectionFamily.extendOverCone f P H q hq hattach hapex, ?_⟩
  exact ProjectionFamily.extendOverCone_base f P H q hq hattach hapex

/-- Reducing at the cone apex commutes with restriction to the base at an
attaching point, for every genuine cone K₀ class. -/
theorem reducedRestriction_reducedPart (f : C(X, Y)) [CompactSpace X]
    (x : X) (a : KZeroSpace (Space f)) :
    reducedRestriction f x (KZeroSpace.reducedPart (apex f) a) =
      KZeroSpace.reducedPart (f x) (restriction f a) := by
  apply Subtype.ext
  have heval : KZeroSpace.pointEval (f x) (restriction f a) =
      KZeroSpace.pointEval (apex f) a := by
    calc
      KZeroSpace.pointEval (f x) (restriction f a) =
          KZeroSpace.pointEval (base f (f x)) a :=
        KZeroSpace.pointEval_map (base f) (f x) a
      _ = KZeroSpace.pointEval (apex f) a :=
        KZeroSpace.pointEval_base_attach_eq_apex f x a
  change KZeroSpace.pointEval (f x) (KZeroSpace.map (base f) a) =
    KZeroSpace.pointEval (apex f) a at heval
  change KZeroSpace.map (base f)
      (a - KZeroSpace.constant (Space f) (KZeroSpace.pointEval (apex f) a)) =
    KZeroSpace.map (base f) a - KZeroSpace.constant Y
      (KZeroSpace.pointEval (f x) (KZeroSpace.map (base f) a))
  rw [map_sub, KZeroSpace.map_constant, heval]

/-- Equality of the attaching pullback with a full trivial class yields an
actual virtual projection-cycle K₀ preimage under cone-base restriction. -/
theorem restriction_has_preimage_of_projection_attach_full {m : ℕ}
    (f : C(X, Y)) [Nonempty X]
    (p : ProjectionFamily Y (Fin m)) (r : ℕ)
    (h : (ProjectionFamily.pullback f p).toKZero =
      (fullFamily X r).toKZero) :
    ∃ a : KZeroSpace (Space f), restriction f a = p.toKZero := by
  obtain ⟨k, E, hE⟩ :=
    projectionExtension_of_attaching_toKZero_eq_full f p r h
  let a : KZeroSpace (Space f) :=
    E.toKZero - (fullFamily (Space f) k).toKZero
  have hEclass : restriction f E.toKZero =
      ((p.blockDirectSum (fullFamily Y k)).leftPad (r + k)).toKZero := by
    change KZeroSpace.map (base f) E.toKZero = _
    rw [← ProjectionFamily.toKZero_pullback, hE]
  have hfull : restriction f (fullFamily (Space f) k).toKZero =
      (fullFamily Y k).toKZero := by
    change KZeroSpace.map (base f) (fullFamily (Space f) k).toKZero = _
    rw [← ProjectionFamily.toKZero_pullback, fullFamily_pullback]
  refine ⟨a, ?_⟩
  change restriction f
    (E.toKZero - (fullFamily (Space f) k).toKZero) = p.toKZero
  rw [map_sub, hEclass, hfull, ProjectionFamily.toKZero_leftPad,
    ProjectionFamily.toKZero_blockDirectSum]
  exact add_sub_cancel_right p.toKZero (fullFamily Y k).toKZero

/-- The same genuine cone extension supplies a preimage of the reduced class
of the base projection, with no projection-homotopy premise. -/
theorem reducedRestriction_has_preimage_of_projection_attach_full {m : ℕ}
    (f : C(X, Y)) [CompactSpace X] [Nonempty X] (x : X)
    (p : ProjectionFamily Y (Fin m)) (r : ℕ)
    (h : (ProjectionFamily.pullback f p).toKZero =
      (fullFamily X r).toKZero) :
    ∃ a : ReducedKZeroSpace (Space f) (apex f),
      reducedRestriction f x a = KZeroSpace.reducedPart (f x) p.toKZero := by
  obtain ⟨a, ha⟩ := restriction_has_preimage_of_projection_attach_full f p r h
  refine ⟨KZeroSpace.reducedPart (apex f) a, ?_⟩
  rw [reducedRestriction_reducedPart, ha]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
