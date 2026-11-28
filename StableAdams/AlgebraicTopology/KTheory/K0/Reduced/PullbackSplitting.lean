module

public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduced K₀ class of a projection family extended over a cone

Pullback preserves constant classes, so it also preserves the reduced part of
an actual projection-cycle class.  A projection homotopy on the attaching
cylinder therefore gives an extension of the reduced base class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback preserves constant projection-cycle K₀ classes. -/
theorem KZeroSpace.map_constant (f : C(X, Y)) (b : KZero ℂ) :
    KZeroSpace.map f (KZeroSpace.constant Y b) = KZeroSpace.constant X b := by
  have hcoeff : (pullbackCoeffHom f).comp (constantCoeffHom Y) =
      constantCoeffHom X := by
    ext z y
    rfl
  calc
    KZeroSpace.map f (KZeroSpace.constant Y b) =
        KZero.map ((pullbackCoeffHom f).comp (constantCoeffHom Y)) b :=
      (DFunLike.congr_fun
        (KZero.map_comp (pullbackCoeffHom f) (constantCoeffHom Y)) b).symm
    _ = KZeroSpace.constant X b := by rw [hcoeff]; rfl

/-- The reduced part of a genuine K₀ class is natural under pullback. -/
theorem KZeroSpace.reducedPart_map (f : C(X, Y)) (x : X) (a : KZeroSpace Y) :
    ReducedKZeroSpace.map f x (KZeroSpace.reducedPart (f x) a) =
      KZeroSpace.reducedPart x (KZeroSpace.map f a) := by
  apply Subtype.ext
  change KZeroSpace.map f
      (a - KZeroSpace.constant Y (KZeroSpace.pointEval (f x) a)) =
    KZeroSpace.map f a - KZeroSpace.constant X
      (KZeroSpace.pointEval x (KZeroSpace.map f a))
  rw [map_sub, KZeroSpace.map_constant, KZeroSpace.pointEval_map]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
