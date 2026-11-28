module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.BlockSum
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}} {ι : Type} {r : ι → ℕ}

theorem orderedLabel_mul (f g : ∀ i, P.M (r i)) (l : List ι) :
    orderedLabel (fun i ↦ f i * g i) l = orderedLabel f l * orderedLabel g l := by
  induction l with
  | nil => exact (one_mul 1).symm
  | cons i l ih =>
    change P.tM _ _ (f i * g i) (orderedLabel (fun j ↦ f j * g j) l) =
      P.tM _ _ (f i) (orderedLabel f l) * P.tM _ _ (g i) (orderedLabel g l)
    rw [ih]
    exact P.tM_mul _ _ _ _ _ _

theorem orderedLabel_one (l : List ι) : orderedLabel (P := P) (r := r) (fun _ ↦ 1) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change P.tM _ _ 1 (orderedLabel (P := P) (r := r) (fun _ ↦ 1) l) = 1
    rw [ih]
    exact P.tM_one _ _

theorem orderedLabel_inverse (f g : ∀ i, P.M (r i)) (h : ∀ i, f i * g i = 1) (l : List ι) :
    orderedLabel f l * orderedLabel g l = 1 :=
  (orderedLabel_mul f g l).symm.trans
    ((congrArg (orderedLabel (P := P) · l) (funext h)).trans (orderedLabel_one l))

end StableAdams.EvenPicardSpectrum.MayRectification
