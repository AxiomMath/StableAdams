module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
public import Mathlib.Tactic.Continuity

@[expose] public section

/-!
# The smash and `C^{∧1}` comparisons are isomorphisms
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- The inverse smash comparison `toSP (X ⊗ Y) ⟶ PtSSet.smash (toSP X) (toSP Y)`. -/
noncomputable def smashCmpInv (X Y : PointedSSet.{0}) :
    PointedSSet.toSimplicialPointed.obj (X ⊗ Y) ⟶
      StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash (PointedSSet.toSimplicialPointed.obj X)
        (PointedSSet.toSimplicialPointed.obj Y) where
  app d := ⟨(Pointed.smash.lift (X := Pointed.of (X.point d)) (Y := Pointed.of (Y.point d))
      (Z := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.obj (Pointed.of (X.point d)) (Pointed.of (Y.point d)))
      (fun x y => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk x y)
      (fun y => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_left y)
      (fun x => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_right x)).toFun,
    (Pointed.smash.lift (X := Pointed.of (X.point d)) (Y := Pointed.of (Y.point d))
      (Z := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.obj (Pointed.of (X.point d)) (Pointed.of (Y.point d)))
      (fun x y => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk x y)
      (fun y => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_left y)
      (fun x => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_right x)).map_point⟩
  naturality d e θ := Pointed.Hom.ext (funext fun a => by
    induction a using PointedSSet.smashMk_induction with
    | h x y => rfl)

lemma smashCmpInv_smashMk (X Y : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ) (x : X.right.obj d)
    (y : Y.right.obj d) :
    ((smashCmpInv X Y).app d).toFun (PointedSSet.smashMk x y) =
      StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk (X := Pointed.of (X.point d)) (Y := Pointed.of (Y.point d))
        x y := (rfl)

/-- The smash comparison isomorphism. -/
@[no_expose] noncomputable def smashCmpIso (X Y : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash (PointedSSet.toSimplicialPointed.obj X)
      (PointedSSet.toSimplicialPointed.obj Y) ≅ PointedSSet.toSimplicialPointed.obj (X ⊗ Y) where
  hom := smashCmp X Y
  inv := smashCmpInv X Y
  hom_inv_id := NatTrans.ext (funext fun d => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun d => Pointed.Hom.ext (funext fun a => by
    induction a using PointedSSet.smashMk_induction with
    | h x y => rfl))

/-- The inverse of `C → C^{∧1}`: the unique coordinate. -/
noncomputable def fromSmashPowOne (X : PointedSSet.{0}) : X.smashPow (Fin 1) ⟶ X :=
  PointedSSet.smashPowLift (fun _ f => f 0)
    (fun _ f i h => by rw [Subsingleton.elim (0 : Fin 1) i]; exact h)
    (fun _ _ _ _ => rfl)

/-- `C ≅ C^{∧1}`. -/
noncomputable def smashPowOneIso (X : PointedSSet.{0}) : X ≅ X.smashPow (Fin 1) where
  hom := toSmashPowOne X
  inv := fromSmashPowOne X
  hom_inv_id := by
    ext d x
    exact PointedSSet.smashPowLift_app_smashPowMk (X := X) (Z := X) (n := d)
      (fun _ f => f 0) (fun _ f i h => by rw [Subsingleton.elim (0 : Fin 1) i]; exact h)
      (fun _ _ _ _ => rfl) (fun _ : Fin 1 => x)
  inv_hom_id := by
    refine PointedSSet.smashPow_hom_ext fun d f => ?_
    change (toSmashPowOne X).right.app d ((fromSmashPowOne X).right.app d
      (PointedSSet.smashPowMk f)) = PointedSSet.smashPowMk f
    rw [fromSmashPowOne, PointedSSet.smashPowLift_app_smashPowMk, toSmashPowOne_app]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

end StableAdams.SectionedFibrationClassification.SymSp
