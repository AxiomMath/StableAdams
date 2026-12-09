module

public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare
open scoped Simplicial

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree.UniverseCoefficient

def singularULiftIso (X : TopCat.{0}) :
    SSet.uliftFunctor.{1, 0}.obj (TopCat.toSSet.obj X) ≅
      TopCat.toSSet.obj (TopCat.of (ULift.{1} X)) where
  hom :=
    { app := fun n ↦ ↾fun x ↦ (StrictLocalization.ulSimplexEquiv.{1} X n).symm x.down
      naturality := by intros; ext x; rfl }
  inv :=
    { app := fun n ↦ ↾fun x ↦ ULift.up (StrictLocalization.ulSimplexEquiv.{1} X n x)
      naturality := by intros; ext x; rfl }
  hom_inv_id := by
    ext n x
    change ULift.up ((StrictLocalization.ulSimplexEquiv.{1} X n)
      ((StrictLocalization.ulSimplexEquiv.{1} X n).symm x.down)) = x
    rw [Equiv.apply_symm_apply]
    rfl
  inv_hom_id := by
    ext n x
    change (StrictLocalization.ulSimplexEquiv.{1} X n).symm
      (StrictLocalization.ulSimplexEquiv.{1} X n x) = x
    exact Equiv.symm_apply_apply _ x

theorem singularULiftIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    SSet.uliftFunctor.{1, 0}.map (TopCat.toSSet.map f) ≫ (singularULiftIso Y).hom =
      (singularULiftIso X).hom ≫
        TopCat.toSSet.map (TopCat.ofHom (StrictLocalization.uliftC.{1} f.hom)) := by
  ext n x
  rfl

theorem ulSimplexEquiv_face_degeneracy (X : TopCat.{0}) {a b : SimplexCategoryᵒᵖ}
    (θ : a ⟶ b) (x : (TopCat.toSSet.obj (TopCat.of (ULift.{1} X))).obj a) :
    StrictLocalization.ulSimplexEquiv.{1} X b
        ((TopCat.toSSet.obj (TopCat.of (ULift.{1} X))).map θ x) =
      (TopCat.toSSet.obj X).map θ (StrictLocalization.ulSimplexEquiv.{1} X a x) := rfl

variable (p : ℕ) [Fact p.Prime]

end StableAdams.SuspendedPowerMapDegree.UniverseCoefficient
