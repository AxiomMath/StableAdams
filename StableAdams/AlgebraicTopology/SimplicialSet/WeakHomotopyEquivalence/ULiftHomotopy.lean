module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.UniverseLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial homotopies through the universe lift

* `stdUp`: `Δ[1]` in universe one maps to the lift of `Δ[1]` in universe zero;
* **`uliftHtpy`**: a simplicial homotopy `H : f ≃ g` in `SSet.{0}` gives a product-cylinder homotopy
  `ulift X ⊗ Δ[1] ⟶ ulift Y` from `ulift f` to `ulift g` (`uliftHtpy_ι₀`, `uliftHtpy_ι₁`).
-/

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

/-- `Δ[1]` in universe one into the lift of `Δ[1]` in universe zero. -/
def stdUp : (Δ[1] : SSet.{1}) ⟶ UF.obj (Δ[1] : SSet.{0}) where
  app _ := TypeCat.ofHom fun x => ULift.up (ULift.up x.down)
  naturality _ _ _ := rfl

variable {X Y : SSet.{0}} {f g : X ⟶ Y}

/-- **The lifted homotopy.** -/
def uliftHtpy (H : SSet.Homotopy f g) : UF.obj X ⊗ Δ[1] ⟶ UF.obj Y :=
  (UF.obj X ◁ stdUp) ≫ (StableAdams.ArithmeticFractureSquare.DiskSphere.uliftTensorIso X Δ[1]).inv ≫ UF.map H.h

theorem ι₀_stdUp : SSet.ι₀ ≫ (UF.obj X ◁ stdUp) ≫ (StableAdams.ArithmeticFractureSquare.DiskSphere.uliftTensorIso X Δ[1]).inv =
    UF.map (SSet.ι₀ (X := X)) := rfl

theorem ι₁_stdUp : SSet.ι₁ ≫ (UF.obj X ◁ stdUp) ≫ (StableAdams.ArithmeticFractureSquare.DiskSphere.uliftTensorIso X Δ[1]).inv =
    UF.map (SSet.ι₁ (X := X)) := rfl

theorem uliftHtpy_ι₀ (H : SSet.Homotopy f g) : SSet.ι₀ ≫ uliftHtpy H = UF.map f := by
  rw [uliftHtpy, ← Category.assoc, ← Category.assoc, Category.assoc SSet.ι₀, ι₀_stdUp, ← Functor.map_comp, H.h₀]

theorem uliftHtpy_ι₁ (H : SSet.Homotopy f g) : SSet.ι₁ ≫ uliftHtpy H = UF.map g := by
  rw [uliftHtpy, ← Category.assoc, ← Category.assoc, Category.assoc SSet.ι₁, ι₁_stdUp, ← Functor.map_comp, H.h₁]

/-- The identity internal functor along an equality of continuous internal categories. -/
def catCast {A B : ContArrowCat.{0}} (h : A = B) : ContArrowFunctor A B := by
  subst h; exact ContArrowFunctor.id A

theorem catCast_singNerveMap {A B : ContArrowCat.{0}} (h : A = B) :
    (catCast h).singNerveMap = eqToHom (congrArg ContArrowCat.singNerve h) := by
  subst h; exact ContArrowFunctor.singNerveMap_id

end StableAdams.SectionedFibrationClassification.FracQ
