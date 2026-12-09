module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GammaLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the cross-index lifts on straightened sources; raising and lowering for rigid sections

* `midLift_natural`, **`hatLift_natural`**: for maps `φ : c₁ ⟶ c₂` in `C` and `ψ : c₁' ⟶ c₂'` in `C'` and lifts at
  both pairs commuting with `φ`, `ψ`, the lifts on the middle objects and on the straightened sources commute with
  `(mid).map` and `(hat).map`;
* **`hatLiftRig_raise`**, **`hatLiftRig_lower`**: the Γ-lift of the straightened rigid sections of a one-step zigzag of
  Γ-spaces with rigid sections satisfies the `RigS` raising and lowering squares (from those of `A`, `B`, `D`) — the
  `lift_raise` / `lift_lower` fields of a rigid-section structure on `X̂`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.SectionedFibrationClassification

noncomputable section

universe w v w' v' u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

section Generic

variable {C : Type w} [Category.{v} C] {C' : Type w'} [Category.{v'} C']
  {X Y₀ : C ⥤ SSet.{u}} {X' Y₀' : C' ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (f₀' : X' ⟶ Y₀') {c₁ c₂ : C} {c₁' c₂' : C'}
  (φ : c₁ ⟶ c₂) (ψ : c₁' ⟶ c₂')
  (x₁ : X.obj c₁ ⟶ X'.obj c₁') (y₁ : Y₀.obj c₁ ⟶ Y₀'.obj c₁') (sqf₁ : x₁ ≫ f₀'.app c₁' = f₀.app c₁ ≫ y₁)
  (x₂ : X.obj c₂ ⟶ X'.obj c₂') (y₂ : Y₀.obj c₂ ⟶ Y₀'.obj c₂') (sqf₂ : x₂ ≫ f₀'.app c₂' = f₀.app c₂ ≫ y₂)
  (hx : X.map φ ≫ x₂ = x₁ ≫ X'.map ψ) (hy : Y₀.map φ ≫ y₂ = y₁ ≫ Y₀'.map ψ)

include hx hy in
theorem midLift_natural :
    (mid f₀).map φ ≫ midLift f₀ f₀' x₂ y₂ sqf₂ = midLift f₀ f₀' x₁ y₁ sqf₁ ≫ (mid f₀').map ψ := by
  change ffd.Z.map _ ≫ ffd.Z.map _ = ffd.Z.map _ ≫ ffd.Z.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Arrow.hom_ext
  · exact hx
  · exact hy

variable {X₁ : C ⥤ SSet.{u}} {X₁' : C' ⥤ SSet.{u}} (g₀ : X₁ ⟶ Y₀) (g₀' : X₁' ⟶ Y₀')
  (z₁ : X₁.obj c₁ ⟶ X₁'.obj c₁') (sqg₁ : z₁ ≫ g₀'.app c₁' = g₀.app c₁ ≫ y₁)
  (z₂ : X₁.obj c₂ ⟶ X₁'.obj c₂') (sqg₂ : z₂ ≫ g₀'.app c₂' = g₀.app c₂ ≫ y₂)
  (hz : X₁.map φ ≫ z₂ = z₁ ≫ X₁'.map ψ)

include hx hy hz in
/-- **The lifts on straightened sources are natural.** -/
theorem hatLift_natural :
    (hat f₀ g₀).map φ ≫ hatLift f₀ f₀' x₂ y₂ sqf₂ g₀ g₀' z₂ sqg₂ =
      hatLift f₀ f₀' x₁ y₁ sqf₁ g₀ g₀' z₁ sqg₁ ≫ (hat f₀' g₀').map ψ := by
  apply hat_ext
  · rw [Category.assoc, hatLift_pr, ← Category.assoc, (prM f₀ g₀).naturality, Category.assoc,
      midLift_natural f₀ f₀' φ ψ x₁ y₁ sqf₁ x₂ y₂ sqf₂ hx hy, Category.assoc, (prM f₀' g₀').naturality,
      ← Category.assoc, ← Category.assoc, hatLift_pr, Category.assoc]
  · rw [Category.assoc, hatLift_j, ← Category.assoc, (jM f₀ g₀).naturality, Category.assoc, hz,
      Category.assoc, (jM f₀' g₀').naturality, ← Category.assoc, ← Category.assoc, hatLift_j, Category.assoc]

end Generic

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) {m n : ℕ}
  (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)

/-- **Raising square for the Γ-lift of the straightened sections.** -/
theorem hatLiftRig_raise {U V : RS m} (h : U.carrier ⊆ V.carrier) :
    (hat (secNat f₀ m I) (secNat g₀ m I)).map (incl h) ≫ hatLiftRig f₀ g₀ d I V =
      hatLiftRig f₀ g₀ d I U ≫
        (hat (secNat f₀ n (MonoidGamma.push d I)) (secNat g₀ n _)).map (incl (rigidImage_mono h)) :=
  hatLift_natural _ _ _ _ _ _ _ _ _ _ (A.X.lift_raise d I h) (B.X.lift_raise d I h) _ _ _ _ _ _
    (D.X.lift_raise d I h)

/-- **Lowering square for the Γ-lift of the straightened sections.** -/
theorem hatLiftRig_lower {U V : RS m} (h : V.carrier ⊆ U.carrier) :
    (hat (secNat f₀ m I) (secNat g₀ m I)).map (retr h) ≫ hatLiftRig f₀ g₀ d I V =
      hatLiftRig f₀ g₀ d I U ≫
        (hat (secNat f₀ n (MonoidGamma.push d I)) (secNat g₀ n _)).map (retr (rigidImage_mono h)) :=
  hatLift_natural _ _ _ _ _ _ _ _ _ _ (A.X.lift_lower d I h) (B.X.lift_lower d I h) _ _ _ _ _ _
    (D.X.lift_lower d I h)

end StableAdams.ArithmeticFractureSquare.ModP.Et
