module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLift
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GammaLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the cross-index lifts on straightened sources

Over three index categories, for composable lifts `(x, y, x₁)` from `c` to `c'` and `(x', y', x₁')` from `c'` to `c''`:

* `midLift_comp`, **`hatLift_comp`**: the lift of the composite is the composite of the lifts;
* `midLift_id`, **`hatLift_id`**: the lift of identities is the identity.

These are the functoriality laws of the straightened-source lifts.
-/

open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

universe w v w' v' w'' v'' u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {C : Type w} [Category.{v} C] {C' : Type w'} [Category.{v'} C'] {C'' : Type w''} [Category.{v''} C'']
  {X Y₀ X₁ : C ⥤ SSet.{u}} {X' Y₀' X₁' : C' ⥤ SSet.{u}} {X'' Y₀'' X₁'' : C'' ⥤ SSet.{u}}
  (f₀ : X ⟶ Y₀) (f₀' : X' ⟶ Y₀') (f₀'' : X'' ⟶ Y₀'') (g₀ : X₁ ⟶ Y₀) (g₀' : X₁' ⟶ Y₀') (g₀'' : X₁'' ⟶ Y₀'')
  {c : C} {c' : C'} {c'' : C''}
  (x : X.obj c ⟶ X'.obj c') (y : Y₀.obj c ⟶ Y₀'.obj c') (sqf : x ≫ f₀'.app c' = f₀.app c ≫ y)
  (z : X₁.obj c ⟶ X₁'.obj c') (sqg : z ≫ g₀'.app c' = g₀.app c ≫ y)
  (x' : X'.obj c' ⟶ X''.obj c'') (y' : Y₀'.obj c' ⟶ Y₀''.obj c'') (sqf' : x' ≫ f₀''.app c'' = f₀'.app c' ≫ y')
  (z' : X₁'.obj c' ⟶ X₁''.obj c'') (sqg' : z' ≫ g₀''.app c'' = g₀'.app c' ≫ y')

theorem sq_comp {P Q R : SSet.{u}} {P' Q' R' : SSet.{u}} {a : P ⟶ Q} {a' : Q ⟶ R} {b : P' ⟶ Q'} {b' : Q' ⟶ R'}
    {u₁ : P ⟶ P'} {u₂ : Q ⟶ Q'} {u₃ : R ⟶ R'} (h : a ≫ u₂ = u₁ ≫ b) (h' : a' ≫ u₃ = u₂ ≫ b') :
    (a ≫ a') ≫ u₃ = u₁ ≫ (b ≫ b') := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

theorem midLift_comp :
    midLift f₀ f₀' x y sqf ≫ midLift f₀' f₀'' x' y' sqf' =
      midLift f₀ f₀'' (x ≫ x') (y ≫ y') (sq_comp sqf sqf') := by
  change ffd.Z.map _ ≫ ffd.Z.map _ = ffd.Z.map _
  rw [← Functor.map_comp]
  rfl

/-- **The lift of a composite is the composite of the lifts.** -/
theorem hatLift_comp :
    hatLift f₀ f₀' x y sqf g₀ g₀' z sqg ≫ hatLift f₀' f₀'' x' y' sqf' g₀' g₀'' z' sqg' =
      hatLift f₀ f₀'' (x ≫ x') (y ≫ y') (sq_comp sqf sqf') g₀ g₀'' (z ≫ z') (sq_comp sqg sqg') := by
  apply hat_ext
  · rw [Category.assoc, hatLift_pr, ← Category.assoc, hatLift_pr, Category.assoc, midLift_comp, hatLift_pr]
  · rw [Category.assoc, hatLift_j, ← Category.assoc, hatLift_j, Category.assoc, hatLift_j]

theorem midLift_id : midLift f₀ f₀ (𝟙 (X.obj c)) (𝟙 (Y₀.obj c)) (by simp) = 𝟙 _ := by
  change ffd.Z.map _ = 𝟙 _
  rw [← ffd.Z.map_id]
  rfl

/-- **The lift of identities is the identity.** -/
theorem hatLift_id :
    hatLift f₀ f₀ (𝟙 (X.obj c)) (𝟙 (Y₀.obj c)) (by simp) g₀ g₀ (𝟙 (X₁.obj c)) (by simp) = 𝟙 _ := by
  apply hat_ext
  · rw [hatLift_pr, midLift_id, Category.comp_id, Category.id_comp]
  · rw [hatLift_j, Category.comp_id, Category.id_comp]

end StableAdams.ArithmeticFractureSquare.ModP.Et
