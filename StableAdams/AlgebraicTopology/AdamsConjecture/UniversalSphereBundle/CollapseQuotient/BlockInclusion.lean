module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
import Mathlib.CategoryTheory.Countable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid inclusions and preimages of ranges

* `rigidInclGL_refl`: the rigid inclusion `E_A ⟶ E_A` of a block into itself is the identity;
* `range_le_preimage` (generic): for maps of simplicial sets `f : X ⟶ Y`, `g : Y ⟶ Z`, if the range
  of `f ≫ g` lies in a subcomplex `C` of `Z`, then the range of `f` lies in the preimage of `C`
  under `g`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ)

theorem rigidInclGL_refl (A : Finset (Fin n)) : rigidInclGL (I := I) (subset_refl A) = 𝟙 _ :=
  actBar_ext _ _ (fun _ _ _ => Prod.ext (funext fun _ => Subtype.ext rfl) rfl) (fun _ _ _ => rfl)

variable {I}

variable (I)

theorem range_le_preimage {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {B : Y.Subcomplex} {C : Z.Subcomplex}
    (h : SSet.Subcomplex.range (f ≫ g) ≤ C) (hB : B = SSet.Subcomplex.range f) : B ≤ C.preimage g := by
  subst hB
  rintro k _ ⟨x, rfl⟩
  exact h _ ⟨x, rfl⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
