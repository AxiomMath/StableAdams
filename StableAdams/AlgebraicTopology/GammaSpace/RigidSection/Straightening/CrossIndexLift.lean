module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cross-index lifts on the straightened source

For one straightening step over two index categories — `f₀ : X ⟶ Y₀`, `g₀ : X₁ ⟶ Y₀` over `C` and
`f₀' : X' ⟶ Y₀'`, `g₀' : X₁' ⟶ Y₀'` over `C'` — objects `c`, `c'`, and maps `x`, `y`, `x₁` of the values with
`x ≫ f₀' = f₀ ≫ y` and `x₁ ≫ g₀' = g₀ ≫ y` (e.g. the Γ-lifts of the rows between the grades `I` and `d I`):

* `midLift`: the functorial factorization `ffd.Z` applied to the arrow map `(x, y)`, with `iM_midLift`, `midLift_qM`;
* **`hatLift`**: the induced map of straightened sources `X̂(c) ⟶ X̂'(c')` through the pullback-evaluation isomorphisms;
* **`hatLift_j`**, **`hatLift_pr`**: it commutes with `j` (with `x₁`) and with the projections (with `midLift`).
-/

open CategoryTheory Limits

noncomputable section

universe w v w' v' u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

variable {C : Type w} [Category.{v} C] {C' : Type w'} [Category.{v'} C']
  {X Y₀ : C ⥤ SSet.{u}} {X' Y₀' : C' ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (f₀' : X' ⟶ Y₀') {c : C} {c' : C'}
  (x : X.obj c ⟶ X'.obj c') (y : Y₀.obj c ⟶ Y₀'.obj c') (sqf : x ≫ f₀'.app c' = f₀.app c ≫ y)

/-- **The lift on the middle objects** of the functorial factorizations. -/
def midLift : (mid f₀).obj c ⟶ (mid f₀').obj c' :=
  ffd.Z.map (Arrow.homMk (f := (arrowF f₀).obj c) (g := (arrowF f₀').obj c') x y sqf)

theorem iM_midLift : (iM f₀).app c ≫ midLift f₀ f₀' x y sqf = x ≫ (iM f₀').app c' :=
  (ffd.i.naturality (Arrow.homMk (f := (arrowF f₀).obj c) (g := (arrowF f₀').obj c') x y sqf)).symm

theorem midLift_qM : midLift f₀ f₀' x y sqf ≫ (qM f₀').app c' = (qM f₀).app c ≫ y :=
  ffd.p.naturality (Arrow.homMk (f := (arrowF f₀).obj c) (g := (arrowF f₀').obj c') x y sqf)

variable {X₁ : C ⥤ SSet.{u}} {X₁' : C' ⥤ SSet.{u}} (g₀ : X₁ ⟶ Y₀) (g₀' : X₁' ⟶ Y₀')
  (x₁ : X₁.obj c ⟶ X₁'.obj c') (sqg : x₁ ≫ g₀'.app c' = g₀.app c ≫ y)

/-- **The lift on the straightened sources.** -/
def hatLift : (hat f₀ g₀).obj c ⟶ (hat f₀' g₀').obj c' :=
  (pullbackObjIso (qM f₀) g₀ c).hom ≫
    pullback.lift (pullback.fst _ _ ≫ midLift f₀ f₀' x y sqf) (pullback.snd _ _ ≫ x₁)
      (by rw [Category.assoc, midLift_qM, ← Category.assoc, pullback.condition, Category.assoc,
            Category.assoc, sqg]) ≫
    (pullbackObjIso (qM f₀') g₀' c').inv

theorem hatLift_j :
    hatLift f₀ f₀' x y sqf g₀ g₀' x₁ sqg ≫ (jM f₀' g₀').app c' = (jM f₀ g₀).app c ≫ x₁ := by
  simp only [hatLift, Category.assoc, pullbackObjIso_inv_comp_snd, pullback.lift_snd]
  rw [← Category.assoc, pullbackObjIso_hom_comp_snd]

theorem hatLift_pr :
    hatLift f₀ f₀' x y sqf g₀ g₀' x₁ sqg ≫ (prM f₀' g₀').app c' = (prM f₀ g₀).app c ≫ midLift f₀ f₀' x y sqf := by
  simp only [hatLift, Category.assoc, pullbackObjIso_inv_comp_fst, pullback.lift_fst]
  rw [← Category.assoc, pullbackObjIso_hom_comp_fst]

end StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
