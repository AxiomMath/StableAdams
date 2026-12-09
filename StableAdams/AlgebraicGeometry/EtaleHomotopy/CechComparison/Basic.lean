module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Cofiltered
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.PosetModel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison maps from rigid hypercoverings to rigid Čech data

For a scheme `X` and a field `Ω`:

* `RigidHypercover.cover₀ : HRR(X) ⥤ RC(X)` sends a rigid hypercovering to its degree-`0` rigid
  cover of `X`;
* `RigidCover.cechType : RC(X) ⥤ SSet` is the rigid Čech type of a scheme: `π₀` of the Čech nerve
  of the total space `∐ₓ Uₓ ⟶ X`;
* `RigidHypercover.toCech : hyperType ⟶ cover₀ ⋙ cechType` is the natural map induced by the
  canonical map of a hypercovering to the Čech nerve of its degree-`0` term (the Čech-nerve
  adjunction), transported along the identification `W₀ ≅ ∐ₓ (A₀)ₓ`.

On homotopy limits this gives the comparison zigzag
`holim_{HRRₚ(X)} (hyperType ⋙ C) ⟶ holim_{HRRₚ(X)} (cover₀ ⋙ cechType ⋙ C) ⟵ holim_{RC(X)} (cechType ⋙ C)`.
No weak-equivalence or cofinality statement is made: neither the map to the Čech nerve nor the
restriction along `cover₀` gives a pro-equivalence by itself (Friedlander Prop. 8.2 and Artin–Mazur
8.16 need the actual pro-homotopy comparison).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

namespace RigidCover

/-- A map in `RC(X)` gives a map of arrows of total spaces over `X`. -/
def arrowHom {A B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X} (h : A ⟶ B) :
    Arrow.mk A.totalMap ⟶ Arrow.mk B.totalMap :=
  Arrow.homMk (StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom h) (𝟙 X) (by
    simp [StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom_totalMap])

variable (Ω X) in
/-- The total-space arrow functor `RC(X) ⥤ Arrow Sch`. -/
def arrowFunctor : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X ⥤ Arrow Scheme.{u} where
  obj A := Arrow.mk A.totalMap
  map h := arrowHom h
  map_id A := by
    ext
    · simp [arrowHom]
    · rfl
  map_comp f g := by
    ext
    · simp [arrowHom]
    · simp [arrowHom]

variable (Ω X) in
/-- **The rigid Čech type of a scheme**: `A ↦ π₀ N_X(∐ₓ Uₓ)`. -/
def cechType : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X ⥤ SSet.{u} :=
  arrowFunctor Ω X ⋙ SimplicialObject.cechNerve ⋙
    (Functor.whiskeringRight _ _ _).obj StableAdams.AlgebraicPermutativeCategories.pi0

end RigidCover

lemma HomOver.total_toHom {A B : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X}
    (φ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (𝟙 X) A B) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom φ.toHom = φ.total := by
  rw [← SimplicialRigidCover.total_ofHom]
  exact RigidCover.total_eq_of_eq rfl _ _

namespace RigidHypercover

variable (Ω X) in
/-- The degree-`0` rigid cover functor `HRR(X) ⥤ RC(X)`. -/
def cover₀ : RigidHypercover Ω X ⥤ StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X where
  obj R := R.A₀
  map φ := φ.h₀.toHom
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The augmented simplicial scheme of a rigid hypercovering. -/
def augmented (R : RigidHypercover Ω X) : SimplicialObject.Augmented Scheme.{u} where
  left := R.W ⋙ Over.forget X
  right := X
  hom := overAugmentation R.W

/-- The identification of the degree-`0` arrow with the total-space arrow. -/
def arrow₀ (R : RigidHypercover Ω X) :
    SimplicialObject.Augmented.toArrow.obj R.augmented ⟶ Arrow.mk R.A₀.totalMap :=
  Arrow.homMk R.e₀.hom (𝟙 X) (by
    change R.e₀.hom ≫ R.A₀.totalMap = (R.W.obj (op ⦋0⦌)).hom ≫ 𝟙 X
    rw [R.w₀, Category.comp_id])

/-- The map of a rigid hypercovering to the Čech nerve of its degree-`0` rigid cover. -/
def toCechNerve (R : RigidHypercover Ω X) :
    R.W ⋙ Over.forget X ⟶ (Arrow.mk R.A₀.totalMap).cechNerve :=
  ((SimplicialObject.cechNerveAdjunction.homEquiv _ _) R.arrow₀).left

/-- The induced map of augmented simplicial schemes. -/
def augmentedMap {R'' R : RigidHypercover Ω X} (φ : R'' ⟶ R) : R''.augmented ⟶ R.augmented where
  left := Functor.whiskerRight φ.f (Over.forget X)
  right := 𝟙 X
  w := by
    ext n
    simp [augmented, overAugmentation]

lemma arrow₀_naturality {R'' R : RigidHypercover Ω X} (φ : R'' ⟶ R) :
    SimplicialObject.Augmented.toArrow.map (augmentedMap φ) ≫ R.arrow₀ =
      R''.arrow₀ ≫ RigidCover.arrowHom ((cover₀ Ω X).map φ) := by
  ext
  · change (φ.f.app (op ⦋0⦌)).left ≫ R.e₀.hom =
      R''.e₀.hom ≫ StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom φ.h₀.toHom
    rw [HomOver.total_toHom, ← φ.hw₀, Iso.hom_inv_id_assoc]
  · change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
    rfl

lemma toCechNerve_naturality {R'' R : RigidHypercover Ω X} (φ : R'' ⟶ R) :
    Functor.whiskerRight φ.f (Over.forget X) ≫ R.toCechNerve =
      R''.toCechNerve ≫ Arrow.mapCechNerve (RigidCover.arrowHom ((cover₀ Ω X).map φ)) := by
  have h := congrArg (fun g => g.left)
    ((SimplicialObject.cechNerveAdjunction.homEquiv_naturality_left (augmentedMap φ)
      R.arrow₀).symm.trans (congrArg (SimplicialObject.cechNerveAdjunction.homEquiv _ _)
        (arrow₀_naturality φ) |>.trans
      (SimplicialObject.cechNerveAdjunction.homEquiv_naturality_right R''.arrow₀
        (RigidCover.arrowHom ((cover₀ Ω X).map φ)))))
  exact h

variable (Ω X) in
/-- **The comparison map from the rigid hypercover type to the rigid Čech type of the degree-`0`
cover**, natural on `HRR(X)`. -/
def toCech : hyperType Ω X ⟶ cover₀ Ω X ⋙ RigidCover.cechType Ω X where
  app R := Functor.whiskerRight R.toCechNerve StableAdams.AlgebraicPermutativeCategories.pi0
  naturality R'' R φ := by
    change Functor.whiskerRight (Functor.whiskerRight φ.f (Over.forget X)) StableAdams.AlgebraicPermutativeCategories.pi0 ≫
      Functor.whiskerRight R.toCechNerve StableAdams.AlgebraicPermutativeCategories.pi0 =
      Functor.whiskerRight R''.toCechNerve StableAdams.AlgebraicPermutativeCategories.pi0 ≫
        Functor.whiskerRight (Arrow.mapCechNerve
          (RigidCover.arrowHom ((cover₀ Ω X).map φ))) StableAdams.AlgebraicPermutativeCategories.pi0
    rw [← Functor.whiskerRight_comp, toCechNerve_naturality]
    exact Functor.whiskerRight_comp _ _ _

end RigidHypercover

/-! ### The holim comparison zigzag -/

variable (Ω X) in
/-- The homotopy-limit rigid Čech type of a scheme, `holim_{RC(X)} (cechType ⋙ C)`. -/
abbrev cechEtC (C : SSet.{u} ⥤ SSet.{u}) : SSet.{u + 1} :=
  (HoLim.holim (StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X)).obj (RigidCover.cechType Ω X ⋙ C)

variable (Ω X) in
/-- The middle term of the comparison zigzag over `HRRₚ(X)`. -/
abbrev midEtC (C : SSet.{u} ⥤ SSet.{u}) : SSet.{u + 1} :=
  (HoLim.holim (PointedRigidHypercover Ω X)).obj
    (ObjectProperty.ι _ ⋙ RigidHypercover.cover₀ Ω X ⋙ RigidCover.cechType Ω X ⋙ C)

end StableAdams.EtaleHomotopyType
