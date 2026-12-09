module

public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The affine monad preserves simplicial homotopies and Kan equivalences

For a commutative ring `R` let `A_R` be the affine free-module monad acting degreewise on
simplicial sets (`StableAdams.ArithmeticFractureSquare.Affine.simplicialMonad R`). A homotopy `H : X ⊗ Δ[1] ⟶ Y`
extends to the *affine homotopy*
`A_R X ⊗ Δ[1] --1 ◁ η--> A_R X ⊗ A_R Δ[1] --m--> A_R (X ⊗ Δ[1]) --A_R H--> A_R Y`,
which on `(a, t)` is `Σₓ aₓ [H(x, t)]`, and whose endpoints are `A_R` of the endpoints of `H`.
Hence `A_R` preserves simplicial homotopies (also along finite zigzags), simplicial homotopy
equivalences, and therefore (by the Whitehead theorem for the Kan–Quillen model structure,
applied with the fixed product cylinder) weak equivalences between Kan complexes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra
  Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare

namespace AffineMonadHomotopy

open _root_.StableAdams.ArithmeticFractureSquare.Affine

section TypeLevel

variable {R : Type u} [CommRing R]

theorem pair_single_one_right {X Y : Type u} (a : X →₀ R) (y : Y) :
    pair a (single y (1 : R)) = mapDomain (fun x => (x, y)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [pair_zero_left]
  | add a a' ha ha' => rw [pair_add_left, ha, ha', mapDomain_add]
  | single x c => rw [pair_single, mul_one, mapDomain_single]

/-- `m(a, [y]) = Σₓ aₓ [(x, y)]`. -/
theorem mprod_unit_right {X Y : Type u} (a : A R X) (y : Y) :
    mprod a (unit (R := R) y) = Amap (fun x => (x, y)) a :=
  Subtype.ext (pair_single_one_right a.1 y)

end TypeLevel

open _root_.StableAdams.ArithmeticFractureSquare.Affine StableAdams.SectionedFibrationClassification.SimpWeak StableAdams.GammaSpaceHomotopyTheory SSet

variable (R : Type u) [CommRing R]

/-- The affine monad on simplicial sets, as an endofunctor. -/
abbrev T : SSet.{u} ⥤ SSet.{u} := (simplicialMonad R).toFunctor

variable {R}

/-- **The affine extension of a homotopy** `H : X ⊗ Δ[1] ⟶ Y`:
`A_R X ⊗ Δ[1] --1 ◁ η--> A_R X ⊗ A_R Δ[1] --m--> A_R (X ⊗ Δ[1]) --A_R H--> A_R Y`. -/
def affineHomotopy {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) : (T R).obj X ⊗ Δ[1] ⟶ (T R).obj Y :=
  (T R).obj X ◁ (simplicialMonad R).η.app Δ[1] ≫
    Functor.LaxMonoidal.μ (T R) X Δ[1] ≫ (T R).map H

/-- The formula: `(a, t) ↦ Σₓ aₓ [H(x, t)]`, i.e. `A_R H (m(a, [t]))`. -/
theorem affineHomotopy_app {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (a : A R (X.obj n)) (t : (Δ[1] : SSet.{u}).obj n) :
    (affineHomotopy H).app n (a, t) = Amap (H.app n) (mprod a (unit (R := R) t)) := rfl

/-- The affine extension restricted along a constant section `X ⟶ X ⊗ Δ[1]`. -/
theorem lift_const_affineHomotopy {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 ((T R).obj X)) (const v) ≫ affineHomotopy H =
      (T R).map (lift (𝟙 X) (const v) ≫ H) := by
  ext n a
  exact (congrArg (Amap (H.app n)) (mprod_unit_right (R := R) (X := X.obj n) a _)).trans
    (Amap_comp _ _ a).symm

/-- **Endpoint `0`**: `ι₀ ≫ affineHomotopy H = A_R (ι₀ ≫ H)`. -/
theorem ι₀_affineHomotopy {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    ι₀ ≫ affineHomotopy H = (T R).map (ι₀ ≫ H) :=
  lift_const_affineHomotopy H _

/-- **Endpoint `1`**: `ι₁ ≫ affineHomotopy H = A_R (ι₁ ≫ H)`. -/
theorem ι₁_affineHomotopy {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    ι₁ ≫ affineHomotopy H = (T R).map (ι₁ ≫ H) :=
  lift_const_affineHomotopy H _

/-- **`A_R` carries simplicial homotopies to simplicial homotopies.** -/
def mapHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy ((T R).map f) ((T R).map g) where
  h := affineHomotopy H.h
  h₀ := by rw [ι₀_affineHomotopy, H.h₀]; rfl
  h₁ := by rw [ι₁_affineHomotopy, H.h₁]; rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

@[simp]
theorem mapHomotopy_h {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (mapHomotopy (R := R) H).h = affineHomotopy H.h := rfl

/-! ### Simplicial homotopy equivalences -/

/-- **Strict simplicial homotopy equivalences are preserved**: homotopies
`f ≫ g ≃ 𝟙` and `g ≫ f ≃ 𝟙` extend to homotopies `A f ≫ A g ≃ 𝟙` and `A g ≫ A f ≃ 𝟙`. -/
def mapHomotopyEquiv {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (hgf : SSet.Homotopy (f ≫ g) (𝟙 X)) (hfg : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    SSet.Homotopy ((T R).map f ≫ (T R).map g) (𝟙 ((T R).obj X)) ×
      SSet.Homotopy ((T R).map g ≫ (T R).map f) (𝟙 ((T R).obj Y)) := by
  refine ⟨?_, ?_⟩
  · have H := mapHomotopy (R := R) hgf
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at H
  · have H := mapHomotopy (R := R) hfg
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at H

/-! ### Weak equivalences between Kan complexes -/

section Kan

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open SSet.modelCategoryQuillen

/-- A left homotopy on the fixed product cylinder is a simplicial homotopy. -/
def homotopyOfProductCylinder {X Y : SSet.{u}}
    {f g : X ⟶ Y} (H : (SimplicialModel.productCylinder X).LeftHomotopy f g) :
    SSet.Homotopy f g where
  h := H.h
  h₀ := H.h₀
  h₁ := H.h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Whitehead with the fixed product cylinder.** A Kan–Quillen weak equivalence between Kan
complexes has a homotopy inverse, with both homotopies given on the product cylinder
`· ⊗ Δ[1]`. -/
theorem exists_homotopyInverse_of_isWeakEquivalence {X Y : SSet.{u}} [KanComplex X]
    [KanComplex Y] (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y)) := by
  have : WeakEquivalence f := (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff f).2 hf
  have cX : IsCofibrant X := cofibration_of_mono _
  have cY : IsCofibrant Y := cofibration_of_mono _
  obtain ⟨g, h₁, h₂⟩ := LeftHomotopyClass.whitehead f
  exact ⟨g, ⟨homotopyOfProductCylinder (h₁.leftHomotopy _)⟩,
    ⟨homotopyOfProductCylinder (h₂.leftHomotopy _)⟩⟩

/-- **`A_R` preserves weak equivalences between Kan complexes** (any commutative ring `R`, no
basepoint or nonemptiness hypotheses): Whitehead gives a simplicial homotopy inverse on the fixed
product cylinder, the affine extensions of both homotopies make `A_R f` a simplicial homotopy
equivalence, and simplicial homotopy equivalences are weak equivalences. -/
theorem isWeakEquivalence_map_of_kan {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    (hf : SSetW.IsWeakEquivalence f) : SSetW.IsWeakEquivalence ((T R).map f) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopyInverse_of_isWeakEquivalence f hf
  obtain ⟨K₁, K₂⟩ := mapHomotopyEquiv (R := R) H₁ H₂
  exact (StableAdams.SectionedFibrationClassification.simplicial_homotopy_equivalence_weak _ _ (SimpHomotopic.of_homotopy K₁)
    (SimpHomotopic.of_homotopy K₂)).1

end Kan

/-! ### Package -/

end AffineMonadHomotopy

end StableAdams.ArithmeticFractureSquare
