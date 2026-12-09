module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of graded permutative categories over a change of base

For `b : B' ⟶ B`, a map `P' ⟶ P` over `b` consists of maps `(Over.map b) X'ⁱ_s ⟶ Xⁱ_s`, `(Over.map b) G'_i ⟶ G_i`
in `Over B` (equivalently scheme maps of the underlying schemes lying over `b`), simplicial, and
compatible with the basepoints, the group laws, the actions, the tensors and the symmetry labels on
generalized points. For `b = 𝟙` and `P' = P` the identity is such a map; the Galois symmetries of a
system over `Spec ℂ` defined over `ℤ` are such maps over `Spec ρ`, and the integral comparison maps are
such maps over `Spec ℂ ⟶ Spec ℤ`.

* `BCHom b P' P`; `BCHom.bm x = (Over.map b).map x ≫ φ` on points;
* `BCHom.CommHom`: compatibility of two such maps with functors `F' : P' ⟶ Q'`, `F : P ⟶ Q`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B B' : Scheme.{0}} (b : B' ⟶ B)

/-- **A map of graded permutative categories over the change of base `b : B' ⟶ B`.** -/
structure BCHom (P' : GradedPermCat (Over B')) (P : GradedPermCat (Over B)) where
  /-- the object maps over `b` -/
  φX : ∀ i s, (Over.map b).obj ((P'.X i).obj s) ⟶ (P.X i).obj s
  φX_nat : ∀ i {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s'),
    (Over.map b).map ((P'.X i).map α) ≫ φX i s' = φX i s ≫ (P.X i).map α
  /-- the group maps over `b` -/
  φG : ∀ i, (Over.map b).obj (P'.G i) ⟶ P.G i
  one : ∀ i {T : Over B'}, (Over.map b).map (1 : T ⟶ P'.G i) ≫ φG i = 1
  mul : ∀ i {T : Over B'} (g h : T ⟶ P'.G i),
    (Over.map b).map (g * h) ≫ φG i = ((Over.map b).map g ≫ φG i) * ((Over.map b).map h ≫ φG i)
  pt : ∀ i s {T : Over B'}, (Over.map b).map (toUnit T ≫ P'.pt i s) ≫ φX i s = toUnit _ ≫ P.pt i s
  act : ∀ i s {T : Over B'} (x : T ⟶ (P'.X i).obj s) (g : T ⟶ P'.G i),
    (Over.map b).map (lift x g ≫ (P'.act i s).act) ≫ φX i s =
      lift ((Over.map b).map x ≫ φX i s) ((Over.map b).map g ≫ φG i) ≫ (P.act i s).act
  tX : ∀ i j s {T : Over B'} (x : T ⟶ (P'.X i).obj s) (y : T ⟶ (P'.X j).obj s),
    (Over.map b).map (lift x y ≫ P'.tX i j s) ≫ φX (i + j) s =
      lift ((Over.map b).map x ≫ φX i s) ((Over.map b).map y ≫ φX j s) ≫ P.tX i j s
  tG : ∀ i j {T : Over B'} (g : T ⟶ P'.G i) (h : T ⟶ P'.G j),
    (Over.map b).map (lift g h ≫ P'.tG i j) ≫ φG (i + j) =
      lift ((Over.map b).map g ≫ φG i) ((Over.map b).map h ≫ φG j) ≫ P.tG i j
  sig : ∀ i j s {T : Over B'} (x : T ⟶ (P'.X i).obj s) (y : T ⟶ (P'.X j).obj s),
    (Over.map b).map (lift x y ≫ P'.sig i j s) ≫ φG (i + j) =
      lift ((Over.map b).map x ≫ φX i s) ((Over.map b).map y ≫ φX j s) ≫ P.sig i j s

variable {b} {P' Q' : GradedPermCat (Over B')} {P Q : GradedPermCat (Over B)}

/-- Compatibility of maps over `b` with functors of graded permutative categories. -/
structure BCHom.CommHom (β : BCHom b P' P) (β₂ : BCHom b Q' Q) (F' : GradedPermCat.Hom P' Q')
    (F : GradedPermCat.Hom P Q) : Prop where
  fX : ∀ i s, (Over.map b).map ((F'.fX i).app s) ≫ β₂.φX i s = β.φX i s ≫ (F.fX i).app s
  fG : ∀ i, (Over.map b).map (F'.fG i) ≫ β₂.φG i = β.φG i ≫ F.fG i

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
