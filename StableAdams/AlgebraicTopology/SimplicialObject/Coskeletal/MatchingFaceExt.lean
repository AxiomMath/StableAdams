module

public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.MatchingFaceLift
import Mathlib.Tactic.Continuity.Init

@[expose] public section

/-!
# Maps into a matching object are determined by their faces

For the faces `coskFace n W i` of the matching object:

* `faceArrowHom`: every object of the matching diagram receives a map from the face through
  which it factors;
* **`coskFace_ext`**: two maps `U ⟶ (cosk n W)_{n+1}` with the same faces are equal.
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {D : Type u} [Category.{v} D] (n : ℕ) {W : SimplicialObject D}

/-- The map in the matching diagram from the face `a` to an object factoring through it. -/
def faceArrowHom (f : StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op)
    (a : Fin (n + 2)) (ha : Misses (arr n f) a) : faceArrow n a ⟶ f :=
  StructuredArrow.homMk (op (ObjectProperty.homMk (factor_δ (arr n f) a))) (by
    change ((δ a).op ≫ (factor_δ (arr n f) a).op) = f.hom
    rw [← op_comp, factor_δ_spec _ a ha]
    rfl)

variable [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ D,
  (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]

/-- **Maps into the matching object are determined by their faces.** -/
theorem coskFace_ext {U : D} (u v : U ⟶ ((SimplicialObject.cosk n).obj W).obj (op ⦋n + 1⦌))
    (h : ∀ i, u ≫ coskFace n W i = v ≫ coskFace n W i) : u = v := by
  let e := (SimplexCategory.Truncated.inclusion n).op.ranObjObjIsoLimit
    ((SimplicialObject.truncation n).obj W) (op ⦋n + 1⦌)
  suffices hs : u ≫ e.hom = v ≫ e.hom by simpa using congrArg (· ≫ e.inv) hs
  refine limit.hom_ext fun f => ?_
  obtain ⟨a, ha⟩ := arr_misses n f
  rw [← limit.w (matchDiag n W) (faceArrowHom n f a ha), ← Category.assoc, ← Category.assoc]
  congr 1
  exact (Category.assoc _ _ _).trans ((h a).trans (Category.assoc _ _ _).symm)

end SheafCech

end StableAdams.EtaleHomotopyType
