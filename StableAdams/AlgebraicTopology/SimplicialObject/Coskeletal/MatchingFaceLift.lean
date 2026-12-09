module

public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.FaceLabelGluing
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The faces of the matching object of the coskeleton

Let `W` be a simplicial object of a category `D` in which the right Kan extensions along
`(Truncated.inclusion n).op` are pointwise. The matching object `(cosk n W)_{n+1}` is the limit of
`W` over the maps `⦋m⦌ ⟶ ⦋n + 1⦌` with `m ≤ n`. Each such map misses a vertex and so factors
through a face.

* `coskFace n W i : (cosk n W)_{n+1} ⟶ W_n`: the `i`-th face of the matching object;
* **`unit_comp_coskFace`**: the matching map `W_{n+1} ⟶ (cosk n W)_{n+1}` has faces `δ_i`.
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {D : Type u} [Category.{v} D] (n : ℕ) (W : SimplicialObject D)

/-- Every map `⦋m⦌ ⟶ ⦋n + 1⦌` with `m ≤ n` misses a vertex. -/
lemma exists_misses {m : ℕ} (hm : m ≤ n) (α : ⦋m⦌ ⟶ ⦋n + 1⦌) : ∃ a, Misses α a := by
  by_contra h
  push_neg at h
  have hs : Function.Surjective α.toOrderHom := fun a => by
    obtain ⟨t, ht⟩ := not_forall.1 (h a)
    exact ⟨t, not_not.1 ht⟩
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at this
  omega

variable {W} {U : D}

/-- The labels `β ↦ w_a ≫ W(β)` of the faces. -/
abbrev mapLabels {m : ℕ} (w : Fin (n + 2) → (U ⟶ W _⦋n⦌)) :
    Fin (n + 2) → (⦋m⦌ ⟶ ⦋n⦌) → (U ⟶ W _⦋m⦌) :=
  fun a β => w a ≫ W.map β.op

variable (W) in
/-- The matching diagram. -/
abbrev matchDiag : StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op ⥤ D :=
  StructuredArrow.proj (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op ⋙
    (SimplicialObject.truncation n).obj W

/-- The map `⦋m⦌ ⟶ ⦋n + 1⦌` of an object of the matching diagram. -/
abbrev arr (f : StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op) :
    ⦋f.right.unop.obj.len⦌ ⟶ ⦋n + 1⦌ :=
  f.hom.unop

lemma arr_misses (f : StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op) :
    ∃ a, Misses (arr n f) a :=
  exists_misses n f.right.unop.property _

variable [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ D,
  (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]

/-- The face `⦋n⦌ ⟶ ⦋n + 1⦌` as an object of the matching diagram. -/
abbrev faceArrow (i : Fin (n + 2)) :
    StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op :=
  StructuredArrow.mk (Y := op (⟨⦋n⦌, by simp⟩ : SimplexCategory.Truncated n))
    ((δ i).op : op ⦋n + 1⦌ ⟶ (SimplexCategory.Truncated.inclusion n).op.obj
      (op (⟨⦋n⦌, by simp⟩ : SimplexCategory.Truncated n)))

variable (W) in
/-- **The faces of the matching object** `(cosk n W)_{n+1} ⟶ W_n`. -/
def coskFace (i : Fin (n + 2)) : ((SimplicialObject.cosk n).obj W).obj (op ⦋n + 1⦌) ⟶ W _⦋n⦌ :=
  ((SimplexCategory.Truncated.inclusion n).op.ranObjObjIsoLimit
    ((SimplicialObject.truncation n).obj W) (op ⦋n + 1⦌)).hom ≫ limit.π (matchDiag n W) (faceArrow n i)

variable (W) in
/-- **The matching map has faces `δ_i`.** -/
theorem unit_comp_coskFace (i : Fin (n + 2)) :
    ((SimplicialObject.coskAdj n).unit.app W).app (op ⦋n + 1⦌) ≫ coskFace n W i = W.δ i := by
  have h1 := ((SimplicialObject.coskAdj (C := D) n).unit.app W).naturality (δ i).op
  have h2 := congr_app ((SimplicialObject.coskAdj (C := D) n).left_triangle_components W)
    (op (⟨⦋n⦌, by simp⟩ : SimplexCategory.Truncated n))
  have h3 : (SimplicialObject.coskAdj (C := D) n).counit =
      (SimplexCategory.Truncated.inclusion n).op.ranCounit :=
    Functor.ranAdjunction_counit _ _
  rw [h3] at h2
  have h4 := Functor.ranObjObjIsoLimit_hom_π (SimplexCategory.Truncated.inclusion n).op
    ((SimplicialObject.truncation n).obj W) (op ⦋n + 1⦌) (faceArrow n i)
  refine (congrArg (_ ≫ ·) h4).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  exact h2

end SheafCech

end StableAdams.EtaleHomotopyType
