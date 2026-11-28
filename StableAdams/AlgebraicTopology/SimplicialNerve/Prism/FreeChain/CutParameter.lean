module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {P : Type u} [Preorder P] (F : Pᵒᵖ ⥤ SimplexCategory)

/-- Read the first vertex of a later simplex in the starting simplex of a
contravariant chain. -/
def mayCotensorFirstVertex {a b : P} (hab : a ≤ b) :
    Fin ((F.obj (op a)).len + 1) :=
  (F.map (homOfLE hab).op).toOrderHom 0

theorem mayCotensorFirstVertex_factor {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    mayCotensorFirstVertex F (hab.trans hbc) =
      (F.map (homOfLE hab).op).toOrderHom (mayCotensorFirstVertex F hbc) := by
  have comp : F.map (homOfLE (hab.trans hbc)).op =
      F.map (homOfLE hbc).op ≫ F.map (homOfLE hab).op := by
    rw [← F.map_comp]
    apply congrArg F.map
    exact Subsingleton.elim _ _
  exact congrArg (fun f : F.obj (op c) ⟶ F.obj (op a) => f.toOrderHom 0) comp

@[simp]
theorem mayCotensorFirstVertex_start (a : P) :
    mayCotensorFirstVertex F (le_refl a) = 0 := by
  have eq : (homOfLE (le_refl a)).op = 𝟙 (op a) := Subsingleton.elim _ _
  unfold mayCotensorFirstVertex
  rw [eq, F.map_id]
  rfl

/-- Later first vertices restrict monotonically into the starting simplex. -/
def mayCotensorFirstVertexOrderHom (a : P) :
    Set.Ici a →o Fin ((F.obj (op a)).len + 1) where
  toFun b := mayCotensorFirstVertex F b.property
  monotone' := by
    intro b c h
    change mayCotensorFirstVertex F b.property ≤ mayCotensorFirstVertex F c.property
    have hbc : b.val ≤ c.val := h
    rw [show mayCotensorFirstVertex F c.property =
      (F.map (homOfLE b.property).op).toOrderHom (mayCotensorFirstVertex F hbc) from
      mayCotensorFirstVertex_factor F b.property hbc]
    exact (F.map (homOfLE b.property).op).toOrderHom.monotone (Fin.zero_le _)

/-- A selection of later cut positions in the chain determines a simplex of
evaluation parameters in the starting simplex. -/
def mayCotensorCutParameter (a : P) {n : ℕ} (cuts : Fin (n+1) →o Set.Ici a) :
    ⦋n⦌ ⟶ F.obj (op a) :=
  SimplexCategory.Hom.mk ((mayCotensorFirstVertexOrderHom F a).comp cuts)

theorem mayCotensorCutParameter_precomp (a : P) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (cuts : Fin (n+1) →o Set.Ici a) :
    θ ≫ mayCotensorCutParameter F a cuts =
      mayCotensorCutParameter F a (cuts.comp θ.toOrderHom) := by
  ext i
  rfl

def mayCotensorCutTailInclusion {a b : P} (hab : a ≤ b) : Set.Ici b →o Set.Ici a where
  toFun c := ⟨c.val, hab.trans c.property⟩
  monotone' := fun _ _ h => h

/-- A tail parameter, restricted along the intervening simplex operator,
is the same parameter read in the starting simplex. -/
theorem mayCotensorCutParameter_restrict {a b : P} (hab : a ≤ b) {n : ℕ}
    (cuts : Fin (n+1) →o Set.Ici b) :
    mayCotensorCutParameter F a ((mayCotensorCutTailInclusion hab).comp cuts) =
      mayCotensorCutParameter F b cuts ≫ F.map (homOfLE hab).op := by
  ext i
  exact congrArg Fin.val (mayCotensorFirstVertex_factor F hab (cuts i).property)

/-- Read the dimensions and simplex arrows of the actual subdivision chain. -/
abbrev mayCotensorDimensionChain {K : SSet.{u}} {q : ℕ}
    (c : ComposableArrows (simplexCategoryOf K) q) : (Fin (q+1))ᵒᵖ ⥤ SimplexCategory :=
  (c ⋙ (ULiftHom.down : simplexCategoryOf K ⥤ K.Elements) ⋙ CategoryOfElements.π K).leftOp

end StableAdams.EvenPicardSpectrum.MayRectification
