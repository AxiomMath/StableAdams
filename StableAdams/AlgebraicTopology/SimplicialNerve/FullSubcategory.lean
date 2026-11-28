module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The full simplicial subset on a class of vertices

For a simplicial set `X` and a class `S` of vertices, `fullSub S` is the **full simplicial subset**
of `X` on `S`: the simplices all of whose vertices lie in `S`. Any map into `X` whose vertices land
in `S` factors through `fullSub S` (`fullSub_lift`, `fullSub_lift_ι`). For a simplicial category
`C` and a class `P` of objects, `PV` is the class of vertices of `N_hc C` whose object (`vob`)
lies in `P`.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveFullSubcategory

section Full

variable {X : SSet.{u}}

/-- The `i`-th vertex of a simplex. -/
abbrev vtx {n : SimplexCategoryᵒᵖ} (σ : X.obj n) (i : Fin (n.unop.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ

lemma vtx_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (σ : X.obj n) (i : Fin (m.unop.len + 1)) :
    vtx (X.map f σ) i = vtx σ (f.unop.toOrderHom i) := by
  change (X.map f ≫ X.map _) σ = _
  rw [← X.map_comp]
  rfl

/-- **The full simplicial subset of `X` on the vertex class `S`.** -/
def fullSub (S : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj n := {σ | ∀ i, S (vtx σ i)}
  map {n m} f σ hσ i := by
    rw [vtx_map]
    exact hσ _

lemma mem_fullSub (S : X _⦋0⦌ → Prop) {n : SimplexCategoryᵒᵖ} (σ : X.obj n) :
    σ ∈ (fullSub S).obj n ↔ ∀ i, S (vtx σ i) := Iff.rfl

variable {Y : SSet.{u}}

lemma vtx_app (g : Y ⟶ X) {n : SimplexCategoryᵒᵖ} (σ : Y.obj n) (i : Fin (n.unop.len + 1)) :
    vtx (g.app n σ) i = g.app _ (vtx σ i) :=
  (NatTrans.naturality_apply g _ σ).symm

/-- A map whose vertices land in `S` has image in `fullSub S`. -/
lemma range_le_fullSub (S : X _⦋0⦌ → Prop) (g : Y ⟶ X) (hg : ∀ y : Y _⦋0⦌, S (g.app _ y)) :
    Subfunctor.range g ≤ fullSub S := by
  rintro n _ ⟨σ, rfl⟩ i
  rw [vtx_app]
  exact hg _

/-- **The factorization through the full simplicial subset.** -/
def fullSub_lift (S : X _⦋0⦌ → Prop) (g : Y ⟶ X) (hg : ∀ y : Y _⦋0⦌, S (g.app _ y)) :
    Y ⟶ (fullSub S : SSet.{u}) :=
  SSet.Subcomplex.lift g (range_le_fullSub S g hg)

@[reassoc]
lemma fullSub_lift_ι (S : X _⦋0⦌ → Prop) (g : Y ⟶ X) (hg : ∀ y : Y _⦋0⦌, S (g.app _ y)) :
    fullSub_lift S g hg ≫ (fullSub S).ι = g := rfl

end Full

section Hc

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (P : ObjectProperty C)

/-- The object of a vertex of `N_hc C`. -/
abbrev vob (x : (SimplicialNerve C) _⦋0⦌) : C := StableAdams.SectionedFibrationClassification.CoherentMapRes.vo (O := C) x

lemma vob_vtx {n : SimplexCategoryᵒᵖ} (σ : (SimplicialNerve C).obj n) (i : Fin (n.unop.len + 1)) :
    vob (vtx σ i) = σ.obj ⟨ULift.up i⟩ := rfl

/-- The vertex class of `N_hc C` of objects in `P`. -/
abbrev PV : (SimplicialNerve C) _⦋0⦌ → Prop := fun x => P (vob x)

variable {P}

variable (P)

variable {P}

end Hc

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveFullSubcategory
