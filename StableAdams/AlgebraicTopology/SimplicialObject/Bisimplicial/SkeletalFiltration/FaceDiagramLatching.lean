module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.LatchingCube
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Boundary and product cubes are direct diagrams with mono latching maps

Over the subset lattice
`Finset (Fin (n+1))` of the vertex set of `Δ[n]`:

* `faceDiag n : S ↦ Δ[S]` (the face spanned by `S`; the empty subset gives the empty simplicial
  set); its latching map at `S`, `colim_{S' ⊊ S} Δ[S'] ⟶ Δ[S]`, is a monomorphism
  (`mono_faceLatchMap`), by the image description of simplices;
* for any diagram whose latching map at an object is mono, the product of the diagram with a
  fixed simplicial set `X` again has mono latching map there (`mono_desc_tensorRight`): products
  with `X` commute with colimits (`SSet` is cartesian closed) and preserve monomorphisms. Hence
  the product of the cube with `X` has mono latching maps (`mono_cubeLatchMap_tensor`).

All these diagrams are indexed by finite subset lattices with `|·|` strictly increasing along
nonidentity arrows, i.e. finite direct categories.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube

/-! ### Products with a fixed simplicial set -/

lemma mono_whiskerRight_sset {A B : SSet.{u}} (f : A ⟶ B) [Mono f] (X : SSet.{u}) :
    Mono (f ▷ X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro r
  rw [mono_iff_injective]
  have hf : Mono f := inferInstance
  rw [NatTrans.mono_iff_mono_app] at hf
  have hi := (mono_iff_injective _).1 (hf r)
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (hi h1) h2

/-- **Products with `X` preserve mono latching maps.** -/
theorem mono_desc_tensorRight {J : Type} [SmallCategory J] (F : J ⥤ SSet.{u}) (c : Cocone F)
    (hc : Mono (colimit.desc F c)) (X : SSet.{u}) :
    Mono (colimit.desc (F ⋙ tensorRight X) ((tensorRight X).mapCocone c)) := by
  have e : colimit.desc (F ⋙ tensorRight X) ((tensorRight X).mapCocone c) =
      (preservesColimitIso (tensorRight X) F).inv ≫ (tensorRight X).map (colimit.desc F c) := by
    refine colimit.hom_ext fun j => ?_
    rw [colimit.ι_desc, ι_preservesColimitIso_inv_assoc, ← Functor.map_comp, colimit.ι_desc]
    rfl
  rw [e]
  have : Mono ((tensorRight X).map (colimit.desc F c)) := mono_whiskerRight_sset _ X
  infer_instance

variable (n : ℕ) (E : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{u})

/-- **The cube times `X` has mono latching maps.** -/
theorem mono_cubeLatchMap_tensor (T : Finset (Fin n)) (X : SSet.{u}) :
    Mono (colimit.desc (belowDiag n E T ⋙ tensorRight X)
      ((tensorRight X).mapCocone (belowCocone n E T))) :=
  mono_desc_tensorRight _ _ (mono_cubeLatchMap n E T) X

/-! ### Faces of a simplex -/

/-- **The face diagram** `S ↦ Δ[S] ⊆ Δ[n]` over subsets of the vertex set. -/
def faceDiag : Finset (Fin (n + 1)) ⥤ SSet.{u} where
  obj S := (SSet.stdSimplex.face S : SSet.{u})
  map h := SSet.Subcomplex.homOfLE ((SSet.stdSimplex.face_le_face_iff _ _).2 (leOfHom h))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The strictly smaller vertex subsets. -/
abbrev BelowV (S : Finset (Fin (n + 1))) := {S' : Finset (Fin (n + 1)) // S' < S}

/-- The incoming diagram of faces at `S`. -/
def faceBelow (S : Finset (Fin (n + 1))) : BelowV n S ⥤ SSet.{u} :=
  (show Monotone (Subtype.val : BelowV n S → Finset (Fin (n + 1))) from fun _ _ h => h).functor ⋙
    faceDiag n

/-- The cocone of faces at `S`. -/
def faceCocone (S : Finset (Fin (n + 1))) : Cocone (faceBelow.{u} n S) where
  pt := (faceDiag.{u} n).obj S
  ι :=
    { app := fun S' => (faceDiag.{u} n).map (homOfLE S'.2.le)
      naturality := fun _ _ _ => rfl }

/-- The latching map `colim_{S' ⊊ S} Δ[S'] ⟶ Δ[S]`. -/
noncomputable def faceLatchMap (S : Finset (Fin (n + 1))) :
    colimit (faceBelow.{u} n S) ⟶ (faceDiag.{u} n).obj S :=
  colimit.desc _ (faceCocone.{u} n S)

/-- The vertex image of a simplex. -/
def vimg {r : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj r) : Finset (Fin (n + 1)) :=
  Finset.image (SSet.stdSimplex.objEquiv x).toOrderHom ⊤

lemma mem_face_vimg {r : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj r) :
    x ∈ (SSet.stdSimplex.face (vimg n x)).obj r := by
  change vimg n x ≤ vimg n x
  exact le_rfl

lemma faceLatchMap_ι (S : Finset (Fin (n + 1))) (S' : BelowV n S) (r : SimplexCategoryᵒᵖ)
    (y : ((faceBelow.{u} n S).obj S').obj r) :
    ((faceLatchMap.{u} n S).app r ((colimit.ι (faceBelow.{u} n S) S').app r y)).1 = y.1 := by
  change (((colimit.ι (faceBelow.{u} n S) S' ≫ faceLatchMap.{u} n S).app r) y).1 = _
  erw [faceLatchMap, colimit.ι_desc]
  rfl

lemma face_normalForm (S : Finset (Fin (n + 1))) (r : SimplexCategoryᵒᵖ)
    (u : (colimit (faceBelow.{u} n S)).obj r) :
    ∃ (x : (Δ[n] : SSet.{u}).obj r) (h : vimg n x < S),
      u = (colimit.ι (faceBelow.{u} n S) ⟨vimg n x, h⟩).app r ⟨x, mem_face_vimg n x⟩ := by
  have hc : IsColimit (((evaluation _ _).obj r).mapCocone (colimit.cocone (faceBelow.{u} n S))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  obtain ⟨S', ⟨x, hx⟩, rfl⟩ := Types.jointly_surjective_of_isColimit hc u
  have hI : vimg n x ≤ S'.1 := hx
  refine ⟨x, lt_of_le_of_lt hI S'.2, ?_⟩
  have hw := colimit.w (faceBelow.{u} n S)
    (homOfLE hI : (⟨vimg n x, lt_of_le_of_lt hI S'.2⟩ : BelowV n S) ⟶ S')
  change (colimit.ι (faceBelow.{u} n S) S').app r ⟨x, hx⟩ = _
  rw [← hw]
  rfl

/-- **The face diagram has mono latching maps.** -/
theorem mono_faceLatchMap (S : Finset (Fin (n + 1))) : Mono (faceLatchMap.{u} n S) := by
  rw [NatTrans.mono_iff_mono_app]
  intro r
  rw [mono_iff_injective]
  intro u₁ u₂ h
  obtain ⟨x₁, h₁, rfl⟩ := face_normalForm n S r u₁
  obtain ⟨x₂, h₂, rfl⟩ := face_normalForm n S r u₂
  have hx : x₁ = x₂ :=
    (faceLatchMap_ι n S ⟨vimg n x₁, h₁⟩ r ⟨x₁, mem_face_vimg n x₁⟩).symm.trans
      ((congrArg Subtype.val h).trans
        (faceLatchMap_ι n S ⟨vimg n x₂, h₂⟩ r ⟨x₂, mem_face_vimg n x₂⟩))
  subst hx
  rfl

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube
