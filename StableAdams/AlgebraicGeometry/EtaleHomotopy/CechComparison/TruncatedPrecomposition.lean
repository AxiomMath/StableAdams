module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.TruncatedHomotopy
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Precomposition with truncated maps, into coskeletal targets

Let `E` be an `N`-coskeletal simplicial set. A map `A ⊗ K ⟶ E` is determined by its
`N`-truncation, and every truncated map `tr_N (A ⊗ K) ⟶ tr_N E` comes from a unique map. Hence a
truncated map `u : tr_N A ⟶ tr_N B` acts on maps `g : B ⊗ K ⟶ E` (the parameter space `K` is
arbitrary): `star u g : A ⊗ K ⟶ E` is characterized by `tr (star u g) = (u ⊗ K) ≫ tr g`
(`tr_star`).

* `star_tr`: for an honest map `v`, `star (tr v) g = (v ▷ K) ≫ g`;
* `star_comp`: `star (u ≫ u') g = star u (star u' g)`;
* `whisker_star`: `star` commutes with maps of parameter spaces;
* `starH`: a truncated homotopy `H` from `u₀` to `u₁` gives a homotopy
  `(A ⊗ K) ⊗ Δ[1] ⟶ E` from `star u₀ g` to `star u₁ g`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace MapStar

open CoskTest

variable {N : ℕ}

/-- The truncated map `u ⊗ K`. -/
def trTensor {A B : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) (K : SSet.{u}) :
    (SimplicialObject.truncation N).obj (A ⊗ K) ⟶ (SimplicialObject.truncation N).obj (B ⊗ K) where
  app c := TypeCat.ofHom fun x => (u.app c x.1, x.2)
  naturality c c' φ := by
    ext x
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom (u.naturality φ) x.1

lemma trTensor_tr {A B : SSet.{u}} (v : A ⟶ B) (K : SSet.{u}) :
    trTensor ((SimplicialObject.truncation N).map v) K = (SimplicialObject.truncation N).map (v ▷ K) :=
  by ext; rfl

lemma trTensor_comp {A B C : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) (u' : (SimplicialObject.truncation N).obj B ⟶
    (SimplicialObject.truncation N).obj C) (K : SSet.{u}) :
    trTensor (u ≫ u') K = trTensor u K ≫ trTensor u' K := by
  ext; rfl

lemma trTensor_whisker {A B : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) {K K' : SSet.{u}} (k : K' ⟶ K) :
    (SimplicialObject.truncation N).map (A ◁ k) ≫ trTensor u K =
      trTensor u K' ≫ (SimplicialObject.truncation N).map (B ◁ k) := by
  ext; rfl

variable (E : SSet.{u}) [SimplicialObject.IsCoskeletal E N]

variable (N) in
/-- Maps into a coskeletal `E` are truncated maps. -/
def eE (A : SSet.{u}) :
    ((SimplicialObject.truncation N).obj A ⟶ (SimplicialObject.truncation N).obj E) ≃ (A ⟶ E) :=
  ((adj N).homEquiv A ((SimplicialObject.truncation N).obj E)).trans
    (Iso.homCongr (Iso.refl A) (SimplicialObject.isoCoskOfIsCoskeletal E N).symm)

lemma eE_symm_apply {A : SSet.{u}} (f : A ⟶ E) :
    (eE N E A).symm f = (SimplicialObject.truncation N).map f := by
  change ((adj N).homEquiv _ _).symm (f ≫ (adj N).unit.app E) = _
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.left_triangle_components, Category.comp_id]

variable (N) in
/-- **Maps into a coskeletal target are determined by their truncation.** -/
lemma ext_tr {A : SSet.{u}} {f g : A ⟶ E}
    (h : (SimplicialObject.truncation N).map f = (SimplicialObject.truncation N).map g) : f = g := by
  apply (eE N E A).symm.injective
  rw [eE_symm_apply, eE_symm_apply, h]

variable {E}

/-- **Precomposition with a truncated map.** -/
def star {A B K : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) (g : B ⊗ K ⟶ E) : A ⊗ K ⟶ E :=
  eE N E _ (trTensor u K ≫ (SimplicialObject.truncation N).map g)

lemma tr_star {A B K : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) (g : B ⊗ K ⟶ E) :
    (SimplicialObject.truncation N).map (star u g) =
      trTensor u K ≫ (SimplicialObject.truncation N).map g := by
  rw [← eE_symm_apply, star, Equiv.symm_apply_apply]

lemma star_tr {A B K : SSet.{u}} (v : A ⟶ B) (g : B ⊗ K ⟶ E) :
    star ((SimplicialObject.truncation N).map v) g = (v ▷ K) ≫ g := by
  apply ext_tr N E
  rw [tr_star, trTensor_tr, Functor.map_comp]

lemma star_comp {A B C K : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) (u' : (SimplicialObject.truncation N).obj B ⟶
    (SimplicialObject.truncation N).obj C) (g : C ⊗ K ⟶ E) :
    star (u ≫ u') g = star u (star u' g) := by
  apply ext_tr N E
  rw [tr_star, tr_star, tr_star, trTensor_comp, Category.assoc]

lemma whisker_star {A B K K' : SSet.{u}} (u : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B) (k : K' ⟶ K) (g : B ⊗ K ⟶ E) :
    (A ◁ k) ≫ star u g = star u ((B ◁ k) ≫ g) := by
  apply ext_tr N E
  rw [Functor.map_comp, tr_star, tr_star, Functor.map_comp, ← Category.assoc, trTensor_whisker,
    Category.assoc]

/-! ### Homotopies in the source -/

/-- The rearrangement `(A ⊗ K) ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ K`. -/
def swapAK (A K : SSet.{u}) : (A ⊗ K) ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ K :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫
      CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _))
    (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _)

@[reassoc] lemma ι₀_swapAK (A K : SSet.{u}) : ι₀ ≫ swapAK A K = ι₀ ▷ K :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

@[reassoc] lemma ι₁_swapAK (A K : SSet.{u}) : ι₁ ≫ swapAK A K = ι₁ ▷ K :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

@[reassoc] lemma whisker_swapAK (A : SSet.{u}) {K K' : SSet.{u}} (k : K' ⟶ K) :
    ((A ◁ k) ▷ Δ[1]) ≫ swapAK A K = swapAK A K' ≫ ((A ⊗ Δ[1]) ◁ k) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- **The homotopy induced by a truncated homotopy in the source.** -/
def starH {A B K : SSet.{u}} {u₀ u₁ : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B} (H : TPHomotopy u₀ u₁) (g : B ⊗ K ⟶ E) :
    (A ⊗ K) ⊗ Δ[1] ⟶ E :=
  swapAK A K ≫ star (tpMap H) g

lemma ι₀_starH {A B K : SSet.{u}} {u₀ u₁ : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B} (H : TPHomotopy u₀ u₁) (g : B ⊗ K ⟶ E) :
    ι₀ ≫ starH H g = star u₀ g := by
  rw [starH, ι₀_swapAK_assoc, ← star_tr (N := N), ← star_comp, tr_ι₀_tpMap]

lemma ι₁_starH {A B K : SSet.{u}} {u₀ u₁ : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B} (H : TPHomotopy u₀ u₁) (g : B ⊗ K ⟶ E) :
    ι₁ ≫ starH H g = star u₁ g := by
  rw [starH, ι₁_swapAK_assoc, ← star_tr (N := N), ← star_comp, tr_ι₁_tpMap]

lemma whisker_starH {A B K K' : SSet.{u}} {u₀ u₁ : (SimplicialObject.truncation N).obj A ⟶
    (SimplicialObject.truncation N).obj B} (H : TPHomotopy u₀ u₁) (k : K' ⟶ K) (g : B ⊗ K ⟶ E) :
    ((A ◁ k) ▷ Δ[1]) ≫ starH H g = starH H ((B ◁ k) ≫ g) := by
  rw [starH, whisker_swapAK_assoc, whisker_star, starH]

end MapStar

end StableAdams.EtaleHomotopyType
