module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Zeroth normalized homology and connected fibres

Supporting API for the bottom-row edge of `localization-serre-homology-filtration`:

* `εN Z : H_0(N(Z); R) ⟶ R`, the augmentation on normalized homology (Mathlib's
  `SSet.homology₀ε` transported along the quasi-isomorphism `C(Z) ⟶ N(Z)`), natural in `Z`
  (`nH_εN`) and invertible for a connected `Z` (`isIso_εN`);
* a map between simplicial sets with invertible augmentations is an `H_0` isomorphism
  (`isIso_nH_zero`);
* the fibre of an identity map over a vertex is connected (`isConnected_fibre_id`);
* for `Sing p` a Kan fibration over a path-connected `B` with one path-connected fibre, the
  augmentation of every vertex fibre `(Sing p)⁻¹ y` is invertible (`isIso_εN_fibre`): the path
  monodromy is an `H_0` isomorphism compatible with the augmentations.
-/

open CategoryTheory Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport

variable (R : Type u) [CommRing R]

/-- The augmentation `H_0(N(Z); R) ⟶ R` of normalized homology. -/
def εN (Z : SSet.{u}) : NH R 0 Z ⟶ ModuleCat.of R R :=
  inv (HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) 0) ≫
    Z.homology₀ε (ModuleCat.of R R)

lemma homologyMap_toNormalized_nH {Z W : SSet.{u}} (f : Z ⟶ W) :
    HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) 0 ≫ nH R 0 f =
      SSet.homologyMap f (ModuleCat.of R R) 0 ≫
        HomologicalComplex.homologyMap (W.toNormalizedChainComplex (ModuleCat.of R R)) 0 := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    SSet.toNormalizedChainComplex_normalizedChainComplexMap]

/-- **Naturality of the normalized augmentation.** -/
@[reassoc (attr := simp)]
lemma nH_εN {Z W : SSet.{u}} (f : Z ⟶ W) : nH R 0 f ≫ εN R W = εN R Z := by
  rw [εN, εN, ← cancel_epi (HomologicalComplex.homologyMap
    (Z.toNormalizedChainComplex (ModuleCat.of R R)) 0), IsIso.hom_inv_id_assoc,
    reassoc_of% (homologyMap_toNormalized_nH R f), IsIso.hom_inv_id_assoc,
    SSet.homologyMap_homology₀ε]

/-- For a connected simplicial set the normalized augmentation is invertible. -/
instance isIso_εN (Z : SSet.{u}) [Z.IsConnected] : IsIso (εN R Z) := by
  unfold εN
  infer_instance

/-- **A map between simplicial sets with invertible augmentations is an `H_0` isomorphism.** -/
lemma isIso_nH_zero {Z W : SSet.{u}} (f : Z ⟶ W) [IsIso (εN R Z)] [IsIso (εN R W)] :
    IsIso (nH R 0 f) := by
  have : nH R 0 f = εN R Z ≫ inv (εN R W) := by
    rw [← nH_εN R f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

lemma isIso_εN_of_iso {Z W : SSet.{u}} (e : NH R 0 Z ≅ NH R 0 W) (he : e.hom ≫ εN R W = εN R Z)
    [IsIso (εN R Z)] : IsIso (εN R W) := by
  have : εN R W = e.inv ≫ εN R Z := by rw [← he, Iso.inv_hom_id_assoc]
  rw [this]
  infer_instance

/-! ### The fibres of an identity -/

lemma eq_of_mem_fibre_id {Y : SSet.{u}} (y : Y _⦋0⦌) (z : Y _⦋0⦌)
    (hz : z ∈ (fibre (𝟙 Y) y).obj (Opposite.op ⦋0⦌)) : z = y := by
  rw [mem_fibre_iff, SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] at hz
  simpa using hz

/-- **The fibre of an identity over a vertex is connected** (it is a point). -/
instance isConnected_fibre_id {Y : SSet.{u}} (y : Y _⦋0⦌) :
    (fibre (𝟙 Y) y : SSet.{u}).IsConnected := by
  have hy : y ∈ (fibre (𝟙 Y) y).obj (Opposite.op ⦋0⦌) := by
    rw [mem_fibre_iff, SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    simp
  have hne : (fibre (𝟙 Y) y : SSet.{u}).Nonempty := ⟨⟨y, hy⟩⟩
  refine (SSet.isConnected_iff _).2 ⟨⟨fun c c' => ?_⟩, hne⟩
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective c'
  congr 1
  exact Subtype.ext ((eq_of_mem_fibre_id y z.1 z.2).trans (eq_of_mem_fibre_id y z'.1 z'.2).symm)

/-! ### Connected fibres of a Serre fibration -/

variable {X B : TopCat.{u}} (p : X ⟶ B)

variable [Fibration (TopCat.toSSet.map p)]

/-- The path monodromy on `H_0` commutes with the augmentations. -/
lemma monodromy_hom_εN {x x' : B} (γ : Path x x') :
    (monodromy R 0 p γ).hom ≫ εN R (TopCat.toSSet.obj (fiberTop p x')) =
      εN R (TopCat.toSSet.obj (fiberTop p x)) := by
  rw [← nH_εN R (spanLeg p γ.toContinuousMap 1 (charMap_vtxAt_one_eq γ.target)),
    ← Category.assoc, monodromy, monodromy'_hom_comp_span, nH_εN]

/-- **Over a path-connected base with one path-connected fibre, every vertex fibre of `Sing p`
has invertible augmentation** (`H_0` of each fibre is `R`). -/
lemma isIso_εN_fibre [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (y : (TopCat.toSSet.obj B) _⦋0⦌) :
    IsIso (εN R (fibre (TopCat.toSSet.map p) y : SSet.{u})) := by
  have h0 : (TopCat.toSSet.obj (fiberTop p b₀)).IsConnected := by
    change (TopCat.toSSet.obj (TopCat.of (p.hom ⁻¹' {b₀}))).IsConnected
    infer_instance
  have h1 : IsIso (εN R (TopCat.toSSet.obj (fiberTop p (TopCat.toSSetObj₀Equiv y)))) :=
    isIso_εN_of_iso R (monodromy R 0 p (PathConnectedSpace.somePath b₀ _))
      (monodromy_hom_εN R p _)
  exact isIso_εN_of_iso R (nHIso R 0 (fibreIso y _ rfl)) (nH_εN R _)

end StableAdams.ArithmeticFractureSquare.SerreSS
