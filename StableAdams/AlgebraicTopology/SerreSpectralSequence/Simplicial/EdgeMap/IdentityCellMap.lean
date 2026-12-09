module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.EdgeMap.IdentityCell
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.FilteredSimplicialSet
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The map from the cells of `f` to the cells of the identity

Let `f : X ⟶ Y` be a morphism of simplicial sets and consider the commutative square
`f ≫ 𝟙 Y = f ≫ 𝟙 Y` from `(X, fil f)` to `(Y, fil (𝟙 Y))` (the skeletal filtrations over `Y`).
For every nondegenerate `d`-simplex `σ` of `Y`, the cell `Yσ = fibre f σ` of `f` over `σ` maps to
the cell `fibre (𝟙 Y) σ ≅ Δ[d]` of the identity over `σ` by `(x, α) ↦ (f x, α)`
(`fibreToId`), and this map preserves the boundaries (`fibreBoundaryToId`, `cellPairMap`).

The morphism of pairs `filPairMap f d` from `(fil f d ⊆ fil f (d + 1))` to
`(fil (𝟙 Y) d ⊆ fil (𝟙 Y) (d + 1))` induced by `f` (it is `stagePairMap` for the square) is
compatible with these maps and with the decompositions of the stages into cells
(`cellToFil_comp_filPairMap`).  Consequently, on relative
homology (in an abelian category with exact coproducts), it is the coproduct over `σ` of the maps
induced by `cellPairMap f σ`, under the decompositions `filHomologyIso` of the `E¹`-terms
(`homologyMap_filPairMap_comp_filHomologyIso_hom`), and so it is an isomorphism as soon as all the
maps induced by `cellPairMap f σ` are (`isIso_homologyMap_filPairMap`).

## Main definitions and results

* `Row0.fibreToId`, `Row0.fibreBoundaryToId`, `Row0.cellPairMap`: the map of cells and the induced
  morphism of cell pairs `cellPair f σ ⟶ cellPair (𝟙 Y) σ`.
* `Row0.filPairMap`, `Row0.cellToFil_comp_filPairMap`: the induced map on the stages of the
  filtrations and its compatibility with the decompositions into cells.
* `Row0.isIso_homologyMap_filPairMap`: criterion for the comparison of the `E¹`-terms to be an
  isomorphism.
-/

@[expose] public section

universe u

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.Row0

open CategoryTheory Limits Simplicial Opposite

section CellMap

variable {X Y : SSet.{u}} (f : X ⟶ Y) {d : ℕ} (σ : Y.nonDegenerate d)

/-- The map `Yσ = fibre f σ ⟶ fibre (𝟙 Y) σ` from the cell of `f` over `σ` to the cell of the
identity over `σ`, `(x, α) ↦ (f x, α)`. -/
def fibreToId : fibre f σ ⟶ fibre (𝟙 Y) σ :=
  pullback.lift (cellFst f σ ≫ f) (cellSnd f σ)
    (by rw [Category.assoc, Category.comp_id]; exact pullback.condition)

/-- The first projection of `fibreToId f σ` is the first projection followed by `f`. -/
@[reassoc (attr := simp)]
lemma fibreToId_fst : fibreToId f σ ≫ cellFst (𝟙 Y) σ = cellFst f σ ≫ f :=
  pullback.lift_fst _ _ _

/-- The second projection of `fibreToId f σ` is the second projection of the cell of `f`. -/
@[reassoc (attr := simp)]
lemma fibreToId_snd : fibreToId f σ ≫ cellSnd (𝟙 Y) σ = cellSnd f σ :=
  pullback.lift_snd _ _ _

/-- The restriction `∂Yσ ⟶ ∂(𝟙 Y)σ` of `fibreToId` to the boundaries, where `∂(𝟙 Y)σ` is the
boundary of the cell of the identity over `σ`. -/
def fibreBoundaryToId : (fibreBoundary f σ : SSet.{u}) ⟶ (fibreBoundary (𝟙 Y) σ : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBoundary f σ).ι ≫ fibreToId f σ)
    (range_le_preimage (cellSnd (𝟙 Y) σ) (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) _
      (fibreBoundaryProj f σ) (by simp))

/-- `fibreBoundaryToId` is the restriction of `fibreToId` to the boundaries. -/
@[reassoc (attr := simp)]
lemma fibreBoundaryToId_ι : fibreBoundaryToId f σ ≫ (fibreBoundary (𝟙 Y) σ).ι =
    (fibreBoundary f σ).ι ≫ fibreToId f σ := rfl

/-- The morphism of cell pairs `cellPair f σ ⟶ cellPair (𝟙 Y) σ`, from the cell pair `(∂Yσ ⊆ Yσ)`
of `f` over `σ` to the cell pair of the identity of `Y` over `σ` (which is isomorphic to
`(∂Δ[d] ⊆ Δ[d])`, see `idCellIso`). -/
def cellPairMap : cellPair f σ ⟶ cellPair (𝟙 Y) σ :=
  SSetPair.homMk (fibreBoundaryToId f σ) (fibreToId f σ) (fibreBoundaryToId_ι f σ)

/-- The left component of `cellPairMap` is `fibreBoundaryToId`. -/
@[simp]
lemma cellPairMap_left : (cellPairMap f σ).left = fibreBoundaryToId f σ := rfl

/-- The right component of `cellPairMap` is `fibreToId`. -/
@[simp]
lemma cellPairMap_right : (cellPairMap f σ).right = fibreToId f σ := rfl

/-- The morphism of pairs `(fil f d ⊆ fil f (d + 1)) ⟶ (fil (𝟙 Y) d ⊆ fil (𝟙 Y) (d + 1))`
induced by `f`, which is `stagePairMap` for the commutative square `f ≫ 𝟙 Y = f ≫ 𝟙 Y`. -/
def filPairMap (d : ℕ) : filPair f d ⟶ filPair (𝟙 Y) d :=
  stagePairMap (hmono := fil_mono f) (hmono' := fil_mono (𝟙 Y)) f
    (fil_le_preimage_fil f (𝟙 Y) f (𝟙 Y) rfl) d

/-- The left component of `filPairMap` is the restriction of `f` to `fil f d`. -/
@[reassoc (attr := simp)]
lemma filPairMap_left_ι (d : ℕ) :
    (filPairMap f d).left ≫ (fil (𝟙 Y) d).ι = (fil f d).ι ≫ f := rfl

/-- The right component of `filPairMap` is the restriction of `f` to `fil f (d + 1)`. -/
@[reassoc (attr := simp)]
lemma filPairMap_right_ι (d : ℕ) :
    (filPairMap f d).right ≫ (fil (𝟙 Y) (d + 1)).ι = (fil f (d + 1)).ι ≫ f := rfl

/-- The left component of `cellToFil f σ` followed by the inclusion into `X` is the first
projection restricted to `∂Yσ`. -/
@[reassoc (attr := simp)]
lemma cellToFil_left_ι : (cellToFil f σ).left ≫ (fil f d).ι = (fibreBoundary f σ).ι ≫ cellFst f σ :=
  rfl

/-- The right component of `cellToFil f σ` followed by the inclusion into `X` is the first
projection. -/
@[reassoc (attr := simp)]
lemma cellToFil_right_ι : (cellToFil f σ).right ≫ (fil f (d + 1)).ι = cellFst f σ := rfl

/-- **Compatibility of the decompositions into cells**: the morphism of pairs `filPairMap f d`
induced by `f` on the stages of the skeletal filtrations is, on the cell of `σ`, `cellPairMap f σ`:
`cellToFil f σ ≫ filPairMap f d = cellPairMap f σ ≫ cellToFil (𝟙 Y) σ`. -/
theorem cellToFil_comp_filPairMap :
    cellToFil f σ ≫ filPairMap f d = cellPairMap f σ ≫ cellToFil (𝟙 Y) σ := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · refine (cancel_mono (fil (𝟙 Y) d).ι).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => (cellToFil f σ).left ≫ t) (filPairMap_left_ι f d)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t => t ≫ f) (cellToFil_left_ι f σ)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => (fibreBoundary f σ).ι ≫ t) (fibreToId_fst f σ).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t => t ≫ cellFst (𝟙 Y) σ) (fibreBoundaryToId_ι f σ).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => (cellPairMap f σ).left ≫ t) (cellToFil_left_ι (𝟙 Y) σ).symm).trans ?_
    exact (Category.assoc _ _ _).symm
  · refine (cancel_mono (fil (𝟙 Y) (d + 1)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => (cellToFil f σ).right ≫ t) (filPairMap_right_ι f d)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun t => t ≫ f) (cellToFil_right_ι f σ)).trans ?_
    refine (fibreToId_fst f σ).symm.trans ?_
    refine (congrArg (fun t => (cellPairMap f σ).right ≫ t)
      (cellToFil_right_ι (𝟙 Y) σ).symm).trans ?_
    exact (Category.assoc _ _ _).symm

end CellMap

section Homology

variable {X Y : SSet.{u}} (f : X ⟶ Y) (d : ℕ)
  {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  [HasExactColimitsOfShape (Discrete (Y.nonDegenerate d)) C]

/-- On relative homology, the map induced by `f` on the stages `(fil f d ⊆ fil f (d + 1))` is,
under the decompositions `filHomologyIso` of the `E¹`-terms into the homologies of the cells, the
coproduct over `σ` of the maps induced by `cellPairMap f σ`. -/
theorem homologyMap_filPairMap_comp_filHomologyIso_hom (n : ℕ) :
    SSetPair.homologyMap (filPairMap f d) R n ≫ (filHomologyIso (𝟙 Y) d R n).hom =
      (filHomologyIso f d R n).hom ≫ Limits.Sigma.map
        (fun σ : Y.nonDegenerate d => SSetPair.homologyMap (cellPairMap f σ) R n) := by
  refine (Iso.inv_comp_eq _).1 ?_
  refine Limits.Sigma.hom_ext _ _ fun σ => ?_
  rw [ι_filHomologyIso_inv_assoc, Limits.Sigma.ι_map, ← SSetPair.homologyMap_comp_assoc,
    cellToFil_comp_filPairMap, SSetPair.homologyMap_comp_assoc,
    homologyMap_cellToFil_filHomologyIso_hom]

/-- **Criterion for the `E¹`-comparison**: if for every nondegenerate `d`-simplex `σ` of `Y` the
map induced by `cellPairMap f σ` on relative homology is an isomorphism, then so is the map induced
by `f` on `H_n(fil f (d + 1), fil f d) ⟶ H_n(fil (𝟙 Y) (d + 1), fil (𝟙 Y) d)`. -/
theorem isIso_homologyMap_filPairMap (n : ℕ)
    (h : ∀ σ : Y.nonDegenerate d, IsIso (SSetPair.homologyMap (cellPairMap f σ) R n)) :
    IsIso (SSetPair.homologyMap (filPairMap f d) R n) := by
  have key := homologyMap_filPairMap_comp_filHomologyIso_hom f d R n
  have : IsIso (Limits.Sigma.map
      fun σ : Y.nonDegenerate d => SSetPair.homologyMap (cellPairMap f σ) R n) :=
    inferInstance
  have hH : SSetPair.homologyMap (filPairMap f d) R n = (filHomologyIso f d R n).hom ≫
      Limits.Sigma.map (fun σ : Y.nonDegenerate d => SSetPair.homologyMap (cellPairMap f σ) R n) ≫
        (filHomologyIso (𝟙 Y) d R n).inv := by
    rw [← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hH]
  infer_instance

end Homology

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.Row0
