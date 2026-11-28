module

public import StableAdams.AlgebraicTopology.BarConstruction.Proper.LatchingSubspace
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.BarConstruction.Proper.LatchingCofibration
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.RowRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Well-pointed monoid bars are proper

Let `G` be a CGWH topological monoid whose unit inclusion `{1} ⊂ G` is a closed HEP inclusion
(`IsClosedHEP.{u}`), `X` a CGWH right `G`-space (`α : ContRightAction X G`) and `Y` a CGWH left
`G`-space (`β : ContLeftAction G Y`). The two-sided bar is the internal nerve
`(α.twoSidedCat β).internalNerve : Δᵒᵖ ⥤ TopCat`, with levels `N_n ≅ X ×ₖ Gⁿ ×ₖ Y`
(`ContRightAction.levelHomeomorph₂`, in the `StableAdams.SectionedFibrationClassification.KSpace` model; `kspaceKifyHomeo`
identifies that model with `StableAdams.ArithmeticFractureSquare.CompactTest.kify`).

* `isCGWHSimplicial_nerve`: every internal nerve is a simplicial CGWH space in the sense of
  `StableAdams.SimplicialSpaceRealization.IsCGWHSimplicial` (same weak Hausdorff predicate).
* `degenUnion_nerve`: the actual closed degeneracy union `degenUnion` (which is the categorical
  latching colimit `latchObj` via `latchHomeo`) equals `latchingSet`.
* `isProper_of_isClosedHEP_degenUnion`: for a simplicial CGWH space, properness (closed embedding
  + HEP of the categorical latching map `latchMap`) follows from closed HEP of the degeneracy
  unions.
* **`isProper_twoSidedBar`** and `isProper_actionBar` (the action-category bar `B(X, G, *)`): from
  the closed unit HEP via regular NDR data
  (`StableAdams.ArithmeticFractureSquare.NDR.ndr_of_closed_hep`) and `twoSided_latching_isClosedHEP`.
* `unitUnion m`: the union of the coordinate-unit subspaces
  `X × {g | ∃ i, gᵢ = 1} × Y ⊂ X ×ₖ Gᵐ⁺¹ ×ₖ Y`; `levelKify`: the level homeomorphism in the chosen
  `kify` model (`levelKify_apply`).

No group structure, inverses, local compactness, CW type or weak Hausdorff reflection is used.
-/

noncomputable section

open CategoryTheory Opposite Topology Set StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SimplicialSpaceRealization

namespace BarLatch

/-! ### `KSpace` versus `kify` -/

/-- The `StableAdams.SectionedFibrationClassification.KSpace` k-ification is the `StableAdams.ArithmeticFractureSquare.CompactTest.kify` k-ification. -/
def kspaceKifyHomeo (P : Type u) [TopologicalSpace P] : KSpace P ≃ₜ kify.{u} P where
  toFun p := WithGeneratedByTopology.equiv.symm (show P from p)
  invFun p := (WithGeneratedByTopology.equiv p : P)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    haveI : IsGeneratedBy tests.{u} (KSpace P) :=
      (isGeneratedBy_iff_uCompactlyGeneratedSpace.{u} _).2 inferInstance
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) _).2 continuous_kspace_val
  continuous_invFun := by
    haveI : UCompactlyGeneratedSpace.{u} (kify.{u} P) :=
      (isGeneratedBy_iff_uCompactlyGeneratedSpace.{u} _).1 inferInstance
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (kify.{u} P) P _).1
      WithGeneratedByTopology.continuous_equiv

/-! ### Internal nerves as simplicial CGWH spaces -/

variable (A : ContArrowCat.{u})

theorem isCGWHSimplicial_nerve : IsCGWHSimplicial A.internalNerve where
  cg n := (A.internalNerve_cgwh n).1
  wh n := (A.internalNerve_cgwh n).2

/-- **The degeneracy union of the nerve is the latching subspace `latchingSet`.** -/
theorem degenUnion_nerve (n : ℕ) : degenUnion A.internalNerve n = StableAdams.ArithmeticFractureSquare.Bar.latchingSet A n := by
  ext F
  simp only [degenUnion, StableAdams.ArithmeticFractureSquare.Bar.latchingSet, mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨a, y, rfl⟩
    exact ⟨a.k, a.hom, a.lt, a.epi, y, rfl⟩
  · rintro ⟨k, θ, hk, hθ, y, rfl⟩
    exact ⟨⟨k, hk, θ, hθ⟩, y, rfl⟩

variable {A}

/-- **Closed HEP degeneracy unions give properness** of the categorical latching maps. -/
theorem isProper_of_isClosedHEP_degenUnion {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}
    (hZ : IsCGWHSimplicial Z) (h : ∀ n, IsClosedHEP.{u} (degenUnion Z n)) :
    IsProperSimplicialSpace Z := by
  intro n
  refine ⟨isClosedEmbedding_latchMap n hZ, ?_⟩
  have e : (latchMap Z n).hom = (incl (degenUnion Z n)).comp
      ⟨latchHomeo n hZ, (latchHomeo n hZ).continuous⟩ := by
    ext x; rfl
  rw [e]
  exact hasHEP_comp_homeo _ _ (h n).2

theorem isProper_nerve_of_latching (h : ∀ n, IsClosedHEP.{u} (StableAdams.ArithmeticFractureSquare.Bar.latchingSet A n)) :
    IsProperSimplicialSpace A.internalNerve :=
  isProper_of_isClosedHEP_degenUnion (isCGWHSimplicial_nerve A) fun n =>
    (degenUnion_nerve A n).symm ▸ h n

/-! ### Bars of a well-pointed monoid -/

section Bars

variable {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  (α : ContRightAction X G) (β : ContLeftAction G Y)

/-- Regular NDR data for a closed HEP unit. -/
def unitNDR (hu : IsClosedHEP.{u} ({1} : Set G)) : NDRPair ({1} : Set G) :=
  (ndr_of_closed_hep hu).some

/-- The terminal right `G`-space from the CGWH monoid data of `G` alone. -/
def pointRightAction (cgG : UCompactlyGeneratedSpace.{u} G) (whG : IsWeakHausdorff G)
    (hmul : KContinuous₂ (fun g h : G => g * h)) : ContRightAction PUnit.{u + 1} G where
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  cgX := inferInstance
  cgG := cgG
  whX := fun K f => by
    rcases isEmpty_or_nonempty K with hK | ⟨⟨k⟩⟩
    · rw [range_eq_empty]; exact isClosed_empty
    · rw [show range f = univ from eq_univ_of_forall fun _ => ⟨k, rfl⟩]; exact isClosed_univ
  whG := whG
  continuous_mul := hmul
  continuous_act := continuous_const

variable (hu : IsClosedHEP.{u} ({1} : Set G))

include hu in
/-- **The two-sided bar `B(X, G, Y)` is proper.** -/
theorem isProper_twoSidedBar : IsProperSimplicialSpace (α.twoSidedCat β).internalNerve :=
  isProper_nerve_of_latching fun n =>
    StableAdams.ArithmeticFractureSquare.Bar.twoSided_latching_isClosedHEP α β (unitNDR hu) n

include hu in
/-- The action-category bar `B(X, G, *)` (model `X ⋊ G`) is proper. -/
theorem isProper_actionBar : IsProperSimplicialSpace α.actionCat.internalNerve :=
  isProper_nerve_of_latching fun n =>
    StableAdams.ArithmeticFractureSquare.Bar.action_latching_isClosedHEP α (unitNDR hu) n

/-! ### The unit-coordinate union and the level homeomorphism -/

/-- The union of the coordinate-unit subspaces `X × {g | ∃ i, gᵢ = 1} × Y`. -/
abbrev unitUnion (m : ℕ) : Set (KSpace (X × (Fin (m + 1) → G) × Y)) :=
  show Set (KSpace (X × (Fin (m + 1) → G) × Y)) from
    (univ : Set X) ×ˢ ((StableAdams.ArithmeticFractureSquare.Bar.coordUnitUnion ({1} : Set G) : Set (Fin (m + 1) → G)) ×ˢ
      (univ : Set Y))

/-- The level homeomorphism in the chosen `kify` model. -/
def levelKify (n : ℕ) :
    (α.twoSidedCat β).internalNerve.obj (op (SimplexCategory.mk n)) ≃ₜ
      kify.{u} (X × (Fin n → G) × Y) :=
  (α.levelHomeomorph₂ β n).trans (kspaceKifyHomeo _)

theorem levelKify_apply (n : ℕ) (F : (α.twoSidedCat β).Level n) :
    WithGeneratedByTopology.equiv (levelKify α β n F) = α.ofLevel₂ β F := rfl

end Bars

end BarLatch

end StableAdams.SimplicialSpaceRealization
