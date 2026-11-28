module

public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
public import StableAdams.Topology.Category.CGWH.WeakHausdorff.Basic
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Weak Hausdorff point-set topology for pointed CGWH spaces

Compact-test (`StableAdams.ArithmeticFractureSquare.CompactTest`) conventions: `kify Y = WithGeneratedByTopology tests Y`,
`A ×ₖ B = kify (A × B)`.

* `isGeneratedBy_of_ucg` / `ucg_of_isGeneratedBy`: Mathlib's `UCompactlyGeneratedSpace.{u}` (used by
  the project's `CGWH`) is the compact-test `IsGeneratedBy tests.{u}` condition.
* `kifyHomeomorphKSpace`: the compact-test k-ification `kify Y` and the project's `KSpace Y`
  are the same space (identity homeomorphism).
* `isClosed_diag_kProd`: for a weak Hausdorff `X`, the diagonal is closed in `X ×ₖ X`.
* `isWeakHausdorff_of_isClosed_diag`: a `k`-space whose diagonal is closed in `X ×ₖ X` is weak
  Hausdorff.
* `isWeakHausdorff_collapse`: collapsing a closed subset of a weak Hausdorff `k`-space gives a
  weak Hausdorff `k`-space (the quotient topology, which is already compactly generated).
-/

open Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest

namespace StableAdams.SectionedFibrationClassification.PtCGWH

universe u

/-! ### Compact-test `k`-spaces are `UCompactlyGeneratedSpace` -/

theorem isGeneratedBy_of_ucg (T : Type u) [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] :
    IsGeneratedBy tests.{u} T :=
  ⟨continuous_from_uCompactlyGeneratedSpace _ fun K g =>
    (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) (Y := tests K) g).2 g.continuous⟩

theorem ucg_of_isGeneratedBy (T : Type u) [TopologicalSpace T] [IsGeneratedBy tests.{u} T] :
    UCompactlyGeneratedSpace.{u} T :=
  uCompactlyGeneratedSpace_of_continuous_maps fun f h =>
    (IsGeneratedBy.continuous_iff (X := tests.{u}) f).2 fun K g => h K g

instance (Y : Type u) [TopologicalSpace Y] : UCompactlyGeneratedSpace.{u} (kify.{u} Y) :=
  ucg_of_isGeneratedBy _

/-- The compact-test k-ification `kify Y` is the project's `KSpace Y` (the identity is a
homeomorphism). -/
def kifyHomeomorphKSpace (Y : Type u) [TopologicalSpace Y] : kify.{u} Y ≃ₜ KSpace Y where
  toEquiv := WithGeneratedByTopology.equiv
  continuous_toFun :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (kify.{u} Y) Y _).1
      WithGeneratedByTopology.continuous_equiv
  continuous_invFun := by
    haveI := isGeneratedBy_of_ucg (KSpace Y)
    have h : Continuous (show KSpace Y → Y from id) := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit.{u} Y
    exact continuous_symm_comp (W := KSpace Y) (Y := Y) h

theorem kifyHomeomorphKSpace_apply (Y : Type u) [TopologicalSpace Y] (y : kify.{u} Y) :
    (kifyHomeomorphKSpace Y y : Y) = WithGeneratedByTopology.equiv y := rfl

/-! ### Weak Hausdorff spaces -/

variable {X : Type u} [TopologicalSpace X]

theorem isWeakHausdorff_of_t2 [T2Space X] : IsWeakHausdorff X := fun _ f =>
  (isCompact_range f.continuous).isClosed

/-- The compact-test k-ification of a weak Hausdorff space is weak Hausdorff. -/
theorem isWeakHausdorff_kify (hX : IsWeakHausdorff X) : IsWeakHausdorff (kify.{u} X) := by
  intro K f
  have h := hX K ⟨WithGeneratedByTopology.equiv ∘ f,
    WithGeneratedByTopology.continuous_equiv.comp f.continuous⟩
  exact h.preimage WithGeneratedByTopology.continuous_equiv

/-- In a weak Hausdorff space, the equalizer of two maps from a compact Hausdorff space is
closed. -/
theorem isClosed_eq_of_isWeakHausdorff (hX : IsWeakHausdorff X) {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (f g : C(K, X)) : IsClosed {k | f k = g k} := by
  let h : C(K ⊕ K, X) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have := hX.t2Space_range h
  let f' : K → Set.range h := fun k => ⟨f k, Sum.inl k, rfl⟩
  let g' : K → Set.range h := fun k => ⟨g k, Sum.inr k, rfl⟩
  have hf' : Continuous f' := f.continuous.subtype_mk _
  have hg' : Continuous g' := g.continuous.subtype_mk _
  have : {k | f k = g k} = {k | f' k = g' k} := by
    ext k
    simp only [Set.mem_ofPred_eq, f', g', Subtype.ext_iff]
  rw [this]
  exact isClosed_eq hf' hg'

/-- The diagonal of `X ×ₖ X`. -/
def diag (X : Type u) [TopologicalSpace X] : Set (kProd.{u} X X) :=
  {p | (WithGeneratedByTopology.equiv p).1 = (WithGeneratedByTopology.equiv p).2}

/-- For weak Hausdorff `X`, the diagonal is closed in `X ×ₖ X`. -/
theorem isClosed_diag_kProd (hX : IsWeakHausdorff X) : IsClosed (diag X) := by
  rw [WithGeneratedByTopology.isClosed_iff]
  intro K φ
  exact isClosed_eq_of_isWeakHausdorff hX (K := K)
    ⟨fun k => (φ k).1, continuous_fst.comp φ.continuous⟩
    ⟨fun k => (φ k).2, continuous_snd.comp φ.continuous⟩

/-- A `k`-space whose diagonal is closed in `X ×ₖ X` is weak Hausdorff. -/
theorem isWeakHausdorff_of_isClosed_diag [IsGeneratedBy tests.{u} X]
    (hΔ : IsClosed (diag X)) : IsWeakHausdorff X := by
  intro K u
  rw [IsGeneratedBy.isClosed_iff (X := tests.{u})]
  intro L v
  let F : tests K × tests L → kProd.{u} X X :=
    WithGeneratedByTopology.equiv.symm ∘ fun p => (u p.1, v p.2)
  have hF : Continuous F := continuous_symm_comp
    ((u.continuous.comp continuous_fst).prodMk (v.continuous.comp continuous_snd))
  have hS : IsClosed (F ⁻¹' diag X) := hΔ.preimage hF
  have : (v ⁻¹' Set.range u : Set (tests L)) = Prod.snd '' (F ⁻¹' diag X) := by
    ext l
    simp only [Set.mem_preimage, Set.mem_range, Set.mem_image, Prod.exists,
      exists_eq_right]
    rfl
  rw [this]
  exact isClosedMap_snd_of_compactSpace _ hS

/-! ### Collapsing a closed subset -/

/-- `P / W`: the quotient collapsing `W` to a point. -/
abbrev Collapse {P : Type u} (W : Set P) := Quot fun p q : P => p ∈ W ∧ q ∈ W

section Collapse

variable {P : Type u} [TopologicalSpace P] {W : Set P}

omit [TopologicalSpace P] in
open Classical in
theorem collapse_mk_eq_iff {p q : P} :
    (Quot.mk _ p : Collapse W) = Quot.mk _ q ↔ p = q ∨ (p ∈ W ∧ q ∈ W) := by
  constructor
  · intro h
    let c : Collapse W → Option P :=
      Quot.lift (fun p => if p ∈ W then none else some p) fun a b hab => by
        simp [hab.1, hab.2]
    have hc := congrArg c h
    simp only [c] at hc
    by_cases hp : p ∈ W <;> by_cases hq : q ∈ W <;> simp_all
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- Collapsing a closed subset of a weak Hausdorff `k`-space yields a weak Hausdorff space. -/
theorem isWeakHausdorff_collapse [IsGeneratedBy tests.{u} P] (hP : IsWeakHausdorff P)
    (hW : IsClosed W) : IsWeakHausdorff (Collapse W) := by
  apply isWeakHausdorff_of_isClosed_diag
  let q : C(P, Collapse W) := ⟨Quot.mk _, continuous_quot_mk⟩
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hQ : IsQuotientMap (kProdMap.{u} q q) := isQuotientMap_kProdMap hq hq
  rw [← hQ.isClosed_preimage]
  have : (kProdMap.{u} q q) ⁻¹' diag (Collapse W) = diag P ∪
      {p | (WithGeneratedByTopology.equiv p).1 ∈ W ∧ (WithGeneratedByTopology.equiv p).2 ∈ W} := by
    ext p
    exact collapse_mk_eq_iff
  rw [this]
  refine (isClosed_diag_kProd hP).union ?_
  exact (hW.preimage continuous_kProd_fst).inter (hW.preimage continuous_kProd_snd)

theorem ucg_collapse [IsGeneratedBy tests.{u} P] : UCompactlyGeneratedSpace.{u} (Collapse W) :=
  ucg_of_isGeneratedBy _

end Collapse

end StableAdams.SectionedFibrationClassification.PtCGWH
