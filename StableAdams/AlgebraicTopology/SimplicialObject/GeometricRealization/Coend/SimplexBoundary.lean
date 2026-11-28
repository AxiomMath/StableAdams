module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyExtensionProperty
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.MappingConeSeparation
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplex boundary is a closed HEP pair

For the coordinate simplex `Δⁿ = SimplexCategory.toTop.obj n`:

* `bdry n = ∂Δⁿ = {t | ∃ i, tᵢ = 0}`, closed (`isClosed_bdry`), empty in dimension zero
  (`bdry_zero`); `Δⁿ` is compact Hausdorff (instances in `Coend`);
* **`isClosedHEP_bdry`**: `∂Δⁿ ⊂ Δⁿ` is a closed HEP inclusion for targets in every universe. The
  boundary is the image of the realized subcomplex `|∂Δ[n]| → |Δ[n]|` under Mathlib's coordinate
  homeomorphism, whose HEP is the realized-monomorphism theorem `StableAdams.GammaSpaceHomotopyTheory.HEP.hep`; the
  HEP ⇒ regular NDR theorem then gives every target universe;
* **`isClosedHEP_coordUnion_bdry`**: for any closed HEP pair `A ⊂ X`, the union-product
  `A × Δⁿ ∪ X × ∂Δⁿ ⊂ X × Δⁿ` is closed HEP (product-union NDR theorem, no CW hypothesis);
* `isGeneratedBy_prod_Δ`: for a compactly generated `X`, the product `X × Δⁿ` is compactly
  generated.
-/

noncomputable section

open CategoryTheory Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.NDR
  unitInterval

universe u v w

namespace StableAdams.SimplicialSpaceRealization

/-- The boundary `∂Δⁿ` of the coordinate simplex. -/
def bdry (n : SimplexCategory) : Set (Δ.{u} n) := {t | ∃ i, coord t i = 0}

theorem isClosed_bdry (n : SimplexCategory) : IsClosed (bdry.{u} n) := by
  have : bdry.{u} n = ⋃ i, {t | coord t i = 0} := by ext; simp [bdry]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_coord i) continuous_const

/-- `∂Δ⁰ = ∅`. -/
theorem bdry_zero : bdry.{u} (SimplexCategory.mk 0) = ∅ := by
  ext t
  simp only [bdry, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i hi
  have h := sum_coord t
  have : (Finset.univ : Finset (Fin ((SimplexCategory.mk 0).len + 1))) = {i} := by
    ext j; simp [Subsingleton.elim j i, Subsingleton.elim i 0]
  rw [this, Finset.sum_singleton, hi] at h
  exact zero_ne_one h

/-- The coordinate homeomorphism `Δⁿ ≃ₜ |Δ[n]|`. -/
def deltaHomeo (d : ℕ) : Δ.{u} (SimplexCategory.mk d) ≃ₜ |(Δ[d] : SSet.{u})| :=
  TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋d⦌).symm

theorem deltaHomeo_up (d : ℕ) (x : stdSimplex ℝ (Fin (d + 1))) :
    deltaHomeo.{u} d ((SimplexCategory.toTopSet ⦋d⦌).symm x) =
      StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.stdSimplexHomeo.{u} d x := rfl

/-- The realized boundary inside `|Δ[d]|`. -/
def realBdry (d : ℕ) : Set |(Δ[d] : SSet.{u})| :=
  Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι)

theorem preimage_realBdry (d : ℕ) :
    deltaHomeo.{u} d ⁻¹' realBdry.{u} d = bdry.{u} (SimplexCategory.mk d) := by
  ext t
  obtain ⟨x, rfl⟩ : ∃ x, (SimplexCategory.toTopSet ⦋d⦌).symm x = t :=
    ⟨SimplexCategory.toTopSet ⦋d⦌ t, Homeomorph.symm_apply_apply _ _⟩
  simp only [Set.mem_preimage, deltaHomeo_up, realBdry, bdry, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact StableAdams.GammaSpaceHomotopyTheory.HEP.exists_zero_of_mem_range x h
  · intro h
    exact StableAdams.GammaSpaceHomotopyTheory.HEP.mem_range_boundary x h

theorem hasHEP_realBdry (d : ℕ) : StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (incl (realBdry.{u} d)) := by
  intro Z _ g H hH
  let j := SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι
  let e : C(|((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u})|, realBdry.{u} d) :=
    ⟨fun x => ⟨j x, ⟨x, rfl⟩⟩, Continuous.subtype_mk j.hom.continuous _⟩
  obtain ⟨G, hG0, hGj⟩ := StableAdams.GammaSpaceHomotopyTheory.HEP.hep (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι g
    (H.comp (e.prodMap (ContinuousMap.id I))) fun x => hH (e x)
  refine ⟨G, hG0, fun s t => ?_⟩
  obtain ⟨x, hx⟩ := s.2
  have hs : s = e x := Subtype.ext hx.symm
  rw [hs]
  exact hGj x t

theorem isClosedHEP_realBdry (d : ℕ) : IsClosedHEP.{u} (realBdry.{u} d) := by
  refine ⟨?_, hasHEP_realBdry d⟩
  have h : realBdry.{u} d = (deltaHomeo.{u} d).symm ⁻¹' bdry.{u} (SimplexCategory.mk d) := by
    rw [← preimage_realBdry, ← Set.preimage_comp]
    simp
  rw [h]
  exact (isClosed_bdry _).preimage (deltaHomeo.{u} d).symm.continuous

/-- Regular NDR data for `∂Δⁿ ⊂ Δⁿ`. -/
def bdryNDR (n : SimplexCategory) : NDRPair (bdry.{u} n) := by
  have h := isClosedHEP_transfer (isClosedHEP_realBdry.{u} n.len) (deltaHomeo.{u} n.len).symm
  rw [Homeomorph.symm_symm, preimage_realBdry] at h
  exact (ndr_of_closed_hep h).some

/-- **`∂Δⁿ ⊂ Δⁿ` is a closed HEP inclusion** (every target universe; `∂Δ⁰ = ∅`). -/
theorem isClosedHEP_bdry (n : SimplexCategory) : IsClosedHEP.{w} (bdry.{u} n) :=
  (bdryNDR n).isClosedHEP

/-- **Union-product with the simplex boundary**: for a closed HEP pair `A ⊂ X`,
`A × Δⁿ ∪ X × ∂Δⁿ ⊂ X × Δⁿ` is closed HEP. -/
theorem isClosedHEP_coordUnion_bdry {X : Type v} [TopologicalSpace X] {A : Set X}
    (hA : IsClosedHEP.{v} A) (n : SimplexCategory) :
    IsClosedHEP.{w} (coordUnion A (bdry.{u} n)) :=
  ndr_prod_union hA (isClosedHEP_bdry.{u, u} n)

instance (n : SimplexCategory) : CompactSpace (bdry.{u} n) :=
  isCompact_iff_compactSpace.1 (isClosed_bdry n).isCompact

theorem isGeneratedBy_prod_Δ (X : Type u) [TopologicalSpace X] [IsGeneratedBy tests.{u} X]
    (n : SimplexCategory) : IsGeneratedBy tests.{u} (X × Δ.{u} n) :=
  isGeneratedBy_prod (X := X) (Δ.{u} n)

end StableAdams.SimplicialSpaceRealization
