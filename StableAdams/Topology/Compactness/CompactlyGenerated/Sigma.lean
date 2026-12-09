module

public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import StableAdams.Topology.Category.CGWH.WeakHausdorff.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Compact-test calculus for sums

Maps out of a k-ified space are continuous when they are continuous on every
compact Hausdorff test (`continuous_cg_of_tests`); a compact test of a sum is locally (on clopen
pieces) a test of one summand (`sigma_piece`), so maps out of the k-ified product of two sums are
continuous when they are continuous out of every k-ified product of summands
(`continuous_sigma_prod_cg`).
-/

open StableAdams.SectionedFibrationClassification TopologicalSpace unitInterval Topology

namespace StableAdams.AlgebraicPermutativeCategories

namespace KTest

lemma cg_le_self (Z : Type) [t : TopologicalSpace Z] : compactlyGenerated.{0} Z ≤ t := by
  simp only [compactlyGenerated, ← continuous_iff_coinduced_le, continuous_sigma_iff, Sigma.forall]
  exact fun S f ↦ f.2

/-- The k-ification of a Hausdorff space is Hausdorff. -/
lemma t2Space_kspace (Y : Type) [TopologicalSpace Y] [T2Space Y] : T2Space (KSpace Y) :=
  t2Space_antitone (cg_le_self Y) ‹_›

/-- Hausdorff spaces are weak Hausdorff. -/
lemma isWeakHausdorff_of_t2 (Y : Type) [TopologicalSpace Y] [T2Space Y] : IsWeakHausdorff Y :=
  fun _ f => (isCompact_range f.continuous).isClosed

lemma continuous_kspace_val' {Y : Type} [TopologicalSpace Y] :
    Continuous fun p : KSpace Y => (show Y from p) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Y

/-- A compact Hausdorff test into `Y` is a test into `KSpace Y`. -/
lemma continuous_kspace_of_compact {K Y : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Y] {f : K → Y} (hf : Continuous f) :
    Continuous fun k => (show KSpace Y from f k) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_test_lift K Y f hf

/-- Maps out of the k-ification are continuous when they are continuous on all compact Hausdorff
tests. -/
lemma continuous_cg_of_tests {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (F : A → B)
    (h : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (p : K → A),
      Continuous p → Continuous (F ∘ p)) :
    Continuous[compactlyGenerated.{0} A, _] F :=
  continuous_from_compactlyGenerated F fun S g => h S g g.continuous

/-- Continuity is local. -/
lemma continuous_of_local {K B : Type} [TopologicalSpace K] [TopologicalSpace B] (h : K → B)
    (H : ∀ k, ∃ U : Set K, IsOpen U ∧ k ∈ U ∧ Continuous fun k' : U => h k') : Continuous h := by
  refine continuous_iff_continuousAt.2 fun k => ?_
  obtain ⟨U, hU, hk, hc⟩ := H k
  exact (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (hU.mem_nhds hk)

/-- The points of a test lying over one summand form a clopen set. -/
lemma isClopen_fst {K : Type} [TopologicalSpace K] {ι : Type} {Y : ι → Type}
    [∀ i, TopologicalSpace (Y i)] {p : K → Σ i, Y i} (hp : Continuous p) (i : ι) :
    IsClopen {k | (p k).1 = i} :=
  ⟨isOpen_compl_iff.1 ((@isOpen_sigma_fst_preimage ι Y _ {i}ᶜ).preimage hp),
    (@isOpen_sigma_fst_preimage ι Y _ {i}).preimage hp⟩

/-- On a set lying over one summand, a map into a sum factors continuously through the summand. -/
lemma sigma_piece {K : Type} [TopologicalSpace K] {ι : Type} {Y : ι → Type}
    [∀ i, TopologicalSpace (Y i)] {p : K → Σ i, Y i} (hp : Continuous p) (U : Set K) (i : ι)
    (hU : ∀ k ∈ U, (p k).1 = i) :
    ∃ y : U → Y i, Continuous y ∧ ∀ k : U, p k = ⟨i, y k⟩ := by
  have key : ∀ (s : Σ i, Y i) (h : s.1 = i), s = ⟨i, h ▸ s.2⟩ := by
    rintro ⟨j, v⟩ rfl; rfl
  refine ⟨fun k => (hU k.1 k.2) ▸ (p k).2, ?_, fun k => key _ _⟩
  rw [IsEmbedding.sigmaMk.continuous_iff]
  have : (Sigma.mk i ∘ fun k : U => ((hU k.1 k.2) ▸ (p k).2 : Y i)) = fun k : U => p k := by
    funext k; exact (key _ _).symm
  rw [this]
  exact hp.comp continuous_subtype_val

lemma compactSpace_of_isClosed {K : Type} [TopologicalSpace K] [CompactSpace K] {U : Set K}
    (hU : IsClosed U) : CompactSpace U :=
  isCompact_iff_compactSpace.1 hU.isCompact

/-- Maps out of the k-ified product of two sums are continuous when they are continuous out of
every k-ified product of summands. -/
theorem continuous_sigma_prod_cg {ι κ : Type} {Y : ι → Type} {Z : κ → Type}
    [∀ i, TopologicalSpace (Y i)] [∀ j, TopologicalSpace (Z j)] {B : Type} [TopologicalSpace B]
    (F : (Σ i, Y i) × (Σ j, Z j) → B)
    (hF : ∀ i j, Continuous fun q : KSpace (Y i × Z j) =>
      F (⟨i, (show Y i × Z j from q).1⟩, ⟨j, (show Y i × Z j from q).2⟩)) :
    Continuous[compactlyGenerated.{0} _, _] F := by
  refine continuous_cg_of_tests F fun K _ _ _ p hp => ?_
  refine continuous_of_local _ fun k => ?_
  obtain ⟨i, hi⟩ : ∃ i, (p k).1.1 = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (p k).2.1 = j := ⟨_, rfl⟩
  have hc1 := isClopen_fst (continuous_fst.comp hp) i
  have hc2 := isClopen_fst (continuous_snd.comp hp) j
  let U : Set K := {k' | (p k').1.1 = i} ∩ {k' | (p k').2.1 = j}
  have hUc : IsClosed U := hc1.1.inter hc2.1
  have : CompactSpace U := compactSpace_of_isClosed hUc
  obtain ⟨y, hy, hy'⟩ := sigma_piece (continuous_fst.comp hp) U i (fun _ h => h.1)
  obtain ⟨z, hz, hz'⟩ := sigma_piece (continuous_snd.comp hp) U j (fun _ h => h.2)
  refine ⟨U, hc1.2.inter hc2.2, ⟨hi, hj⟩, ?_⟩
  have hq : Continuous fun k : U => (show KSpace (Y i × Z j) from (y k, z k)) :=
    continuous_kspace_of_compact (hy.prodMk hz)
  refine Continuous.congr ((hF i j).comp hq) fun k => ?_
  have e1 : (p k).1 = ⟨i, y k⟩ := hy' k
  have e2 : (p k).2 = ⟨j, z k⟩ := hz' k
  show F (⟨i, y k⟩, ⟨j, z k⟩) = F (p k)
  rw [← e1, ← e2]

end KTest

end StableAdams.AlgebraicPermutativeCategories
