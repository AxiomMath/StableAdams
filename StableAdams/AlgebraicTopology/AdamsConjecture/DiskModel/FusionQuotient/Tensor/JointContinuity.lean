module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.StratumContinuity
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Category.CGWH.MappingSpace.ExponentialLaw
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Joint k-continuity of the tensor of the topological pointed object

* `sigma_cast_mk`, `continuous_sigma_fiber`: a continuous map into a disjoint union landing in one piece factors
  continuously through that piece (Mathlib `IsEmbedding.sigmaMk`);
* **`continuous_on_sigma_pieces`**, **`continuous_kify_sigma_prod`**: a function on a product of two disjoint unions
  that is continuous on the k-ification of each product of pieces is continuous on the k-ification of the product
  (compact-test criterion `continuous_of_kify`; each compact test splits into open pieces);
* `tensK`, `preTensK`, `tensK_mkK`, `continuous_preTensK`: the tensor of `ZK` and its lift to the strata (`continuous_stratTens`);
* **`continuous_tensK_kprod`**: the tensor is continuous on `ZK M ×ₖ ZK M'` (`isQuotientMap_kProdMap`);
* **`continuous_tensK`**: hence on `KSpace (ZK M × ZK M')` — the `GradedTopData` `continuous_tX` shape
  (`kspaceKify`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem sigma_cast_mk {ι : Type*} {X : ι → Type*} {i j : ι} (h : i = j) (x : X i) :
    (⟨j, h ▸ x⟩ : Σ k, X k) = ⟨i, x⟩ := by
  subst h
  rfl

theorem continuous_sigma_fiber {W : Type*} [TopologicalSpace W] {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (i : ι) (φ : W → Σ k, X k) (hφ : Continuous φ) (h : ∀ w, (φ w).1 = i) :
    Continuous fun w => (h w ▸ (φ w).2 : X i) := by
  rw [IsEmbedding.sigmaMk.continuous_iff]
  have : (Sigma.mk i ∘ fun w => (h w ▸ (φ w).2 : X i)) = φ := by
    funext w
    exact sigma_cast_mk (h w) (φ w).2
  rw [this]
  exact hφ

/-- **Piecewise continuity on the strata of a product of disjoint unions.** -/
theorem continuous_on_sigma_pieces {K : Type} [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K] {ι κ : Type}
    {X : ι → Type} {Y : κ → Type} [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)] {Z : Type}
    [TopologicalSpace Z] (f : (Σ i, X i) × (Σ j, Y j) → Z)
    (hf : ∀ i j, Continuous fun p : KSpace (X i × Y j) =>
      f (⟨i, (show X i × Y j from p).1⟩, ⟨j, (show X i × Y j from p).2⟩))
    (φ : K → (Σ i, X i) × (Σ j, Y j)) (hφ : Continuous φ) : Continuous (f ∘ φ) := by
  refine continuous_iff_continuousAt.2 fun k => ?_
  let U : Set K := {k' | (φ k').1.1 = (φ k).1.1 ∧ (φ k').2.1 = (φ k).2.1}
  have hU : IsOpen U :=
    ((isOpen_sigma_fst_preimage {(φ k).1.1}).preimage (continuous_fst.comp hφ)).inter
      ((isOpen_sigma_fst_preimage {(φ k).2.1}).preimage (continuous_snd.comp hφ))
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds ⟨rfl, rfl⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hψ1 := continuous_sigma_fiber (W := U) (φ k).1.1 (fun u => (φ u).1)
    ((continuous_fst.comp hφ).comp continuous_subtype_val) (fun u => u.2.1)
  have hψ2 := continuous_sigma_fiber (W := U) (φ k).2.1 (fun u => (φ u).2)
    ((continuous_snd.comp hφ).comp continuous_subtype_val) (fun u => u.2.2)
  have hk := continuous_toKSpace (W := U) (Y := X (φ k).1.1 × Y (φ k).2.1) _ (hψ1.prodMk hψ2)
  refine ((hf (φ k).1.1 (φ k).2.1).comp hk).congr fun u => ?_
  show f (⟨(φ k).1.1, _⟩, ⟨(φ k).2.1, _⟩) = f (φ u)
  exact congrArg f (Prod.ext (sigma_cast_mk u.2.1 (φ u).1.2) (sigma_cast_mk u.2.2 (φ u).2.2))

/-- **k-ification and disjoint unions**: piecewise k-continuity gives continuity on the k-ified product. -/
theorem continuous_kify_sigma_prod {ι κ : Type} {X : ι → Type} {Y : κ → Type} [∀ i, TopologicalSpace (X i)]
    [∀ j, TopologicalSpace (Y j)] {Z : Type} [TopologicalSpace Z] (f : (Σ i, X i) × (Σ j, Y j) → Z)
    (hf : ∀ i j, Continuous fun p : KSpace (X i × Y j) =>
      f (⟨i, (show X i × Y j from p).1⟩, ⟨j, (show X i × Y j from p).2⟩)) :
    Continuous fun p : kify.{0} ((Σ i, X i) × (Σ j, Y j)) => f (WithGeneratedByTopology.equiv p) := by
  refine continuous_of_kify fun K φ => ?_
  refine (continuous_on_sigma_pieces (K := tests K) f hf φ φ.continuous).congr fun k => ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]

variable {M M' : ℕ}

/-- The tensor of the topological pointed object. -/
def tensK (z : ZK M) (z' : ZK M') : ZK (M + 1 + M') := tensB (show ZQB M from z) (show ZQB M' from z')

/-- The tensor on the k-ified strata. -/
def preTensK (pq : PreK M × PreK M') : PreK (M + 1 + M') :=
  ⟨compTens pq.1.1 pq.2.1, (show KSpace (Strat (compTens pq.1.1 pq.2.1)) from
    stratTensO pq.1.1 pq.2.1 ((show Strat pq.1.1 from pq.1.2), (show Strat pq.2.1 from pq.2.2)))⟩

theorem tensK_mkK (q : PreK M) (q' : PreK M') : tensK (mkK q) (mkK q') = mkK (preTensK (q, q')) := rfl

theorem continuous_preTensK :
    Continuous fun p : kify.{0} (PreK M × PreK M') => mkK (preTensK (WithGeneratedByTopology.equiv p)) :=
  continuous_kify_sigma_prod (fun pq => mkK (preTensK pq))
    (fun c c' => continuous_mkK.comp ((continuous_sigmaMk.comp (continuous_stratTens c c')) :
      Continuous fun p : KSpace (KSpace (Strat c) × KSpace (Strat c')) =>
        (⟨compTens c c', stratTens c c' p⟩ : PreK (M + 1 + M'))))

/-- **The tensor is continuous on the k-product.** -/
theorem continuous_tensK_kprod :
    Continuous fun p : kProd.{0} (ZK M) (ZK M') =>
      tensK (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 := by
  have : IsGeneratedBy tests.{0} (PreK M) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{0} (PreK M') := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{0} (ZK M) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{0} (ZK M') := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have hQ := isQuotientMap_kProdMap.{0} (q₁ := ⟨mkK (M := M), continuous_mkK⟩) (q₂ := ⟨mkK (M := M'), continuous_mkK⟩)
    isQuotientMap_mkK isQuotientMap_mkK
  refine hQ.continuous_iff.2 ?_
  exact continuous_preTensK

/-- **The tensor is continuous on the k-ified product** (`GradedTopData.continuous_tX` shape). -/
theorem continuous_tensK :
    Continuous fun p : KSpace (ZK M × ZK M') =>
      tensK (show ZK M × ZK M' from p).1 (show ZK M × ZK M' from p).2 :=
  continuous_tensK_kprod.comp (kspaceKify (ZK M × ZK M')).continuous

end StableAdams.ArithmeticFractureSquare.Coherent
