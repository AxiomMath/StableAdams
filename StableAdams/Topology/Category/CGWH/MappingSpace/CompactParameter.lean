module

public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Compactness.CompactlyGenerated.ProdLocallyCompact

@[expose] public section

/-!
# Products with compact parameter spaces, and the exponential law with compact parameters

* `cg_prod_compact`: `Z × K` is compactly generated for `Z` compactly generated and `K` (in `Type`)
  compact Hausdorff, e.g. a cube; `kProdHomeoK`: hence `Z ×ₖ K = Z × K`.
* `jointOf g : C(Z × K, W)` for `g : K → [Z, W]ₖ` and `curryOf L : K → [Z, W]ₖ` for `L : Z × K → W`
  (no local compactness of `Z`), mutually inverse (`jointOf_apply`, `curryOf_apply`).
-/

open Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-- `Z × K` is compactly generated. -/
theorem cg_prod_compact (Z : Type u) [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    UCompactlyGeneratedSpace.{u} (Z × K) := by
  have : T2Space (ULift.{u} K) := (Homeomorph.ulift.{u, 0} (X := K)).isEmbedding.t2Space
  have : CompactSpace (ULift.{u} K) := (Homeomorph.ulift.{u, 0} (X := K)).symm.compactSpace
  have := StableAdams.ArithmeticFractureSquare.compactlyGeneratedSpace_prod (X := Z) (T := ULift.{u} K)
  let e : Z × ULift.{u} K ≃ₜ Z × K := (Homeomorph.refl Z).prodCongr Homeomorph.ulift
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

/-- `Z ×ₖ K = Z × K` for compactly generated `Z` and compact Hausdorff `K`. -/
def kProdHomeoK (Z : Type u) [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] : kProd.{u} Z K ≃ₜ Z × K :=
  haveI := cg_prod_compact Z K
  haveI := isGeneratedBy_of_uCompactlyGeneratedSpace.{u} (Z × K)
  IsGeneratedBy.homeomorph

theorem kProdHomeoK_apply (Z : Type u) [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (z : kProd.{u} Z K) :
    kProdHomeoK Z K z = WithGeneratedByTopology.equiv z := rfl

theorem kProdHomeoK_symm_apply (Z : Type u) [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (z : Z × K) :
    (kProdHomeoK Z K).symm z = WithGeneratedByTopology.equiv.symm z := rfl

variable {Z : Type u} [TopologicalSpace Z] {W : Type v} [TopologicalSpace W]

/-- The joint map of a compact family of maps. -/
def jointOf [UCompactlyGeneratedSpace.{u} Z] {K : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (g : C(K, kHom.{u} Z W)) : C(Z × K, W) :=
  haveI := StableAdams.ArithmeticFractureSquare.Serre.isGeneratedBy_tests_of_compact.{u} K
  (expEquiv.symm g).comp (kProdHomeoK Z K).symm

@[simp] theorem jointOf_apply [UCompactlyGeneratedSpace.{u} Z] {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (g : C(K, kHom.{u} Z W)) (z : Z) (k : K) :
    jointOf g (z, k) = WithGeneratedByTopology.equiv (g k) z := rfl

/-- The family of a joint map. -/
def curryOf {K : Type*} [TopologicalSpace K] [IsGeneratedBy tests.{u} K] (L : C(Z × K, W)) :
    C(K, kHom.{u} Z W) :=
  expEquiv (L.comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩)

@[simp] theorem curryOf_apply {K : Type*} [TopologicalSpace K] [IsGeneratedBy tests.{u} K]
    (L : C(Z × K, W)) (k : K) (z : Z) : WithGeneratedByTopology.equiv (curryOf L k) z = L (z, k) :=
  rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
