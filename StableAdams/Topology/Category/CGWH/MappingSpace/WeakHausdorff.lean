module

public import StableAdams.Topology.Category.CGWH.WeakHausdorff.CompactImage
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Weak Hausdorffness of compact-test mapping spaces

First paragraph of `proof-rigid-mapping-objects-and-actions`.

* `isWeakHausdorff_of_injective`: a space with an injective continuous map to a weak Hausdorff space
  is weak Hausdorff (so are finer topologies, subspaces and `k`-ifications);
* `isClosed_range_pi'`, `isWeakHausdorff_pi'`: arbitrary (possibly infinite) products of weak
  Hausdorff spaces are weak Hausdorff: a compact Hausdorff image lies in the product of its compact
  Hausdorff coordinate images, which is closed;
* **`isWeakHausdorff_hom`**: if `Z` is weak Hausdorff, so is `Hom_C(A, Z)` (pointwise evaluation is
  continuous and injective, `continuous_hom_eval`); `k`-ification preserves weak Hausdorffness
  (`isWeakHausdorff_kify`).
-/

open Set Topology StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v

namespace StableAdams.ConnectiveComplexKTheory.Principalization

theorem isWeakHausdorff_of_injective {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsWeakHausdorff Y) (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f) :
    IsWeakHausdorff X := by
  intro K g
  have h := hY K ⟨f ∘ g, hf.comp g.continuous⟩
  have : range g = f ⁻¹' range (f ∘ g) := by
    ext x
    simp only [mem_range, mem_preimage, Function.comp]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨k, hinj hk⟩
  rw [this]
  exact h.preimage hf

/-- Compact Hausdorff images in an arbitrary product of weak Hausdorff spaces are closed. -/
theorem isClosed_range_pi' {ι : Type v} (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, IsWeakHausdorff (Y i)) (K : CompHaus.{u}) (f : C(K, ∀ i, Y i)) :
    IsClosed (range f) := by
  let fi : ∀ i, C(K, Y i) := fun i => ⟨fun k => f k i, (continuous_apply i).comp f.continuous⟩
  have : ∀ i, CompactSpace (range (fi i)) := fun i => (hY i).compactSpace_range (fi i)
  have : ∀ i, T2Space (range (fi i)) := fun i => (hY i).t2Space_range (fi i)
  let g : K → ∀ i, range (fi i) := fun k i => rangeFactorization (fi i) k
  have hg : Continuous g := continuous_pi fun i => (fi i).continuous.rangeFactorization
  have hΦ : IsClosedEmbedding (Pi.map fun i => (Subtype.val : range (fi i) → Y i)) :=
    IsClosedEmbedding.piMap fun i => (hY i).isClosed_range (fi i) |>.isClosedEmbedding_subtypeVal
  have hrange : range f = Pi.map (fun i => (Subtype.val : range (fi i) → Y i)) '' range g := by
    ext x
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨g k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  rw [hrange]
  exact hΦ.isClosedMap _ (isCompact_range hg).isClosed

/-- Arbitrary products of weak Hausdorff spaces are weak Hausdorff. -/
theorem isWeakHausdorff_pi' {ι : Type u} (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, IsWeakHausdorff (Y i)) : IsWeakHausdorff (∀ i, Y i) :=
  isClosed_range_pi' Y hY

/-- Products indexed by a small type (e.g. the objects of a finite rigid category). -/
theorem isWeakHausdorff_pi₀' {ι : Type} (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, IsWeakHausdorff (Y i)) : IsWeakHausdorff (∀ i, Y i) := by
  intro K f
  let fi : ∀ i, C(K, Y i) := fun i => ⟨fun k => f k i, (continuous_apply i).comp f.continuous⟩
  have : ∀ i, CompactSpace (range (fi i)) := fun i => (hY i).compactSpace_range (fi i)
  have : ∀ i, T2Space (range (fi i)) := fun i => (hY i).t2Space_range (fi i)
  let g : K → ∀ i, range (fi i) := fun k i => rangeFactorization (fi i) k
  have hg : Continuous g := continuous_pi fun i => (fi i).continuous.rangeFactorization
  have hΦ : IsClosedEmbedding (Pi.map fun i => (Subtype.val : range (fi i) → Y i)) :=
    IsClosedEmbedding.piMap fun i => (hY i).isClosed_range (fi i) |>.isClosedEmbedding_subtypeVal
  have hrange : range f = Pi.map (fun i => (Subtype.val : range (fi i) → Y i)) '' range g := by
    ext x
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨g k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  rw [hrange]
  exact hΦ.isClosedMap _ (isCompact_range hg).isClosed

/-- `k`-ification preserves weak Hausdorffness. -/
theorem isWeakHausdorff_kify {X : Type u} [TopologicalSpace X] (hX : IsWeakHausdorff X) :
    IsWeakHausdorff (kify.{u} X) :=
  isWeakHausdorff_of_injective hX _ WithGeneratedByTopology.continuous_equiv
    WithGeneratedByTopology.equiv.injective

/-- Pointwise evaluation `Hom_C(A, Z) → Z` is continuous. -/
theorem continuous_hom_eval {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z] (a : A) :
    Continuous fun f : Hom.{u} A Z => f a := by
  let pt : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  have h := ContinuousMapGeneratedBy.continuous_precomp (X := tests.{u}) (Z := A) (T := Z) (i := pt)
    (ContinuousMap.const _ a)
  exact (continuous_eval_const (PUnit.unit : pt)).comp h

/-- **Mapping spaces into weak Hausdorff spaces are weak Hausdorff.** -/
theorem isWeakHausdorff_hom {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z]
    (hZ : IsWeakHausdorff Z) : IsWeakHausdorff (Hom.{u} A Z) :=
  isWeakHausdorff_of_injective (isWeakHausdorff_pi' (fun _ : A => Z) fun _ => hZ)
    (fun f a => f a) (continuous_pi fun a => continuous_hom_eval a)
    fun f g h => ContinuousMapGeneratedBy.ext (funext fun a => congrFun h a)

end StableAdams.ConnectiveComplexKTheory.Principalization
