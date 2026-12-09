module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Maps from compactly generated spaces into coproducts

A map `F` from a compactly generated space into `Σ i, Y i` (discrete index set) is continuous
as soon as its index is continuous and, on every compact Hausdorff test space whose image lies in
one summand, the fibre component is continuous. Fibre components are written with the transport
`Sigma.fib p h : Y i` of `p.2` along `h : p.1 = i`.

Generic support for the topological clauses of `graded-may-category-description`.
-/

open TopologicalSpace Topology

namespace StableAdams.SectionedFibrationClassification

universe u v

/-- The second component of a dependent pair, read in a summand known to be its own. -/
def Sigma.fib {ι : Type*} {Y : ι → Type*} (p : Σ i, Y i) {i : ι} (h : p.1 = i) : Y i := h ▸ p.2

lemma Sigma.eq_mk_fib {ι : Type*} {Y : ι → Type*} (p : Σ i, Y i) {i : ι} (h : p.1 = i) :
    p = ⟨i, Sigma.fib p h⟩ := by
  obtain ⟨j, y⟩ := p
  subst h
  rfl

lemma Sigma.fib_mk {ι : Type*} {Y : ι → Type*} (i : ι) (y : Y i) (h : (⟨i, y⟩ : Σ i, Y i).1 = i) :
    Sigma.fib ⟨i, y⟩ h = y := rfl

variable {ι : Type v} [TopologicalSpace ι] [DiscreteTopology ι] {Y : ι → Type u}
  [∀ i, TopologicalSpace (Y i)]

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- A family of points in a summand is continuous iff its inclusion into the coproduct is. -/
lemma continuous_fib_iff {Z : Type*} [TopologicalSpace Z] (q : Z → Σ i, Y i) {i : ι}
    (h : ∀ z, (q z).1 = i) :
    Continuous (fun z => Sigma.fib (q z) (h z)) ↔ Continuous q := by
  rw [Topology.IsEmbedding.sigmaMk.continuous_iff]
  exact continuous_congr fun z => (Sigma.eq_mk_fib (q z) (h z)).symm

/-- **Test criterion for maps into a coproduct.** -/
theorem continuous_sigma_of_compHaus {Z : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    (F : Z → Σ i, Y i) (hr : Continuous fun z => (F z).1)
    (hF : ∀ (i : ι) (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → Z),
      Continuous g → (h : ∀ k, (F (g k)).1 = i) → Continuous fun k => Sigma.fib (F (g k)) (h k)) :
    Continuous F := by
  refine continuous_from_uCompactlyGeneratedSpace F fun S g => ?_
  refine continuous_iff_continuousAt.2 fun k₀ => ?_
  let i := (F (g k₀)).1
  let U : Set S := {k | (F (g k)).1 = i}
  have hU : IsClopen U := (isClopen_discrete {i}).preimage (hr.comp g.continuous)
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  have hc := hF i U (fun k => g k.1) (g.continuous.comp continuous_subtype_val) fun k => k.2
  have hon : ContinuousOn (F ∘ g) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_fib_iff (fun k : U => F (g k.1)) fun k => k.2).1 hc
  exact hon.continuousAt (hU.isOpen.mem_nhds rfl)

end StableAdams.SectionedFibrationClassification
