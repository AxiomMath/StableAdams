module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Covering.Proper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological inputs for the extension of coverings

* **`NormalUnibranch`**: the analytic unibranch property of normal complex varieties. For an
  integrally closed domain `B` of finite type over `ℂ`, a nonzero `h ∈ B` and a point `x` of
  `{h = 0}`, there are arbitrarily small neighbourhoods `V` of `x` with `V ∩ {h ≠ 0}` preconnected.
  This is Zariski's theorem on the analytic irreducibility of normal points. It is a stated
  predicate that is **not** proved in this file and is used only as an
  explicit hypothesis.
* `isPreconnected_of_unibranch`: a dense open subset of a preconnected space that is unibranch at
  every point of its complement is preconnected.
* `surjective_of_isCoveringMap`: a finite covering with nonempty total space over a preconnected
  base is surjective.
-/

noncomputable section

open Set Topology Filter StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Analytic unibranchness of normal complex varieties** (the stated prerequisite). -/
def NormalUnibranch : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [IsIntegrallyClosed B]
    [Algebra.FiniteType ℂ B] (h : B), h ≠ 0 → ∀ x : AffPt B, x h = 0 →
      ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ {y | y h ≠ 0})

/-- **Dense open unibranch subsets of preconnected spaces are preconnected.** -/
theorem isPreconnected_of_unibranch {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {O : Set E} (hOd : Dense O)
    (hub : ∀ x ∉ O, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O)) :
    IsPreconnected O := by
  intro u v hu hv hOuv ⟨a, haO, hau⟩ ⟨b, hbO, hbv⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  set A := closure (O ∩ u)
  set A' := closure (O ∩ v)
  have hdisj : A ∩ A' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxA, hxA'⟩
    by_cases hxO : x ∈ O
    · rcases hOuv hxO with hxu | hxv
      · obtain ⟨y, hyu, hyO, hyv⟩ := mem_closure_iff_nhds.1 hxA' u (hu.mem_nhds hxu)
        exact (Set.eq_empty_iff_forall_notMem.1 hne) y ⟨hyO, hyu, hyv⟩
      · obtain ⟨y, hyv, hyO, hyu⟩ := mem_closure_iff_nhds.1 hxA v (hv.mem_nhds hxv)
        exact (Set.eq_empty_iff_forall_notMem.1 hne) y ⟨hyO, hyu, hyv⟩
    · obtain ⟨V, hV, -, hVc⟩ := hub x hxO univ univ_mem
      obtain ⟨y, hyV, hyO, hyu⟩ := mem_closure_iff_nhds.1 hxA V hV
      obtain ⟨y', hy'V, hy'O, hy'v⟩ := mem_closure_iff_nhds.1 hxA' V hV
      obtain ⟨w, ⟨hwV, hwO⟩, hwu, hwv⟩ := hVc u v hu hv (fun z hz => hOuv hz.2)
        ⟨y, ⟨hyV, hyO⟩, hyu⟩ ⟨y', ⟨hy'V, hy'O⟩, hy'v⟩
      exact (Set.eq_empty_iff_forall_notMem.1 hne) w ⟨hwO, hwu, hwv⟩
  have hcover : A ∪ A' = univ := by
    rw [← closure_union, ← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left hOuv]
    exact hOd.closure_eq
  have hclopen : IsClopen A := by
    refine ⟨isClosed_closure, ?_⟩
    have : A = A'ᶜ := by
      ext x
      constructor
      · intro hx hx'; exact (Set.eq_empty_iff_forall_notMem.1 hdisj) x ⟨hx, hx'⟩
      · intro hx
        have := hcover ▸ (Set.mem_univ x)
        rcases this with h | h
        · exact h
        · exact absurd h hx
    rw [this]; exact isClosed_closure.isOpen_compl
  rcases isClopen_iff.1 hclopen with h | h
  · exact (Set.eq_empty_iff_forall_notMem.1 h) a (subset_closure ⟨haO, hau⟩)
  · have hb : b ∈ A' := subset_closure ⟨hbO, hbv⟩
    have ha : b ∈ A := h ▸ Set.mem_univ b
    exact (Set.eq_empty_iff_forall_notMem.1 hdisj) b ⟨ha, hb⟩

/-- **Finite coverings over a preconnected base are surjective** (for nonempty total space). -/
theorem surjective_of_isCoveringMap {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [PreconnectedSpace Y] [Nonempty E] {f : E → Y} (hf : IsCoveringMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) : Function.Surjective f := by
  have hclopen : IsClopen (Set.range f) :=
    ⟨(hf.isClosedMap_of_finite hfin).isClosed_range, hf.isOpenMap.isOpen_range⟩
  rcases isClopen_iff.1 hclopen with h | h
  · obtain ⟨e⟩ := ‹Nonempty E›
    exact absurd h (Set.Nonempty.ne_empty ⟨f e, e, rfl⟩)
  · exact fun y => (h ▸ Set.mem_univ y : y ∈ Set.range f)

end Artin

end StableAdams.EtaleHomotopyType
