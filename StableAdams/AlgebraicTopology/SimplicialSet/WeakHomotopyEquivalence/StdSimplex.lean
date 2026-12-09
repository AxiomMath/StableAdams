module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Maps between standard simplices are weak equivalences

The realization `|Δ[n]|` is homeomorphic to the convex topological simplex, hence contractible;
every continuous map between contractible spaces is homotopic to a homotopy equivalence, so every
map of simplicial sets with contractible realizations is a weak equivalence
(`isWeakEquivalence_of_contractible`). In particular every `Δ[m] ⟶ Δ[n]`, e.g. a vertex
inclusion or the collapse `Δ[n] ⟶ Δ[0]`, is a weak equivalence (`isWeakEquivalence_stdSimplex_map`).
-/

open CategoryTheory Simplicial ContinuousMap

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

/-- Any two maps into a contractible space are homotopic. -/
lemma homotopic_of_contractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h₁ : f.Homotopic (const X y) := by
    have := Homotopic.comp hy (Homotopic.refl f)
    simpa using this
  have h₂ : g.Homotopic (const X y) := by
    have := Homotopic.comp hy (Homotopic.refl g)
    simpa using this
  exact h₁.trans h₂.symm

instance contractibleSpace_toTop_stdSimplex (n : SimplexCategory) :
    ContractibleSpace (SSet.toTop.obj (SSet.stdSimplex.{u}.obj n)) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.len + 1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  let e : Convexity.StdSimplex ℝ (Fin (n.len + 1)) ≃ₜ stdSimplex ℝ (Fin (n.len + 1)) :=
    { toFun w := ⟨w.weights, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
      invFun x :=
        { weights := Finsupp.equivFunOnFinite.symm x.1
          nonneg := fun i ↦ by simpa using x.2.1 i
          total := by simpa [Finsupp.sum_fintype] using x.2.2 }
      left_inv w := by ext; simp
      right_inv x := by ext; simp
      continuous_toFun := Continuous.subtype_mk
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous _
      continuous_invFun := by
        rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
        exact continuous_subtype_val.congr fun x ↦ by ext; simp }
  exact (n.toTopHomeo.trans e).contractibleSpace

/-- A map of simplicial sets whose realizations are contractible is a weak equivalence. -/
theorem isWeakEquivalence_of_contractible {X Y : SSet.{u}} (f : X ⟶ Y)
    [ContractibleSpace (SSet.toTop.obj X)] [ContractibleSpace (SSet.toTop.obj Y)] :
    SSetW.IsWeakEquivalence f := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv (SSet.toTop.obj X) (SSet.toTop.obj Y)
  exact IsWeakHomotopyEquivalence.of_homotopic (homotopic_of_contractible _ _)
    (IsWeakHomotopyEquivalence.of_homotopyEquiv e)

/-- **Every map between standard simplices is a weak equivalence.** -/
theorem isWeakEquivalence_stdSimplex_map {m n : SimplexCategory} (f : m ⟶ n) :
    SSetW.IsWeakEquivalence (SSet.stdSimplex.{u}.map f) :=
  isWeakEquivalence_of_contractible _

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
