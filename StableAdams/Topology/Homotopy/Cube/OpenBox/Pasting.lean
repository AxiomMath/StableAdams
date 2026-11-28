module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.PastingDefs
import Mathlib.Tactic.Linter.Style

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
open StableAdams.CubicalRelativeHomotopy StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

universe u

namespace StableAdams.CubicalRelativeHomotopy

/-- Finite closed pasting on the jar: the bottom face `{t = 0}` and the side set
`{x ∈ ∂Iⁿ}` are closed and cover the jar, so a single continuous map on the jar is
determined by the bottom and side data. No separation property of `Y` is used. -/
theorem jarPasting : OpenBoxPasting.PastingOutput.{u} := by
  intro n Y _ f h hcomp
  classical
  -- coordinates of a jar point: time `t` and space `x`
  have hx : Continuous (fun z : Jar n => (Cube.splitAtLast z.val).2) :=
    continuous_snd.comp (Cube.splitAtLast.continuous.comp continuous_subtype_val)
  have ht : Continuous (fun z : Jar n => (Cube.splitAtLast z.val).1) :=
    continuous_fst.comp (Cube.splitAtLast.continuous.comp continuous_subtype_val)
  have hmem : ∀ z : Jar n, (Cube.splitAtLast z.val).1 = 0 ∨
      (Cube.splitAtLast z.val).2 ∈ Cube.boundary (Fin n) :=
    fun z => Cube.mem_boundaryJar_iff_splitAtLast.mp z.2
  have hB : IsClosed {z : Jar n | (Cube.splitAtLast z.val).1 = 0} :=
    isClosed_eq ht continuous_const
  have hbd : IsClosed (Cube.boundary (Fin n)) := by
    have : Cube.boundary (Fin n) = ⋃ i : Fin n, ({y : Q n | y i = 0} ∪ {y : Q n | y i = 1}) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have hS : IsClosed {z : Jar n | (Cube.splitAtLast z.val).2 ∈ Cube.boundary (Fin n)} :=
    hbd.preimage hx
  let g : Jar n → Y := fun z =>
    if h0 : (Cube.splitAtLast z.val).1 = 0 then f (Cube.splitAtLast z.val).2
    else h (⟨(Cube.splitAtLast z.val).2, (hmem z).resolve_left h0⟩, (Cube.splitAtLast z.val).1)
  have hgB : ContinuousOn g {z : Jar n | (Cube.splitAtLast z.val).1 = 0} := by
    refine ((f.continuous.comp hx).continuousOn).congr ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    simp only [g, dite_eq_left hz, Function.comp]
  have hgS : ContinuousOn g {z : Jar n | (Cube.splitAtLast z.val).2 ∈ Cube.boundary (Fin n)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hψ : Continuous (fun w : {z : Jar n | (Cube.splitAtLast z.val).2 ∈ Cube.boundary (Fin n)} =>
        ((⟨(Cube.splitAtLast w.1.val).2, w.2⟩ : Boundary n), (Cube.splitAtLast w.1.val).1)) :=
      Continuous.prodMk (Continuous.subtype_mk (hx.comp continuous_subtype_val) _)
        (ht.comp continuous_subtype_val)
    refine (h.continuous.comp hψ).congr ?_
    intro w
    show _ = g w.1
    simp only [g]
    split_ifs with h0
    · have := hcomp ⟨(Cube.splitAtLast w.1.val).2, w.2⟩
      show h (_, (Cube.splitAtLast w.1.val).1) = f _
      rw [h0]
      exact this.symm
    · rfl
  have hcov : {z : Jar n | (Cube.splitAtLast z.val).1 = 0} ∪
      {z : Jar n | (Cube.splitAtLast z.val).2 ∈ Cube.boundary (Fin n)} = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hmem z
  have hcont : Continuous g := by
    have := ContinuousOn.union_of_isClosed hgB hgS hB hS
    rw [hcov] at this
    exact continuousOn_univ.mp this
  refine ⟨⟨g, hcont⟩, ?_, ?_⟩
  · intro z h0
    show g z = _
    simp only [g]
    rw [dite_eq_left h0]
  · intro z b t hz
    have hz1 : (Cube.splitAtLast z.val).1 = t := congrArg Prod.fst hz
    have hz2 : (Cube.splitAtLast z.val).2 = b.val := congrArg Prod.snd hz
    show g z = _
    simp only [g]
    by_cases h0 : (Cube.splitAtLast z.val).1 = 0
    · rw [dite_eq_left h0]
      have ht0 : t = 0 := hz1 ▸ h0
      subst ht0
      rw [hz2]
      exact hcomp b
    · rw [dite_eq_right h0]
      congr 1
      exact Prod.ext (Subtype.ext hz2) hz1

end StableAdams.CubicalRelativeHomotopy
