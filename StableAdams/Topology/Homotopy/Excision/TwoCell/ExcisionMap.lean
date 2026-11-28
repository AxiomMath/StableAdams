module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.Triad
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.Excision.TwoCell.GeometricInjectivity
import StableAdams.Topology.Homotopy.Excision.TwoCell.GeometricSurjectivity
import StableAdams.Topology.Homotopy.Excision.TwoCell.RadialComparison

@[expose] public section

/-!
# Two-cell relative excision

**Excision for a layer of cells and one opposite cell.** Let `A` be a pointed Hausdorff space,
`B = A ∪_α ⊔_{k ∈ K} D^{r+1}` (`hB`, any family `K` of cells, arbitrary cardinality, any
attaching map), `C = A ∪ D^{s+1}` (`hC`, one cell) and `D = B ∪_A C` (an actual pushout `sq` in
`TopCat`). The actual inclusion-induced map `e_j = (iB)_* : π_j(B, A) → π_j(D, C)` of the public
relative cube groups (the subspaces are the actual images of `A` and `C`)
is surjective for `3 ≤ j ≤ r + s` and bijective for `3 ≤ j < r + s` (`j = n + 3`, the map is
`RelHomotopyGroup.mapHom (n + 1) (eMap …)`).

`D^{a}` is the closed unit ball of a real inner product space of dimension `a` (any universe;
`EuclideanSpace ℝ (Fin a)` is the standard instance).

* `eMap_surjective`, `eMap_injective`: the two halves, for every Hausdorff `A` (no CW structure
  on `A` and no bound `r, s ≥ 2` is needed by the argument).

Proof: the comparisons `(D, C) ≅ (D, D \ P)` and
`(B, A) ≅ (D \ q, D \ (P ∪ q))` (`vMap_bijective`, `uMap_bijective`: radial deformations and the
pair five lemma) commute with `e` and the inclusion `w` (`vMap_comp_eMap`); the representative
argument `geo_surj` puts `v_*[f]` in the image of `w_*`; the homotopy argument `geo_inj`, in
dimension `j + 1 ≤ r + s`, identifies the `u_*`-images. No sign or orientation statement is
involved: we work directly in the top-face convention of the cube model (the separator of the
bottom-face convention is used through the reflection of the last coordinate).
-/

open Set Metric Topology CategoryTheory Limits
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Type u}
  {A B C D : TopCat.{u}}
  {hB : CellAttach (E := E) (K := K) A B} {hC : CellAttach (E := F) (K := PUnit.{u + 1}) A C}
  {iB : B ⟶ D} {iC : C ⟶ D} {r s : ℕ}

/-- **Surjectivity** of `e_j` for `3 ≤ j ≤ r + s` (`j = n + 3`). -/
theorem eMap_surjective (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    [T2Space A] (sq : IsPushout hB.j hC.j iB iC) (a₀ : A) (n : ℕ) (hn : n + 3 ≤ r + s) :
    Function.Surjective (RelHomotopyGroup.mapHom (n + 1) (eMap hB hC sq a₀)) := by
  haveI := t2Space_D hB hC sq
  intro x
  induction x using Quotient.inductionOn with
  | h f =>
  obtain ⟨v, hv, w, hw, f₁, hf⟩ := geo_surj (sq := sq) hr hs a₀ n hn f
  obtain ⟨y, hy⟩ := (uMap_bijective (sq := sq) a₀ v hv w hw (n + 1)).2 ⟦f₁⟧
  refine ⟨y, (vMap_bijective (sq := sq) a₀ v hv (n + 1)).1 ?_⟩
  have h1 : RelHomotopyGroup.mapHom (n + 1) (vMap (sq := sq) a₀ v hv) ⟦f⟧ =
      RelHomotopyGroup.mapHom (n + 1) (wMap (sq := sq) a₀ v hv w hw) ⟦f₁⟧ :=
    Quotient.sound hf
  rw [h1, ← hy]
  have h2 := congrArg (fun φ => φ y) (RelHomotopyGroup.mapHom_comp (n := n + 1)
    (vMap (sq := sq) a₀ v hv) (eMap hB hC sq a₀))
  have h3 := congrArg (fun φ => φ y) (RelHomotopyGroup.mapHom_comp (n := n + 1)
    (wMap (sq := sq) a₀ v hv w hw) (uMap (sq := sq) a₀ v hv w hw))
  simp only [MonoidHom.coe_comp, Function.comp_apply] at h2 h3
  rw [h2, h3, vMap_comp_eMap]

/-- **Injectivity** of `e_j` for `3 ≤ j < r + s` (`j = n + 3`). -/
theorem eMap_injective (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    [T2Space A] (sq : IsPushout hB.j hC.j iB iC) (a₀ : A) (n : ℕ) (hn : n + 4 ≤ r + s) :
    Function.Injective (RelHomotopyGroup.mapHom (n + 1) (eMap hB hC sq a₀)) := by
  haveI := t2Space_D hB hC sq
  intro x₁ x₂ hx
  induction x₁ using Quotient.inductionOn with
  | h c1 =>
  induction x₂ using Quotient.inductionOn with
  | h c2 =>
  have h : RelGenLoop.Homotopic (RelGenLoop.map (eMap hB hC sq a₀) c1)
      (RelGenLoop.map (eMap hB hC sq a₀) c2) := Quotient.exact hx
  obtain ⟨v, hv, w, hw, c1', c2', hc1, hc2, h'⟩ := geo_inj (sq := sq) hr hs a₀ n hn c1 c2 h
  have e1 : (⟦c1⟧ : π_rel (n + 1 + 2) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩) = ⟦c1'⟧ :=
    Quotient.sound hc1
  have e2 : (⟦c2⟧ : π_rel (n + 1 + 2) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩) = ⟦c2'⟧ :=
    Quotient.sound hc2
  rw [e1, e2]
  apply (uMap_bijective (sq := sq) a₀ v hv w hw (n + 1)).1
  exact Quotient.sound h'

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell
