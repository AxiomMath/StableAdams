module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.OpenCell
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CoherentTopology
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CWComplex
import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set Metric
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.RealizationCW

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L)

abbrev PointFibre (y : |L|) := {x : |K| // SSet.toTop.map f x = y}

def sectionPoint (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) (y : |L|) : PointFibre f y :=
  ⟨SSet.toTop.map s y, by
    change (SSet.toTop.map s ≫ SSet.toTop.map f) y = y
    rw [← Functor.map_comp, hs, SSet.toTop.map_id]
    rfl⟩

theorem point_fibre_cw (y : |L|) :
    Nonempty (CWComplex (univ : Set (PointFibre f y))) := by
  obtain ⟨m, σ, b, hb, rfl⟩ := CompactFactor.exists_canon_point y
  exact actual_fibre_cw f σ b hb

variable {m : ℕ} (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

def sectionIndexed (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) : Cell f σ 0 :=
  ⟨sectionCell f σ s hs,
    (cell_dimension f σ (sectionCell f σ s hs)).trans (sectionCell_dimension f σ s hs)⟩

theorem sectionIndexed_value (hb : ∀ j, 0 < b j) (s : L ⟶ K) (hs : s ≫ f = 𝟙 L)
    (x : Fin 0 → ℝ) :
    cellChi f σ b (sectionIndexed f σ s hs) hb x =
      sectionPoint f s hs (simplex σ.1 b) := by
  apply Subtype.ext
  let w := indexedDisk f σ b (sectionIndexed f σ s hs) hb (clamp 0 x)
  have hw : w.1 = b := by
    have h := w.2
    change stdSimplex.map (fun i : Fin (m + 1) ↦ i) w.1 = b at h
    exact (stdSimplex.map_id_apply w.1).symm.trans h
  change simplex (s.app _ σ.1) w.1 = SSet.toTop.map s (simplex σ.1 b)
  rw [hw]
  exact (simplex_naturality s σ.1 b).symm

theorem section_openCell (hb : ∀ j, 0 < b j) (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) :
    cellChi f σ b (sectionIndexed f σ s hs) hb '' ball 0 1 =
      {sectionPoint f s hs (simplex σ.1 b)} := by
  ext z
  constructor
  · rintro ⟨x, _, rfl⟩
    exact sectionIndexed_value f σ b hb s hs x
  · rintro rfl
    exact ⟨0, by simp, sectionIndexed_value f σ b hb s hs 0⟩

theorem point_fibre_cw_section (y : |L|) (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) :
    ∃ cw : CWComplex (univ : Set (PointFibre f y)),
      ∃ c : cw.cell 0, cw.map 0 c '' ball 0 1 = {sectionPoint f s hs y} := by
  obtain ⟨m, σ, b, hb, rfl⟩ := CompactFactor.exists_canon_point y
  exact ⟨fibreCW f σ b hb, sectionIndexed f σ s hs, section_openCell f σ b hb s hs⟩

theorem point_fibre_compactlyGenerated (y : |L|) :
    UCompactlyGeneratedSpace.{u} (PointFibre f y) := by
  let : CWComplex (univ : Set (PointFibre f y)) := Classical.choice (point_fibre_cw f y)
  let : UCompactlyGeneratedSpace.{u} (univ : Set (PointFibre f y)) :=
    StableAdams.ArithmeticFractureSquare.CWHEP.uCompactlyGeneratedSpace_relCW (C := univ) (D := ∅)
  exact uCompactlyGeneratedSpace_of_coinduced
    (Homeomorph.Set.univ (PointFibre f y)).continuous
    (Homeomorph.Set.univ (PointFibre f y)).isQuotientMap.eq_coinduced

end StableAdams.ArithmeticFractureSquare.SlicedFibre
