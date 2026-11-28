module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CWComplex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set Metric
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm
open StableAdams.ArithmeticFractureSquare.SlicedFibre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedSubcomplex

variable {K L : SSet.{u}}

theorem simplex_mem_range_iff (A : K.Subcomplex) {n : ℕ} (τ : K.nonDegenerate n)
    (w : stdSimplex ℝ (Fin (n + 1))) (hw : ∀ i, 0 < w i) :
    simplex τ.1 w ∈ range (SSet.toTop.map A.ι) ↔ τ.1 ∈ A.obj _ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, η, t, ht, rfl⟩ := CompactFactor.exists_canon_point x
    let η' : K.nonDegenerate k := ⟨η.1.1,
      (SSet.Subcomplex.mem_nonDegenerate_iff A η.1).1 η.2⟩
    have he : simplex η'.1 t = simplex τ.1 w := by
      rw [simplex_naturality] at hx
      exact hx
    obtain ⟨hkn, hη, _⟩ := canon_unique η' τ t w ht hw he
    subst n
    have hh : η' = τ := eq_of_heq hη
    rw [← hh]
    exact η.1.2
  · intro hτ
    let t : (A : SSet.{u}) _⦋n⦌ := ⟨τ.1, hτ⟩
    refine ⟨simplex t w, ?_⟩
    exact simplex_naturality A.ι t w

variable (f : K ⟶ L) {m : ℕ} (σ : L.nonDegenerate m)
    (b : stdSimplex ℝ (Fin (m + 1)))

def carrier (A : K.Subcomplex) : Set (ActualFibre f σ b) :=
  Subtype.val ⁻¹' range (SSet.toTop.map A.ι)

theorem carrier_closed (A : K.Subcomplex) : IsClosed (carrier f σ b A) :=
  (ClosedMono.isClosedEmbedding_toTop_map A.ι).isClosed_range.preimage continuous_subtype_val

theorem characteristic_mem_carrier_iff (A : K.Subcomplex) (c : FibreCell f σ)
    (w : Slice c.α.toOrderHom b) (hw : ∀ i, 0 < w.1 i) :
    characteristic f σ b c w ∈ carrier f σ b A ↔ c.τ.1 ∈ A.obj _ :=
  simplex_mem_range_iff A c.τ w.1 hw

def selected (A : K.Subcomplex) (d : ℕ) : Set (Cell f σ d) :=
  {c | c.1.τ.1 ∈ A.obj _}

theorem selected_openCell_union (hb : ∀ j, 0 < b j) (A : K.Subcomplex) :
    (⋃ (d : ℕ) (c : selected f σ A d),
      cellChi f σ b c.1 hb '' ball 0 1) = carrier f σ b A := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨d, c, x, hx, rfl⟩
    rw [cellChi_of_mem f σ b c.1 hb (ball_subset_closedBall hx)]
    exact (characteristic_mem_carrier_iff f σ b A c.1.1 _
      ((indexedDisk_pos_iff f σ b c.1 hb ⟨x, ball_subset_closedBall hx⟩).2 hx)).2 c.2
  · intro hz
    obtain ⟨c, w, hw, rfl⟩ := characteristic_cover f σ b hb z
    have hc := (characteristic_mem_carrier_iff f σ b A c w hw).1 hz
    let e : Cell f σ (∑ j, blockDim c.α.toOrderHom j) := ⟨c, rfl⟩
    refine ⟨_, ⟨e, hc⟩, ?_⟩
    rw [cellChi_image_ball]
    exact ⟨w, hw, rfl⟩

def slicedCWSubcomplex (hb : ∀ j, 0 < b j) (A : K.Subcomplex) :
    letI := fibreCW f σ b hb
    CWComplex.Subcomplex (univ : Set (ActualFibre f σ b)) := by
  letI := fibreCW f σ b hb
  refine ⟨carrier f σ b A, selected f σ A, carrier_closed f σ b A, ?_⟩
  change (∅ ∪ ⋃ (d : ℕ) (c : selected f σ A d),
    cellChi f σ b c.1 hb '' ball 0 1) = carrier f σ b A
  rw [empty_union]
  exact selected_openCell_union f σ b hb A

theorem carrier_inf (hb : ∀ j, 0 < b j) (A B : K.Subcomplex) :
    carrier f σ b (A ⊓ B) = carrier f σ b A ∩ carrier f σ b B := by
  ext z
  obtain ⟨c, w, hw, rfl⟩ := characteristic_cover f σ b hb z
  simp only [mem_inter_iff, characteristic_mem_carrier_iff f σ b _ c w hw]
  rfl

theorem carrier_sup (hb : ∀ j, 0 < b j) (A B : K.Subcomplex) :
    carrier f σ b (A ⊔ B) = carrier f σ b A ∪ carrier f σ b B := by
  ext z
  obtain ⟨c, w, hw, rfl⟩ := characteristic_cover f σ b hb z
  simp only [mem_union, characteristic_mem_carrier_iff f σ b _ c w hw]
  rfl

end StableAdams.ArithmeticFractureSquare.SlicedSubcomplex
