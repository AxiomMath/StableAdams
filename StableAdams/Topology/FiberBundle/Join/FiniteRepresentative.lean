module

public import StableAdams.Topology.FiberBundle.Join.Labels
public import StableAdams.Topology.FiberBundle.Join.WeakJoin

@[expose] public section

/-!
# Representatives of `E^J G` indexed by `Fin (N + 1)`

Supporting API for `weak-topological-join-comparison-and-contraction`.

The pinned discrete join and the analytic circle model parameterize their faces by
`Fin (N + 1)`-indexed labels and `stdSimplex ℝ (Fin (N + 1))`; here a pair `(ℓ, x)` of this shape
is turned into the representative of `E^J G` supported on `{0, …, N}` (`finRep N ℓ x`), jointly
continuously in `(ℓ, x)`.
-/

open Set Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TopJoin

variable {G : Type u}

/-- The index set `{0, …, N}` as an element of `Idx univ`. -/
def rangeIdx (N : ℕ) : Idx (univ : Set ℕ) :=
  ⟨Finset.range (N + 1), ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩, subset_univ _⟩

theorem lt_of_mem_rangeIdx {N : ℕ} (i : (rangeIdx N).1) : (i : ℕ) < N + 1 :=
  Finset.mem_range.1 i.2

/-- The weights `x` reindexed from `Fin (N + 1)` to `{0, …, N}`. -/
def finWeights (N : ℕ) (x : stdSimplex ℝ (Fin (N + 1))) : stdSimplex ℝ (rangeIdx N).1 :=
  ⟨fun i => x.1 ⟨i, lt_of_mem_rangeIdx i⟩, fun i => x.2.1 _, by
    set f : ℕ → ℝ := fun i => if h : i < N + 1 then x.1 ⟨i, h⟩ else 0
    calc ∑ i : (rangeIdx N).1, x.1 ⟨i, lt_of_mem_rangeIdx i⟩
        = ∑ i : (rangeIdx N).1, f i :=
          Finset.sum_congr rfl fun i _ => by
            simp only [f]; split_ifs with h
            · rfl
            · exact absurd (lt_of_mem_rangeIdx i) h
      _ = ∑ i ∈ Finset.range (N + 1), f i := Finset.sum_coe_sort _ f
      _ = ∑ j : Fin (N + 1), f j := (Fin.sum_univ_eq_sum_range f _).symm
      _ = ∑ j : Fin (N + 1), x.1 j := Finset.sum_congr rfl fun j _ => by
          simp only [f]; split_ifs with h
          · rfl
          · exact absurd j.2 h
      _ = 1 := x.2.2⟩

theorem finWeights_apply (N : ℕ) (x : stdSimplex ℝ (Fin (N + 1))) (i : (rangeIdx N).1) :
    (finWeights N x).1 i = x.1 ⟨i, lt_of_mem_rangeIdx i⟩ := rfl

/-- The piece of `(ℓ, x)` over `{0, …, N}`. -/
def finPiece (N : ℕ) (ℓ : Fin (N + 1) → G) (x : stdSimplex ℝ (Fin (N + 1))) :
    Piece G (rangeIdx N).1 :=
  (fun i => ℓ ⟨i, lt_of_mem_rangeIdx i⟩, finWeights N x)

/-- The representative of `E^J G` with labels `ℓ` and weights `x` on `{0, …, N}`. -/
def finRep (N : ℕ) (ℓ : Fin (N + 1) → G) (x : stdSimplex ℝ (Fin (N + 1))) : Rep univ G :=
  ⟨rangeIdx N, finPiece N ℓ x⟩

theorem wt_finRep (N : ℕ) (ℓ : Fin (N + 1) → G) (x : stdSimplex ℝ (Fin (N + 1))) (i : ℕ) :
    wt (finRep N ℓ x) i = if h : i < N + 1 then x.1 ⟨i, h⟩ else 0 := by
  split_ifs with h
  · exact wt_of_mem (finRep N ℓ x) (Finset.mem_range.2 h)
  · exact wt_of_notMem _ (fun h' => h (Finset.mem_range.1 h'))

theorem continuous_finPiece [TopologicalSpace G] (N : ℕ) :
    Continuous fun p : (Fin (N + 1) → G) × stdSimplex ℝ (Fin (N + 1)) => finPiece N p.1 p.2 := by
  refine Continuous.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_fst) ?_
  exact Continuous.subtype_mk (continuous_pi fun i : (rangeIdx N).1 =>
    (continuous_apply (⟨i, lt_of_mem_rangeIdx i⟩ : Fin (N + 1))).comp
      ((continuous_subtype_val (p := fun y : Fin (N + 1) → ℝ => y ∈ stdSimplex ℝ (Fin (N + 1)))).comp
        continuous_snd)) _

theorem continuous_mk_finRep [TopologicalSpace G] (N : ℕ) :
    Continuous fun p : (Fin (N + 1) → G) × stdSimplex ℝ (Fin (N + 1)) =>
      (mk (finRep N p.1 p.2) : EJ G) :=
  (continuous_mk_piece (rangeIdx N)).comp (continuous_finPiece N)

end StableAdams.ArithmeticFractureSquare.TopJoin
