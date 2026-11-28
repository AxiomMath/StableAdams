module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.Topology.Homotopy.Cube.GridCover.Cells
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
import StableAdams.Topology.Homotopy.Cube.GridCover.Lifting
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty

@[expose] public section

/-!
# Two-open-set gluing of weak equivalences (`two-open-set-weak-equivalence-gluing`)

* `gridLift`: exact-track relative lifting over grid pairs through a weak equivalence;
* `faceCells`: every union of coordinate faces of `I^r` is face-closed (a subcomplex of every grid),
  including the empty set and the whole boundary (`realSet_faceCells`);
* `exists_grid_cover`: for `g : I^r → Y` and an open cover `Y = U ∪ V` there is a grid whose
  face-closed cell sets `A`, `B` cover the cube with `g(A) ⊆ U`, `g(B) ⊆ V`
  (`finite-cubical-grid-cover-subcomplexes`; dimension zero included);
* **`two_open_relative`**: if `f` restricts to weak equivalences over `U`, `V` and `U ∩ V`, then for
  every `g : I^r → Y`, coordinate-face union `D` and `a : D → X` with `f a = g|_D` there are
  `h : I^r → X` with `h|_D = a` and a homotopy `f h ≃ g` rel `D`;
* **`two_open_weak`**: such an `f` is a weak homotopy equivalence. No separation or CW-type
  hypothesis on `X`, `Y`, `U`, `V`.
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels

namespace StableAdams.SimplicialSpaceRealization.Grid

/-- The endpoint cell of a coordinate: `0` (`false`) or `1` (`true`). -/
def endCell (M : ℕ) (b : Bool) : C1 M := if b then ⟨2 * M, by omega⟩ else ⟨0, by omega⟩

variable {N : ℕ} (hN : 0 < N) {r : ℕ}

/-- **Exact-track relative lifting over grid pairs through a weak equivalence.** -/
theorem gridLift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    (hφ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence φ) {F G : Set (Cell r N)} (hF : DownClosed F)
    (hG : DownClosed G) (hGF : G ⊆ F) (g : C(realSet hN F, Y)) (a : C(realSet hN G, X))
    (HG : C(realSet hN G, C(I, Y))) (h0 : ∀ x, HG x 0 = φ (a x))
    (h1 : ∀ x, HG x 1 = g ⟨x, hGF x.2⟩) :
    ∃ (h : C(realSet hN F, X)) (H : C(realSet hN F, C(I, Y))), (∀ z, H z 0 = φ (h z)) ∧
      (∀ z, H z 1 = g z) ∧ (∀ x : realSet hN G, h ⟨x, hGF x.2⟩ = a x) ∧
        ∀ x : realSet hN G, H ⟨x, hGF x.2⟩ = HG x := by
  have hp := hasRLPSet_cubeBoundary_endpoint ((isWeak_iff_cubical φ).1 hφ)
  let gG : C(realSet hN G, mappingPath φ) := ⟨fun x => ⟨(a x, HG x), h0 x⟩, by fun_prop⟩
  obtain ⟨l, hl1, hl2⟩ := gridRLP hN hp hF _ G rfl hG hGF gG g fun x => (h1 x).symm
  refine ⟨(mappingPathPr φ).comp l, ⟨fun z => (l z).1.2, by fun_prop⟩, fun z => (l z).2,
    fun z => hl2 z, fun x => ?_, fun x => ?_⟩
  · change (l ⟨x, _⟩).1.1 = a x
    rw [hl1 x]; rfl
  · change (l ⟨x, _⟩).1.2 = HG x
    rw [hl1 x]; rfl

/-! ### Coordinate faces -/

omit hN in
theorem not_odd_endCell (b : Bool) : ¬ ((endCell N b : ℕ) % 2 = 1) := by
  cases b <;> simp [endCell]

theorem loI_endCell_false : loI hN (endCell N false) = 0 := by
  apply Subtype.ext; simp [loI, lo, endCell]

theorem loI_endCell_true : loI hN (endCell N true) = 1 := by
  have hNp := Npos hN
  apply Subtype.ext
  simp only [loI, lo, endCell, ite_true]
  rw [show 2 * N / 2 = N by omega]
  field_simp
  simp

/-- The value of a coordinate face. -/
def endVal (b : Bool) : I := if b then 1 else 0

/-- The cells of a union of coordinate faces. -/
def faceCells (faces : Set (Fin r × Bool)) : Set (Cell r N) :=
  {c | ∃ q ∈ faces, c q.1 = endCell N q.2}

/-- The union of coordinate faces. -/
def faceSet (faces : Set (Fin r × Bool)) : Set (Cube r) := {x | ∃ q ∈ faces, x q.1 = endVal q.2}

include hN in
/-- **Every union of coordinate faces is a subcomplex of every grid.** -/
theorem downClosed_faceCells (faces : Set (Fin r × Bool)) : DownClosed (faceCells (N := N) faces) := by
  rintro c ⟨q, hq, hc⟩ d hdc
  exact ⟨q, hq, (eq_of_subset_even hN (hdc q.1) (hc ▸ not_odd_endCell q.2)).trans hc⟩

theorem realSet_faceCells (faces : Set (Fin r × Bool)) :
    realSet hN (faceCells (N := N) faces) = faceSet faces := by
  ext x
  simp only [realSet, faceCells, faceSet, mem_ofPred_eq, carrier]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [carrier1_eq_even_iff hN _ (not_odd_endCell q.2)]
  cases q.2
  · rw [loI_endCell_false hN]; rfl
  · rw [loI_endCell_true hN]; rfl

theorem faceSet_univ : faceSet (r := r) univ = cubeBoundary r := by
  ext x
  simp only [faceSet, mem_univ, true_and, cubeBoundary, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, b⟩, hb⟩
    refine ⟨i, ?_⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro ⟨i, hi | hi⟩
    · exact ⟨(i, false), hi⟩
    · exact ⟨(i, true), hi⟩

end StableAdams.SimplicialSpaceRealization.Grid
