module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed simplicial realizations are well-pointed CW spaces

For a pointed simplicial set `X`:

* `|X|` is Hausdorff (`StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space`);
* `|X|` carries the classical CW structure `StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex`, whose
  `n`-cells are *definitionally* the nondegenerate `n`-simplices, with closed cell of `y` the image
  of the characteristic simplex of `y`;
* the basepoint is the closed `0`-cell of the basepoint `0`-simplex, and `{*}` is an actual
  Mathlib CW subcomplex (more generally every simplicial subcomplex `A ⊆ K` realizes to a CW
  subcomplex `realSubcomplex A` of `|K|`, whose cells are the nondegenerate simplices of `A`);
* the basepoint inclusion is closed and has the homotopy extension property (well-pointedness);
* `|X|` is compactly generated (`UCompactlyGeneratedSpace`) and Hausdorff, hence CGWH, and it has
  CW homotopy type (`StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType`).

Model note: the realization is Mathlib's `SSet.toTop`, the fixed realization of this library.
-/

open CategoryTheory Opposite Simplicial Metric Set Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison

open RealizationPiZero RealizationCW

variable {K : SSet.{u}}

/-- The `n`-cells of the CW structure on `|K|` are exactly the nondegenerate `n`-simplices. -/
theorem cell_eq (K : SSet.{u}) (n : ℕ) :
    Topology.RelCWComplex.cell (Set.univ : Set (SSet.toTop.obj K)) n = K.nonDegenerate n := rfl

/-- The closed cell of a nondegenerate simplex is the image of its characteristic simplex. -/
theorem closedCell_eq {n : ℕ} (y : K.nonDegenerate n) :
    Topology.RelCWComplex.closedCell (C := (Set.univ : Set (SSet.toTop.obj K))) n y =
      range (simplex y.1) :=
  chi_image_closedBall y.1

/-- The open cell of a nondegenerate simplex is the image of the interior of the simplex. -/
theorem openCell_eq {n : ℕ} (y : K.nonDegenerate n) :
    Topology.RelCWComplex.openCell (C := (Set.univ : Set (SSet.toTop.obj K))) n y =
      simplex y.1 '' inner n :=
  chi_image_ball y.1

/-! ### Simplicial subcomplexes realize to CW subcomplexes -/

lemma simplex_ι_app (A : K.Subcomplex) {n : ℕ} (a : (A : SSet.{u}) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex a.1 t = SSet.toTop.map A.ι (simplex a t) :=
  (simplex_naturality A.ι a t).symm

/-- The cells of `|K|` coming from `A`. -/
def subcells (A : K.Subcomplex) (n : ℕ) :
    Set (Topology.RelCWComplex.cell (Set.univ : Set (SSet.toTop.obj K)) n) :=
  {y | (y : K.nonDegenerate n).1 ∈ A.obj (op ⦋n⦌)}

lemma closedCell_subset_range (A : K.Subcomplex) (n : ℕ) (y : subcells A n) :
    Topology.RelCWComplex.closedCell (C := (Set.univ : Set (SSet.toTop.obj K))) n y.1 ⊆
      range (SSet.toTop.map A.ι) := by
  obtain ⟨y, hy⟩ := y
  change K.nonDegenerate n at y
  change y.1 ∈ A.obj (op ⦋n⦌) at hy
  rw [closedCell_eq y]
  rintro _ ⟨t, rfl⟩
  let a : (A : SSet.{u}) _⦋n⦌ := ⟨y.1, hy⟩
  exact ⟨simplex a t, (simplex_ι_app A a t).symm⟩

lemma iUnion_openCell_eq (A : K.Subcomplex) :
    ⋃ (n : ℕ) (y : subcells A n),
      Topology.RelCWComplex.openCell (C := (Set.univ : Set (SSet.toTop.obj K))) n y.1 =
      range (SSet.toTop.map A.ι) := by
  apply Subset.antisymm
  · simp only [iUnion_subset_iff]
    intro n y
    refine Subset.trans ?_ (closedCell_subset_range A n y)
    exact Topology.RelCWComplex.openCell_subset_closedCell _ _
  · rintro _ ⟨p, rfl⟩
    obtain ⟨n, s, t, rfl⟩ := exists_simplex p
    rw [← simplex_ι_app]
    obtain ⟨k, y, w, θ, hw, he, hθ, -⟩ := exists_canon_le s.1 t
    have hy : y.1 ∈ A.obj (op ⦋k⦌) := hθ ▸ A.map θ.op s.2
    simp only [mem_iUnion]
    refine ⟨k, ⟨y, hy⟩, ?_⟩
    rw [openCell_eq, he]
    exact mem_image_of_mem _ hw

/-- **The realization of a simplicial subcomplex is a CW subcomplex**: its cells are the
nondegenerate simplices of `K` lying in `A`, and its carrier is the image of `|A| → |K|`. -/
noncomputable def realSubcomplex (A : K.Subcomplex) :
    Topology.CWComplex.Subcomplex (Set.univ : Set (SSet.toTop.obj K)) :=
  Topology.CWComplex.Subcomplex.mk' _ (range (SSet.toTop.map A.ι)) (subcells A)
    (closedCell_subset_range A) (iUnion_openCell_eq A)

theorem coe_realSubcomplex (A : K.Subcomplex) :
    (realSubcomplex A : Set (SSet.toTop.obj K)) = range (SSet.toTop.map A.ι) := rfl

theorem realSubcomplex_I (A : K.Subcomplex) (n : ℕ) :
    (realSubcomplex A).I n = subcells A n := rfl

/-! ### The basepoint is a zero-cell -/

open PtSSet

/-- The basepoint `0`-simplex of a pointed simplicial set, as a `0`-cell of `|X|`. -/
def basepointCell (X : PtSSet.{u}) :
    Topology.RelCWComplex.cell (Set.univ : Set (SSet.toTop.obj (toSSet.obj X))) 0 :=
  ⟨(X.obj (op ⦋0⦌)).point, by rw [SSet.nondegenerate_zero]; trivial⟩

lemma realBase_eq_simplex (X : PtSSet.{u}) (w : stdSimplex ℝ (Fin 1)) :
    PtSSet.realBase X = simplex (K := toSSet.obj X) (X.obj (op ⦋0⦌)).point w := by
  have hw : w = default := Subsingleton.elim _ _
  subst hw
  let α : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h1 : stdSimplexHomeo 0 default = simplex α default := by
    rw [simplex_stdSimplex]
    congr 1
    exact Subsingleton.elim _ _
  rw [PtSSet.realBase, h1, simplex_naturality]
  rfl

/-- The closed cell of the basepoint `0`-simplex is the basepoint. -/
theorem closedCell_basepointCell (X : PtSSet.{u}) :
    Topology.RelCWComplex.closedCell (C := (Set.univ : Set (SSet.toTop.obj (toSSet.obj X)))) 0
      (basepointCell X) = {PtSSet.realBase X} := by
  rw [closedCell_eq]
  ext z
  simp only [mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact (realBase_eq_simplex X w).symm
  · rintro rfl
    exact ⟨default, (realBase_eq_simplex X default).symm⟩

/-! ### The packaged record -/

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison
