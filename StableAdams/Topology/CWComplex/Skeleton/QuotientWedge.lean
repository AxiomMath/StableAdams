module

public import StableAdams.Topology.CWComplex.Abstract.Attachment
public import StableAdams.Topology.CWComplex.Abstract.DiskPair
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient of a relative cell attachment is the wedge of the cell quotients

For a family of pairs `j i : A i ⟶ B i` (embeddings) and attaching maps `a i : A i → X`, let
`Y = CatAttach hj a = X ∪_{⊔ a_i} ⊔_i B_i` be the actual ordinary attachment of
`StableAdams.ArithmeticFractureSquare.CWCat` (the ordinary pushout, quotient topology), with `X → Y` (`catInBase`) and the cell
maps `B i → Y` (`catInCell`). Write `Y/X = pushP (collapseAttach Y (range catInBase))` for the ordinary quotient
and `B i/A i = pushP (collapseAttach (B i) (range (j i)))` for the cell quotient (when `A i = ∅`, e.g. a zero-cell
`∂𝔻 0 = ∅`, this is `B i ⊔ ∗`: a zero-cell contributes `S⁰`, and no extra cell is attached at the basepoint).

* **`attWedgeHomeo : Y/X ≃ₜ ⋁_i B i/A i`** (the indexed wedge `IndexedWedge` of `StableAdams.ArithmeticFractureSquare`, at the collapsed
  points), built from the universal properties `catAttachDesc`, `Pushout.desc`, `IndexedWedge.lift`;
* **`attWedgeHomeo_cell`**: the actual cell quotient maps — `Y/X ⟵ B i` composed with the homeomorphism is
  `incl i ∘ (B i ⟶ B i/A i)`; **`attWedgeHomeo_pt`**: the collapsed point goes to the wedge point;
* **`attWedgeHomeo_symm_incl`**: the inverse on summands is the descent of the cell map `B i → Y → Y/X`.

`sW j` is `Sing (⋁_i B i/A i)`, pointed at the wedge point, and `diskC n` is the family of
characteristic disk pairs `∂𝔻 (n i) ⟶ 𝔻 (n i)` (all dimensions, zero-cells included) as relative
CW complexes.
-/

open CategoryTheory Limits Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section Wedge

variable {ι : Type} {A B : ι → TopCat.{0}} {j : ∀ i, A i ⟶ B i} {X : Type} [TopologicalSpace X]
  (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X))

/-- The attachment `Y`, as a space. -/
abbrev attY : TopCat.{0} := TopCat.of (CatAttach hj a)

/-- The image of the old space. -/
abbrev attBase : Set (attY hj a) := range (catInBase hj a)

/-- The cell quotient `B i / A i`. -/
abbrev cellQ (j : ∀ i, A i ⟶ B i) (i : ι) : TopCat.{0} := quot (B i) (range (j i))

/-- The collapsed point of the cell quotient. -/
abbrev cellPt (j : ∀ i, A i ⟶ B i) (i : ι) : cellQ j i := quotPt (B i) (range (j i))

/-- The wedge `⋁_i B i / A i`. -/
abbrev attW (j : ∀ i, A i ⟶ B i) : Type := IndexedWedge (fun i => cellPt j i)

/-- The map `Y ⟶ ⋁_i B i/A i` collapsing `X`. -/
def attToW : C(CatAttach hj a, attW j) :=
  catAttachDesc hj a (ContinuousMap.const _ IndexedWedge.base)
    (fun i => (IndexedWedge.incl (p₀ := fun i => cellPt j i) i).comp (quotMap (B i) (range (j i))).hom)
    (fun i z => by
      change IndexedWedge.incl (p₀ := fun i => cellPt j i) i (quotMap (B i) (range (j i)) (j i z)) =
        IndexedWedge.base
      rw [quotMap_mem (B i) (range (j i)) (j i z) ⟨z, rfl⟩]
      exact IndexedWedge.incl_base i)

/-- `Y/X ⟶ ⋁_i B i/A i`. -/
def toWedge : C(quot (attY hj a) (attBase hj a), attW j) :=
  ⟨Pushout.desc (attToW hj a) (fun _ => IndexedWedge.base) (by
      rintro ⟨_, x, rfl⟩
      rfl),
    Pushout.continuous_of (attToW hj a).continuous continuous_const⟩

/-- The cell map `B i/A i ⟶ Y/X`. -/
def cellToQ (i : ι) : C(cellQ j i, quot (attY hj a) (attBase hj a)) :=
  ⟨Pushout.desc (fun b => quotMap (attY hj a) (attBase hj a) (catInCell hj a i b))
      (fun _ => quotPt (attY hj a) (attBase hj a)) (by
        rintro ⟨_, z, rfl⟩
        change quotMap (attY hj a) (attBase hj a) (catInCell hj a i (j i z)) = _
        rw [catInCell_j hj a i z]
        exact quotMap_mem _ _ _ ⟨_, rfl⟩),
    Pushout.continuous_of ((quotMap (attY hj a) (attBase hj a)).hom.continuous.comp
      (catInCell hj a i).continuous) continuous_const⟩

/-- `⋁_i B i/A i ⟶ Y/X`. -/
def fromWedge : C(attW j, quot (attY hj a) (attBase hj a)) :=
  IndexedWedge.lift (fun i => cellToQ hj a i) (quotPt (attY hj a) (attBase hj a)) (fun _ => rfl)

theorem fromWedge_toWedge (q : quot (attY hj a) (attBase hj a)) : fromWedge hj a (toWedge hj a q) = q := by
  induction q using Pushout.ind with
  | hB y =>
    induction y using Pushout.ind with
    | hB b => rfl
    | hX x => exact (quotMap_mem (attY hj a) (attBase hj a) _ ⟨x, rfl⟩).symm
  | hX _ => rfl

theorem toWedge_fromWedge (w : attW j) : toWedge hj a (fromWedge hj a w) = w := by
  induction w using IndexedWedge.ind with
  | hb => rfl
  | hi i z =>
    induction z using Pushout.ind with
    | hB b => rfl
    | hX _ => exact (IndexedWedge.incl_base i).symm

/-- **`Y/X ≃ₜ ⋁_i B i/A i`.** -/
def attWedgeHomeo : quot (attY hj a) (attBase hj a) ≃ₜ attW j where
  toFun := toWedge hj a
  invFun := fromWedge hj a
  left_inv := fromWedge_toWedge hj a
  right_inv := toWedge_fromWedge hj a
  continuous_toFun := (toWedge hj a).continuous
  continuous_invFun := (fromWedge hj a).continuous

/-- **The actual cell quotient maps.** -/
theorem attWedgeHomeo_cell (i : ι) (b : B i) :
    attWedgeHomeo hj a (quotMap (attY hj a) (attBase hj a) (catInCell hj a i b)) =
      IndexedWedge.incl i (quotMap (B i) (range (j i)) b) := rfl

theorem attWedgeHomeo_base (x : X) :
    attWedgeHomeo hj a (quotMap (attY hj a) (attBase hj a) (catInBase hj a x)) = IndexedWedge.base := rfl

theorem attWedgeHomeo_pt : attWedgeHomeo hj a (quotPt (attY hj a) (attBase hj a)) = IndexedWedge.base := rfl

theorem attWedgeHomeo_symm_incl (i : ι) (b : B i) :
    (attWedgeHomeo hj a).symm (IndexedWedge.incl i (quotMap (B i) (range (j i)) b)) =
      quotMap (attY hj a) (attBase hj a) (catInCell hj a i b) := rfl

/-- The wedge as a space. -/
abbrev attWTop (j : ∀ i, A i ⟶ B i) : TopCat.{0} := TopCat.of (attW j)

end Wedge

section CW

variable {ι : Type} {A B : ι → TopCat.{0}} {j : ∀ i, A i ⟶ B i} (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type} [TopologicalSpace X] (a : ∀ i, C(A i, X)) (x₀ : X)

/-- The base point of `Y`. -/
abbrev attPt : attY (isEmbedding_of_relCW c) a := catInBase (isEmbedding_of_relCW c) a x₀

/-- `Sing (⋁_i B i/A i)`, pointed at the wedge point. -/
abbrev sW (j : ∀ i, A i ⟶ B i) : PointedSSet.{0} := ptOf (pointSing (attWTop j) IndexedWedge.base)

end CW

section Disk

variable {ι : Type} (n : ι → ℕ) {X : Type} [TopologicalSpace X]
  (a : ∀ i, C((TopCat.diskBoundary.{0} (n i) : TopCat.{0}), X)) (x₀ : X)

/-- The characteristic disk pairs `∂𝔻 (n i) ⟶ 𝔻 (n i)` (all dimensions, zero-cells included). -/
abbrev diskC : ∀ i, TopCat.RelativeCWComplex (TopCat.diskBoundaryInclusion.{0} (n i)) :=
  fun i => StableAdams.ArithmeticFractureSquare.CWCat.diskPairRelCW (n i)

end Disk

end StableAdams.ConnectiveComplexKTheory.CWTransport
