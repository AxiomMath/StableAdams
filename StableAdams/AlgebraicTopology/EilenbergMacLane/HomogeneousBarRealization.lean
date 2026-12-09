module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarHomotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.KanComplex
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The classifying space `K(A, 1) = L_o(B_• A)`

`K A = L_o(B_• A)` is the coordinate-simplex realization `StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex.realization` of the
translation quotient (definitionally Mathlib's `SSet.toTop`).
Its base point `base A` is the point of the unique vertex
(`StableAdams.ArithmeticFractureSquare.SimplicialModel.KanCubical.basePt`). Then:

* `K A` is Hausdorff (`StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space`);
* `K A` carries the classical CW structure `StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex` on `Set.univ`
  whose `n`-cells are definitionally the nondegenerate `n`-simplices (`cell_eq`), and it has
  exactly one `0`-cell (`unique_zeroCell`);
* `K A` is path-connected: its path components are the simplicial components of `B A`
  (`StableAdams.GammaSpaceHomotopyTheory.piZeroRealizationEquiv`), and `B A` has one vertex;
* `π_1(K A, base) ≅ A`: the actual Kan-to-realization comparison
  `KanCubical.kanCubicalMulEquiv` (simplicial `π_n` of a Kan complex `≅` Mathlib's cubical
  `HomotopyGroup` of `L_o`), whose inverse convention is absorbed, composed with
  `piOneEquiv A`;
* `π_n(K A, base) = 0` for `n ≥ 2`.

This is not a definitional identification with Milnor's countable-join classifying space.

The CW structure is the realization CW structure
`StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex`, whose characteristic maps use the sup-norm ball/simplex
identification `StableAdams.GammaSpaceHomotopyTheory.RealizationCW.ballSimplex`; path-connectedness comes from the
realization `π₀` comparison rather than from the cell structure.
-/

open CategoryTheory Opposite Simplicial Topology
open scoped Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.HomogeneousBar

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.GammaSpaceHomotopyTheory.Models SSet

variable (A : Type u) [AddCommGroup A]

set_option linter.unusedSectionVars false

/-- **`K(A, 1) = L_o(B_• A)`**, the coordinate-simplex realization of the translation quotient. -/
noncomputable abbrev K : TopCat.{u} := CoordinateSimplex.realization.obj (B A)

/-- The base point: the point of the unique vertex. -/
noncomputable def base : K A := KanCubical.basePt (B A) (vtx A)

instance t2Space_K : T2Space (K A) := RealizationIntersections.legacyT2 (B A)

/-- The CW structure on `K A`: the realization CW structure, cells = nondegenerate simplices. -/
noncomputable instance cwComplex_K : Topology.CWComplex (Set.univ : Set (K A)) :=
  RealizationIntersections.legacyCW (B A)

/-- **The cells of `K A` are the nondegenerate simplices of `B A`.** -/
theorem cell_eq (n : ℕ) :
    Topology.RelCWComplex.cell (Set.univ : Set (K A)) n = (B A).nonDegenerate n := rfl

/-- **`K A` has exactly one `0`-cell.** -/
noncomputable instance unique_zeroCell :
    Unique (Topology.RelCWComplex.cell (Set.univ : Set (K A)) 0) where
  default := ⟨vtx A, by rw [SSet.nondegenerate_zero]; trivial⟩
  uniq y := Subtype.ext (vertex_eq y.1)

lemma subsingleton_π₀ : Subsingleton (B A).π₀ := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  rw [Subsingleton.elim x y]

/-- **`K A` is path-connected.** -/
instance pathConnectedSpace_K : PathConnectedSpace (K A) := by
  have := subsingleton_π₀ A
  have h : PathConnectedSpace (toTop.obj (B A)) := by
    rw [pathConnectedSpace_iff_zerothHomotopy]
    refine ⟨⟨ZerothHomotopy.mk (theta.hom.app (B A) (base A))⟩, ?_⟩
    exact (piZeroRealizationEquiv (B A)).injective.subsingleton
  exact (TopCat.homeoOfIso (theta.app (B A))).symm.pathConnectedSpace

/-- **`π_1(K A, base) ≅ A`** (cubical `π_1` of the coordinate-simplex realization, `A` multiplicatively). -/
noncomputable def piOneK : HomotopyGroup (Fin 1) (K A) (base A) ≃* Multiplicative A :=
  (KanCubical.kanCubicalMulEquiv (B A) (vtx A) 0).symm.trans (piOneEquiv A)

/-- On the class of a pointed `1`-simplex, the inverse of `piOneK` is the comparison of its
simplicial class. -/
theorem piOneK_symm_apply (a : A) :
    (piOneK A).symm (Multiplicative.ofAdd a) =
      KanCubical.kanCubicalMulEquiv (B A) (vtx A) 0
        ((piOneEquiv A).symm (Multiplicative.ofAdd a)) :=
  rfl

/-- **`π_n(K A, base) = 0` for `n ≥ 2`.** -/
instance subsingleton_piK (n : ℕ) : Subsingleton (HomotopyGroup (Fin (n + 2)) (K A) (base A)) :=
  (KanCubical.kanCubicalMulEquiv (B A) (vtx A) (n + 1)).symm.injective.subsingleton

end StableAdams.ArithmeticFractureSquare.HomogeneousBar
