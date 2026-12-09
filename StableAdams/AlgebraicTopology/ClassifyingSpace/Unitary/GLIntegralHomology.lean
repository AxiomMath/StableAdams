module

public import StableAdams.Topology.Algebra.UnitaryGroup.GLFirstColumnFibration
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CoefficientHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.MappingConeSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite generation of integral homology: invariance

* `fgm_of_he`, `fgm_of_homeo`: finite generation of the `intCoeff`-homology of singular sets is
  invariant under homotopy equivalences and homeomorphisms;
* `fgm_of_unique`: a one-point space has finitely generated integral homology.
-/

noncomputable section

open CategoryTheory Simplicial Topology Matrix HomotopicalAlgebra SSet.modelCategoryQuillen StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration TauCeti

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- Homotopy invariance. -/
theorem fgm_of_he {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (h : ∀ q, FGM ((TopCat.toSSet.obj (TopCat.of Y)).homology intCoeff q)) (q : ℕ) :
    FGM ((TopCat.toSSet.obj (TopCat.of X)).homology intCoeff q) := by
  have hc := singChainHomotopyEquivC intCoeff (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom e.toFun)
    (TopCat.ofHom e.invFun) e.left_inv.some e.right_inv.some
  exact fgm_of_iso (hc.toHomologyIso q).symm (h q)

theorem fgm_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : ∀ q, FGM ((TopCat.toSSet.obj (TopCat.of Y)).homology intCoeff q)) (q : ℕ) :
    FGM ((TopCat.toSSet.obj (TopCat.of X)).homology intCoeff q) :=
  fgm_of_he e.toHomotopyEquiv h q

theorem fgm_of_unique (X : Type) [TopologicalSpace X] [Unique X] (q : ℕ) :
    FGM ((TopCat.toSSet.obj (TopCat.of X)).homology intCoeff q) := by
  have := finite_sing_of_unique X
  exact fgm_homology_of_finite _ q

/-! ### `ℂ^k ∖ 0` -/

instance : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
  (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, Set.mem_Ioi.2 one_pos⟩

/-! ### `GL_1` and `GL_0` -/

instance : Unique (GLm 0) := ⟨⟨1⟩, fun g => Units.ext (Subsingleton.elim _ _)⟩

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
