module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.FinitelyGeneratedHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite generation of the homotopy of the actual bundle

The actual continuous rigid model `E(I, S) = |ULift B(X_S^I × GL_I^+, GL^I × GL_I^+)|` (`Ept`, pointed at the zero
section of the base point) and its base `B_I = E(I, ∅)` (`Bpt`) are simply connected with finitely
generated integral homology (`goodU_rigidGL`; `sc_Ept`, `sc_Bpt`, `finH_Ept`, `finH_Bpt`). By the
Serre finite-generation theorem (`StableAdams.ArithmeticFractureSquare.ModP.serreFG`):

* `fgπ_Ept`, `fgπ_Bpt`: finitely generated `π_{k+2}`.
-/

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.DiskSphere

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n))

instance sc_Ept : SimplyConnectedSpace (Ept n I S).carrier := (goodU_rigidGL n I S).1
instance sc_Bpt : SimplyConnectedSpace (Bpt n I).carrier := (goodU_rigidGL n I ∅).1

theorem finH_Ept (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (Ept n I S).carrier) k) :=
  (goodU_rigidGL n I S).2 k

theorem finH_Bpt (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (Bpt n I).carrier) k) :=
  (goodU_rigidGL n I ∅).2 k

/-- **Finitely generated homotopy of the actual bundle** `E(I, S)`. -/
theorem fgπ_Ept (k : ℕ) :
    Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) (Ept n I S).carrier (Ept n I S).base)) :=
  serreFG.{1} (Ept n I S) (finH_Ept n I S) k

/-- **Finitely generated homotopy of the actual base** `B_I`. -/
theorem fgπ_Bpt (k : ℕ) :
    Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) (Bpt n I).carrier (Bpt n I).base)) :=
  serreFG.{1} (Bpt n I) (finH_Bpt n I) k

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
