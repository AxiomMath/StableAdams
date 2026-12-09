module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.HomotopyOfHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finitely generated integral homology and the Kan replacement of `𝒫_p`

The theorem `StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.finiteHomotopyOfFiniteIntegralHomology`
is literally `SerreFGContract` (`serreFG`). Hence:

* `fgπ_of_homology`: a simply connected Kan complex whose realization has finitely generated
  integral homology has finitely generated homotopy groups at every vertex;
* **`pU_kanReplacement_endpoint`**: for an arbitrary simplicial set with simply connected realization
  of finite integral homology type (no Kan condition), the natural Kan replacement
  `𝒫_p K → 𝒫_p (Sing |K|)` is a weak equivalence.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory SSet
open scoped Topology

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.ModP

/-- **Serre finite generation, as the proposition `SerreFGContract`.** -/
theorem serreFG : SerreFGContract.{u} :=
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.finiteHomotopyOfFiniteIntegralHomology.{u}

/-- **Finite generation of homotopy groups of a Kan complex** from finite integral homology of its
realization. -/
theorem fgπ_of_homology (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y))
    (hH : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n)) :
    ∀ i, FGπ K x i := by
  intro i
  have := simplyConnected_XZ K x h0 h1
  have : T2Space (XZ K x).carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  let _ : Topology.CWComplex (Set.univ : Set (XZ K x).carrier) :=
    StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  have hfg := serreFG.{u} (XZ K x) hH i
  let _ := commGroupOf K x (i + 1) (mul_comm_π_kan K x i)
  exact Module.Finite.equiv (MulEquiv.toAdditive (realPiMulEquiv K x (i + 1))).symm.toIntLinearEquiv

/-- **The natural Kan replacement for an arbitrary section**: if `|K|` is simply connected with
finitely generated integral homology (no Kan condition on `K`), the map
`𝒫_p K → 𝒫_p (Sing |K|)` induced by the unit is a weak equivalence. -/
theorem pU_kanReplacement_endpoint (p : ℕ) [_root_.Fact p.Prime] (K : SSet.{u}) (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n)) :
    IsCubicalWeakEquivalence ((pbUFunctor p).map (sSetTopAdj.unit.app K)).hom := by
  let X : PtSp.{u} := ⟨SSet.toTop.obj K, vPt K x⟩
  have : SimplyConnectedSpace X.carrier := inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj K))
  have : T2Space X.carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  let _ : Topology.CWComplex (Set.univ : Set X.carrier) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  have hfg := sing_fg X (serreFG.{u} X hH)
  have hv : sx₀ X = (sSetTopAdj.unit.app K).app _ x := Equiv.symm_apply_apply _ _
  rw [hv] at hfg
  exact weq_PUMap_unit p K x (sing_h0 X) (sing_h1 X) hfg

end StableAdams.ArithmeticFractureSquare.ModP
