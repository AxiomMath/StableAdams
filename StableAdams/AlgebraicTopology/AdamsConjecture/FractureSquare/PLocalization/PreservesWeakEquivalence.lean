module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.HomotopyInvariance
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.UniversalPropertyGeneral
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `𝒫_p` preserves weak equivalences

`weq_pU_map_general`: `𝒫_p f` is a weak equivalence of simplicial sets for every weak equivalence
`f : K ⟶ L` between simplicial sets with simply connected realizations and finitely generated
integral homology, `K` having a vertex (from `pU_weq_general`).
-/

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [_root_.Fact p.Prime]

/-- **`𝒫_p` preserves weak equivalences** between simplicial sets with simply connected realizations of
finitely generated integral homology. -/
theorem weq_pU_map_general {K L : SSet.{u}} (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f)
    (x : K _⦋0⦌) [SimplyConnectedSpace (SSet.toTop.obj K)] [SimplyConnectedSpace (SSet.toTop.obj L)]
    (hHK : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (hHL : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj L)) n)) :
    SSetW.IsWeakEquivalence ((pUFunctor p).map f) :=
  StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
    (isCubicalWeakEquivalence_realSing (PUMap p f) (pU_weq_general p f hf x hHK hHL))

end StableAdams.ArithmeticFractureSquare.ModP
