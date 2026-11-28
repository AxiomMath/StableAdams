module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.BlockRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.NAryFold
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block fold `d_A : 𝐦 → 𝟏` on strict quotient fibres

For every `m`, grade `I : Fin m → ℕ` and block `A ⊆ 𝐦` (empty and all-zero blocks included):

* `blkFoldI I A`: the folded block grade `(j_A)`, `j_A = Σ_{t ∈ A} i_t` in the increasing order
  of `A`;
* `baseBlkFold`, `qfBlkFold`: the block fold of the bases and of the strict quotient fibres, the
  block restriction (`baseBlk`, `qfBlk`) followed by the general fold (`baseFoldN`, `qfFoldN`);
* **`weq_real_qfBlkFold`**: the realized block fold of strict quotient fibres is a cubical weak
  equivalence.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
  StableAdams.ArithmeticFractureSquare.ReducedLocalization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {m : ℕ} (I : Fin m → ℕ) (A : Finset (Fin m))

/-! ### The block fold `d_A : 𝐦 → 𝟏` -/

/-- The folded block grade `(j_A)`, `j_A = Σ_{t ∈ A} i_t`. -/
abbrev blkFoldI : Fin 1 → ℕ := foldNI A.card (blkI I A)

/-- The base block fold `B_I(𝐦) ⟶ B_{(j_A)}(𝟏)`. -/
abbrev baseBlkFold : BB I ⟶ BB (blkFoldI I A) := baseBlk I A ≫ baseFoldN A.card (blkI I A)

/-- The block fold of strict quotient fibres. -/
abbrev qfBlkFold : quotFibre I A ⟶ quotFibre (blkFoldI I A) Finset.univ := qfBlk I A ≫ qfFoldN A.card (blkI I A)

/-- **The realized block fold of strict quotient fibres is a weak equivalence**, for every block. -/
theorem weq_real_qfBlkFold : IsCubicalWeakEquivalence (SSet.toTop.map (qfBlkFold I A)).hom := by
  rw [Functor.map_comp]
  exact (weq_real_qfFoldN A.card (blkI I A)).comp (weq_real_qfBlk I A)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
