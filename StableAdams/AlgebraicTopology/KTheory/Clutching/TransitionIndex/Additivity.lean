module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Additivity
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.BlockSumTransition
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Additivity of the canonical finite parametric transition index

The normalized frames of a block-summed finite projection family have the
pointwise diagonal transition loop. Arbitrary-loop spectral-index diagonal
additivity therefore makes the canonical finite-family index additive.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
variable {m n : ℕ}

local instance canonicalDiagonalMatrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

private theorem matrixLoopSpectralIndex_congr {k : ℕ}
    (F G : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The canonical transition index of an actual finite projection-family
block sum is the sum of the two canonical transition indices. -/
theorem canonicalParametricTransitionIndex_blockDirectSum
    (P : ProjectionFamily (X × SphereTwo) (Fin m))
    (Q : ProjectionFamily (X × SphereTwo) (Fin n))
    (z : Equator) :
    canonicalParametricTransitionIndex (P.blockDirectSum Q) z =
      canonicalParametricTransitionIndex P z +
        canonicalParametricTransitionIndex Q z := by
  let eP := Classical.choice (nonempty_normalizedParametricFrames P z)
  let eQ := Classical.choice (nonempty_normalizedParametricFrames Q z)
  let eD := eP.blockDirectSum z eQ
  have hloop : parametricFullTransitionMatrix (P.blockDirectSum Q) z
      eD.upper eD.lower =
      matrixLoopDiagonal X
        (parametricFullTransitionMatrix P z eP.upper eP.lower)
        (parametricFullTransitionMatrix Q z eQ.upper eQ.lower) :=
    parametricFullTransitionMatrix_blockDirectSum z eP eQ
  have hsplit :
      parametricTransitionSpectralIndex (P.blockDirectSum Q) z
        eD.upper eD.lower =
      parametricTransitionSpectralIndex P z eP.upper eP.lower +
        parametricTransitionSpectralIndex Q z eQ.upper eQ.lower := by
    unfold parametricTransitionSpectralIndex
    calc
      matrixLoopSpectralIndex X
          (parametricFullTransitionMatrix (P.blockDirectSum Q) z
            eD.upper eD.lower)
          (parametricFullTransitionMatrix_isUnit _ _ _ _) =
        matrixLoopSpectralIndex X
          (matrixLoopDiagonal X
            (parametricFullTransitionMatrix P z eP.upper eP.lower)
            (parametricFullTransitionMatrix Q z eQ.upper eQ.lower))
          (matrixLoopDiagonal_isUnit X
            (parametricFullTransitionMatrix P z eP.upper eP.lower)
            (parametricFullTransitionMatrix Q z eQ.upper eQ.lower)
            (parametricFullTransitionMatrix_isUnit _ _ _ _)
            (parametricFullTransitionMatrix_isUnit _ _ _ _)) :=
        matrixLoopSpectralIndex_congr _ _ _ _ hloop
      _ = _ := matrixLoopSpectralIndex_diagonal X _ _ _ _
  calc
    canonicalParametricTransitionIndex (P.blockDirectSum Q) z =
      parametricTransitionSpectralIndex (P.blockDirectSum Q) z
        eD.upper eD.lower :=
      canonicalParametricTransitionIndex_eq _ _ eD
    _ = parametricTransitionSpectralIndex P z eP.upper eP.lower +
          parametricTransitionSpectralIndex Q z eQ.upper eQ.lower := hsplit
    _ = canonicalParametricTransitionIndex P z +
          canonicalParametricTransitionIndex Q z := by
      rw [canonicalParametricTransitionIndex_eq P z eP,
        canonicalParametricTransitionIndex_eq Q z eQ]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
