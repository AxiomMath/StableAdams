module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.OfMurrayVonNeumann
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Enlarging a full stable projection isomorphism

An actual partial-isometry trivialization remains available after adding
another full identity block. The cycle proof uses rectangular block sum,
associativity up to reindexing and the exact full-cycle addition identity.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two full continuous-function projection cycles combine into one full
cycle of the summed finite size. -/
theorem Cycle.full_add (m n : ℕ) :
    Cycle.full (X := X) (m + n) =
      Cycle.full (X := X) m + Cycle.full (X := X) n := by
  apply Cycle.eq_of_proj_eq
  change (1 : Matrix (Fin (m + n)) (Fin (m + n)) C(X, ℂ)) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) C(X, ℂ)) 0 0
        (1 : Matrix (Fin n) (Fin n) C(X, ℂ)))
  rw [Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- The concrete block direct sum of two full families is the full family
of their summed finite size. -/
theorem fullFamily_blockDirectSum (m n : ℕ) :
    (fullFamily X m).blockDirectSum (fullFamily X n) =
      fullFamily X (m + n) := by
  apply ProjectionFamily.ext
  intro x
  rw [ProjectionFamily.blockDirectSum_apply, fullFamily_apply,
    fullFamily_apply, fullFamily_apply]
  simp [blockSum, Matrix.fromBlocks_one]

/-- Pullback commutes with the concrete finite block direct sum. -/
theorem ProjectionFamily.pullback_blockDirectSum {m n : ℕ}
    (f : C(Y, X)) (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) :
    ProjectionFamily.pullback f (p.blockDirectSum q) =
      (ProjectionFamily.pullback f p).blockDirectSum
        (ProjectionFamily.pullback f q) := by
  apply ProjectionFamily.ext
  intro y
  simp only [ProjectionFamily.pullback_apply, ProjectionFamily.blockDirectSum_apply]

/-- Add any further full finite stabilizer to an actual projection
isomorphism, with the same added size on both sides. -/
theorem ProjectionIso.addFull {m n k : ℕ}
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso (p.blockDirectSum (fullFamily X k))
      (q.blockDirectSum (fullFamily X k))) (l : ℕ) :
    Nonempty (ProjectionIso (p.blockDirectSum (fullFamily X (k + l)))
      (q.blockDirectSum (fullFamily X (k + l)))) := by
  have he : Cycle.RectMvN
      (p.toCycle + Cycle.full (X := X) k)
      (q.toCycle + Cycle.full (X := X) k) := by
    simpa only [ProjectionFamily.toCycle_blockDirectSum, fullFamily_toCycle] using
      e.toCycle_rectMvN
  have hpad : Cycle.RectMvN
      ((p.toCycle + Cycle.full (X := X) k) + Cycle.full (X := X) l)
      ((q.toCycle + Cycle.full (X := X) k) + Cycle.full (X := X) l) :=
    Cycle.RectMvN.add he (Cycle.RectMvN.refl _)
  have hleft : Cycle.RectMvN
      (p.toCycle + Cycle.full (X := X) (k + l))
      ((p.toCycle + Cycle.full (X := X) k) + Cycle.full (X := X) l) := by
    rw [Cycle.full_add]
    exact (Cycle.RectMvN.of_rel
      (Cycle.rel_add_assoc p.toCycle (Cycle.full (X := X) k)
        (Cycle.full (X := X) l))).symm
  have hright : Cycle.RectMvN
      ((q.toCycle + Cycle.full (X := X) k) + Cycle.full (X := X) l)
      (q.toCycle + Cycle.full (X := X) (k + l)) := by
    rw [Cycle.full_add]
    exact Cycle.RectMvN.of_rel
      (Cycle.rel_add_assoc q.toCycle (Cycle.full (X := X) k)
        (Cycle.full (X := X) l))
  have h : Cycle.RectMvN
      (p.blockDirectSum (fullFamily X (k + l))).toCycle
      (q.blockDirectSum (fullFamily X (k + l))).toCycle := by
    simpa only [ProjectionFamily.toCycle_blockDirectSum, fullFamily_toCycle] using
      hleft.trans (hpad.trans hright)
  exact ProjectionIso.nonempty_of_rectMvN h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
