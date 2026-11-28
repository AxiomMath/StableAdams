module

public import StableAdams.Topology.Grassmannian.InfiniteLocalSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A congruence lemma for the stage sections

`gsSecStage_congr`: for equal points `P = Q` of a finite Grassmannian `G(n, M)`, the stage sections
`gsSecStage V₀ P` and `gsSecStage V₀ Q` are equal, for any proofs of the invertibility hypothesis.
-/

noncomputable section

open Matrix Topology Set Function
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N₀ : ℕ} (V₀ : Frame n N₀)

theorem gsSecStage_congr {M : ℕ} {P Q : Grass n M} (h : P = Q) (hP : IsUnit ((gsWM V₀ M)ᴴ * P.1 * gsWM V₀ M).det)
    (hQ : IsUnit ((gsWM V₀ M)ᴴ * Q.1 * gsWM V₀ M).det) : gsSecStage V₀ P hP = gsSecStage V₀ Q hQ := by
  subst h; rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
