module

public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionGammaSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
import StableAdams.Topology.Grassmannian.Finite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank on the orthogonal-projection spaces `Orth X`

* `rank_eq_of_padM`: the rank of a star projection depends only on its padding (via the trace);
* `rkO z s`: the rank of the `s`-th projection of an orthogonal tuple, stage-independent (`rkO_stg`), continuous into
  the discrete `ℕ` (`continuous_rkO`).
-/

noncomputable section

open CategoryTheory Matrix Topology Finset StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Rank via the padded trace -/

theorem trace_eq_padM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (L : ℕ) (hL : N ≤ L) :
    A.trace = ∑ i ∈ range L, padM A i i := by
  rw [Matrix.trace, ← Finset.sum_range_add_sum_Ico _ hL]
  have h2 : ∑ i ∈ Ico N L, padM A i i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [padM, show ¬ i < N by simp at hi; omega]
  rw [h2, add_zero, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [padM]

theorem rank_eq_of_padM {N M : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hA : IsIdempotentElem A) (hB : IsIdempotentElem B) (h : padM A = padM B) : A.rank = B.rank := by
  have e : (A.rank : ℂ) = B.rank := by
    rw [rank_eq_trace hA, rank_eq_trace hB, trace_eq_padM A (N + M) (by omega),
      trace_eq_padM B (N + M) (by omega), h]
  exact_mod_cast e

/-! ### The rank of an orthogonal tuple -/

/-- The rank of the `s`-th projection. -/
def rkO {X : FinPt} (z : Orth X) (s : X.Elt) : ℕ :=
  ((Union.exists_stg _ z).choose_spec.choose.1 s).rank

theorem rkO_stg {X : FinPt} {N : ℕ} (A : OrthStage X N) (s : X.Elt) : rkO (stgO X N A) s = (A.1 s).rank := by
  have hs := (Union.exists_stg _ (stgO X N A)).choose_spec.choose_spec
  set B := (Union.exists_stg _ (stgO X N A)).choose_spec.choose
  have hp : padO X _ B = padO X N A := congrArg Subtype.val hs
  exact rank_eq_of_padM (B.2.2.1 s).isIdempotentElem (A.2.2.1 s).isIdempotentElem (congrFun hp s)

theorem continuous_rankStage {X : FinPt} (N : ℕ) (s : X.Elt) :
    Continuous fun A : OrthStage X N => (A.1 s).rank := by
  rw [Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
  have : (fun A : OrthStage X N => (((A.1 s).rank : ℕ) : ℝ)) = fun A => ((A.1 s).trace).re := by
    funext A
    rw [← rank_eq_trace (A.2.2.1 s).isIdempotentElem]
    simp
  rw [Function.comp_def, this]
  exact Complex.continuous_re.comp ((continuous_apply s).comp continuous_subtype_val).matrix_trace

theorem continuous_rkO {X : FinPt} : Continuous fun z : Orth X => rkO z :=
  continuous_pi fun s => Union.continuous_of_stg _ fun N => by
    have : (fun z : Orth X => rkO z s) ∘ stgO X N = fun A => (A.1 s).rank := funext fun A => rkO_stg A s
    rw [this]
    exact continuous_rankStage N s

end StableAdams.ConnectiveComplexKTheory.KGeom
