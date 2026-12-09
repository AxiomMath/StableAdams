module

public import StableAdams.Topology.VectorBundle.Classification.AmbientIndependence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Iterated padding of maps to finite Grassmannians

* `aItC f k = diag(f, 0_k)`: the map `f : X → G(n, K)` padded by `k` zero coordinates; it has the same
  composite to `G∞(n)` as `f` (`ginfC_aItC`);
* `pbAmb_symm_snd`: the inverse of `pbAmb f` drops the last coordinate of the vector.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle Filter
open scoped Matrix.Norms.L2Operator unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] {n K : ℕ}
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]

/-! ### Iterated padding -/

/-- `diag(f, 0_k)`. -/
def aItC (f : C(X, Grass n K)) : (k : ℕ) → C(X, Grass n (K + k))
  | 0 => f
  | k + 1 => aGC (aItC f k)

theorem ginfC_aItC (f : C(X, Grass n K)) (k : ℕ) : ginfC (aItC f k) = ginfC f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ginfC_aGC _).trans ih

theorem pbAmb_symm_snd (f : C(X, Grass n K)) (q : PbOf (aGC f)) :
    ((pbAmb f).symm q).1.2 = fun i => q.1.2 i.castSucc := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
