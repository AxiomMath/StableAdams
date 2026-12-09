module

public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
import StableAdams.Topology.VectorBundle.Tautological.InfiniteDirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The summands `G∞(n)` of the geometric classifier are path connected

* **`pathConnectedSpace_Ginf n`**: every `G∞(n)` is path connected (the image of the contractible
  `F∞(n)`, `contractibleSpace_Finf`, under the continuous surjection `q∞`); this includes `n = 0`;
* `joined_sigma_of_fst`: two points of `Σ n, G∞(n)` in the same summand are joined by a path.
-/

noncomputable section

open Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **`G∞(n)` is path connected.** -/
instance pathConnectedSpace_Ginf (n : ℕ) : PathConnectedSpace (Ginf n) := by
  haveI : ContractibleSpace (Finf n) := contractibleSpace_Finf n
  exact qInf_surjective.pathConnectedSpace continuous_qInf

theorem joined_sigma_of_fst {p p' : Σ n, Ginf n} (h : p.1 = p'.1) : Joined p p' := by
  obtain ⟨r, P⟩ := p
  obtain ⟨r', Q⟩ := p'
  simp only at h
  subst h
  exact (PathConnectedSpace.joined P Q).map continuous_sigmaMk

end StableAdams.ConnectiveComplexKTheory.KGeom
