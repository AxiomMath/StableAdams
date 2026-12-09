module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The punctured plane

`C0 = {z : ℂ // z ≠ 0}` is the punctured plane. The file also records that `ℂ` is simply
connected (an instance), and that a family of local homeomorphisms `g k : X k → Y` assembles to a
local homeomorphism on `Σ k, X k` (`isLocalHomeomorph_sigma`).
-/

noncomputable section

open Topology Set

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- The punctured plane. -/
abbrev C0 : Type := {z : ℂ // z ≠ 0}

instance : SimplyConnectedSpace ℂ := by
  have : ContractibleSpace (Set.univ : Set ℂ) :=
    (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
  have : ContractibleSpace ℂ := (Homeomorph.Set.univ ℂ).symm.contractibleSpace
  infer_instance

/-- Componentwise local homeomorphisms on a sigma type. -/
lemma isLocalHomeomorph_sigma {K : Type} {X : K → Type} [∀ k, TopologicalSpace (X k)] {Y : Type}
    [TopologicalSpace Y] (g : ∀ k, X k → Y) (hg : ∀ k, IsLocalHomeomorph (g k)) :
    IsLocalHomeomorph (fun x : Σ k, X k => g x.1 x.2) :=
  StableAdams.AlgebraicPermutativeCategories.isLocalHomeomorph_of_forall_chart fun ⟨k, s⟩ =>
    ⟨X k, inferInstance, Sigma.mk k, IsOpenEmbedding.sigmaMk, ⟨s, rfl⟩, hg k⟩

end Artin

end StableAdams.EtaleHomotopyType
