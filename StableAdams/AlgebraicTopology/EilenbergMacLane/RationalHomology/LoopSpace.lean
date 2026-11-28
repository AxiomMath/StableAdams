module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# `K(ℤ, N)` spaces: base point independence, simple connectivity and loop spaces

* `IsKZ.mulEquiv_all`: in a `K(ℤ, N)` space `π_N(Z, z) ≃* ℤ` at *every* base point `z`;
* `IsKZ.simplyConnectedSpace`: a `K(ℤ, N)` space with `N ≥ 2` is simply connected;
* `IsKZ.loopSpace`: the loop space `Ω Y = Path y y` of a `K(ℤ, n + 2)` space `Y` is a
  `K(ℤ, n + 1)` space, since `π_k(Ω Y) ≃ π_{k+1}(Y)`.
-/

@[expose] public section

open scoped Topology Topology.Homotopy

namespace StableAdams.OddSphereHomotopyType.Rational.EM

/-- **Base point independence.**  In a `K(ℤ, N)` space (`N ≠ 0`) one has `π_N(Z, z) ≃* ℤ` at every
base point `z`, because `Z` is path connected and the group `π_N` is moved along paths. -/
theorem IsKZ.mulEquiv_all {N : ℕ} [NeZero N] {Z : Type} [TopologicalSpace Z] (h : IsKZ N Z)
    (z : Z) : Nonempty (HomotopyGroup.Pi N Z z ≃* Multiplicative ℤ) := by
  obtain ⟨z₀, ⟨e⟩⟩ := h.exists_mulEquiv_of_neZero
  have := h.pathConnectedSpace
  exact ⟨(TauCeti.homotopyGroupMulEquivOfPath (N := Fin N)
    (PathConnectedSpace.somePath z z₀)).trans e⟩

/-- A `K(ℤ, N)` space with `N ≥ 2` is simply connected: it is path connected with `π₁ = 0`. -/
theorem IsKZ.simplyConnectedSpace {N : ℕ} {Z : Type} [TopologicalSpace Z] (h : IsKZ N Z)
    (hN : 2 ≤ N) : SimplyConnectedSpace Z := by
  have := h.pathConnectedSpace
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun y γ => ?_⟩
  have hy : Subsingleton (π_ 1 Z y) := h.subsingleton_pi 1 le_rfl (by omega) y
  have hfg : Subsingleton (FundamentalGroup Z y) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (X := Z) (x := y) (Fin 1)).subsingleton_congr.mp hy
  exact Quotient.exact (congrArg FundamentalGroup.toPath
    (hfg.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧)))

/-- **The loop space of a `K(ℤ, n + 2)` space is a `K(ℤ, n + 1)` space.**  `Ω Y = Path y y` is
path connected since `π₁(Y) = 0`, and `π_{k+1}(Ω Y, γ) ≃* π_{k+2}(Y, y)` at every base loop `γ`. -/
theorem IsKZ.loopSpace {n : ℕ} {Y : Type} [TopologicalSpace Y] (h : IsKZ (n + 2) Y) (y : Y) :
    IsKZ (n + 1) (Path y y) := by
  have : PathConnectedSpace (Path y y) :=
    (TauCeti.pathConnectedSpace_loopSpace_iff_subsingleton_pi1 y).mpr
      (h.subsingleton_pi 1 le_rfl (by omega) y)
  have hpi : ∀ k, 1 ≤ k → k ≠ n + 1 → ∀ γ : Path y y, Subsingleton (π_ k (Path y y) γ) := by
    intro k hk hkn γ
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    let e := (TauCeti.homotopyGroupMulEquivOfPath
      (N := Fin (j + 1)) (PathConnectedSpace.somePath γ (Path.refl y))).trans
        (HomotopyGroup.pathLoopSpaceMulEquiv j)
    have := h.subsingleton_pi (j + 2) (by omega) (by omega) y
    exact e.injective.subsingleton
  obtain ⟨e⟩ := h.mulEquiv_all y
  exact IsKZ.of_mulEquiv hpi (Path.refl y) ((HomotopyGroup.pathLoopSpaceMulEquiv n).trans e)

end StableAdams.OddSphereHomotopyType.Rational.EM
