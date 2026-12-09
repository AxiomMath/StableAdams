module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
import StableAdams.AlgebraicTopology.KTheory.BU.HomologySharpStableRange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral homology of `BU_st` in the stable range

* **`nonempty_hBUst_addEquiv_stage`**: `H_k(BU_st; ℤ) ≃+ H_k(G∞(m); ℤ)` for `k ≤ 2m`, through the
  actual stage map `G∞(m) → BU_st` (`stgS_homology_stable_sharp`).
-/

noncomputable section

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **`H_k(BU_st; ℤ) ≃+ H_k(G∞(m); ℤ)` for `k ≤ 2m`**, through the stage map. -/
theorem nonempty_hBUst_addEquiv_stage (k m : ℕ) (hk : k < 2 * m + 1) :
    Nonempty (((TopCat.toSSet.obj (TopCat.of BUst)).homology (ModuleCat.of ℤ ℤ) k : ModuleCat.{0} ℤ) ≃+
      ((TopCat.toSSet.obj (TopCat.of (Ginf m))).homology (ModuleCat.of ℤ ℤ) k : ModuleCat.{0} ℤ)) := by
  have := (stgS_homology_stable_sharp ℤ m).1 k hk
  exact ⟨(asIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (stgSC m))) (ModuleCat.of ℤ ℤ) k)).symm
    |>.toLinearEquiv.toAddEquiv⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
