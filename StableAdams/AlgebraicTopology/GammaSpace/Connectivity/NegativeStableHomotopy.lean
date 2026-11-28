module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level connectivity kills the negative sequential stable homotopy groups

For a simplicial spectrum `E` (actual `StableAdams.GammaSpaceHomotopyTheory.Spectrum`) whose realized levels are connective in
the sense that `π_j(|E_N|, *)` is trivial for every `j < N`, every sequential stable homotopy group
`π_q^{seq} E` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroup`, the colimit of the actual stable diagram)
vanishes in negative degrees `q < 0`.

* `stableS0_of_neg`, `stableN0_of_neg`: for `q < 0` the diagram starts at level `2 - q` in degree
  `0 + 2`, so its `k`-th group is `π_{k+2}(|E_{2-q+k}|)` and `k + 2 < 2 - q + k`;
* **`isZero_stableHomotopyGroup_of_levelConnected`**: the colimit argument (every group of the
  diagram is zero, so the identity of the colimit is zero).
-/

open CategoryTheory Limits

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

theorem stableN0_of_neg {q : ℤ} (hq : q < 0) : (stableN0 q : ℤ) = 2 - q := by
  unfold stableN0; omega

theorem stableS0_of_neg {q : ℤ} (hq : q < 0) : stableS0 q = 0 := by
  have h := stableN0_of_neg hq
  unfold stableS0; omega

theorem stable_index_lt {q : ℤ} (hq : q < 0) (k : ℕ) : stableS0 q + k + 2 < stableN0 q + k := by
  have h := stableN0_of_neg hq
  rw [stableS0_of_neg hq]; omega

/-- **Level connectivity kills the negative stable homotopy groups.** -/
theorem isZero_stableHomotopyGroup_of_levelConnected (E : Spectrum.{u})
    (h : ∀ N j : ℕ, j < N →
      Subsingleton (HomotopyGroup (Fin j) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E N))) (E.rb N)))
    (q : ℤ) (hq : q < 0) : IsZero (E.stableHomotopyGroup q) := by
  have hz : ∀ k, IsZero ((E.stableDiagram q).obj k) := by
    intro k
    have h0 := h (stableN0 q + k) (stableS0 q + k + 2) (stable_index_lt hq k)
    have h1 : Subsingleton (Additive (HomotopyGroup (Fin (stableS0 q + k + 2))
      (SSet.toTop.obj (PtSSet.toSSet.obj (E.E (stableN0 q + k)))) (E.rb (stableN0 q + k)))) := h0
    exact @AddCommGrpCat.isZero_of_subsingleton _ h1
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun k => (hz k).eq_of_src _ _

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
