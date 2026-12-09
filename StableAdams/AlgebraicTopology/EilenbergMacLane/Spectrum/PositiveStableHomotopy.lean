module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive stable homotopy groups of `HM` vanish

For every abelian group `M` (in particular `M = ℤ`), the `k`-th group of the stable diagram of
`HM = (gammaSpace M).nabla` in degree `q > 0` is `π_{q + n₀ + k}(|∇(HM)(n₀ + k)|, ∗)`, which vanishes by the Moore
computation of the level homotopy (`subsingleton_pi_level_of_lt`). Hence
**`isZero_stableHomotopyGroup_gammaSpace_of_pos`** and **`isZero_stableHomotopyGroup_HZ_of_pos`**:
`π_q(Hℤ) = 0` for every `q > 0`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.ConnectiveComplexKTheory.HZ

theorem stable_index_gt {q : ℤ} (hq : 0 < q) (k : ℕ) : stableN0 q + k < stableS0 q + k + 2 := by
  unfold stableS0 stableN0; omega

/-- **`π_q(HM) = 0` for `q > 0`**, every abelian group `M`. -/
theorem isZero_stableHomotopyGroup_gammaSpace_of_pos (M : Type) [AddCommGroup M] (q : ℤ) (hq : 0 < q) :
    IsZero ((MonoidGamma.gammaSpace M).nabla.stableHomotopyGroup q) := by
  have hz : ∀ k, IsZero (((MonoidGamma.gammaSpace M).nabla.stableDiagram q).obj k) := by
    intro k
    have h0 := subsingleton_pi_level_of_lt M (stableN0 q + k) (stableS0 q + k + 2) (stable_index_gt hq k)
    have h1 : Subsingleton (Additive (HomotopyGroup (Fin (stableS0 q + k + 2))
      (SSet.toTop.obj (PtSSet.toSSet.obj ((MonoidGamma.gammaSpace M).nabla.E (stableN0 q + k))))
        ((MonoidGamma.gammaSpace M).nabla.rb (stableN0 q + k)))) := h0
    exact @AddCommGrpCat.isZero_of_subsingleton _ h1
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun k => (hz k).eq_of_src _ _

/-- **`π_q(Hℤ) = 0` for `q > 0`.** -/
theorem isZero_stableHomotopyGroup_HZ_of_pos (q : ℤ) (hq : 0 < q) :
    IsZero (StableAdams.ConnectiveComplexKTheory.KGeom.HZ.stableHomotopyGroup q) :=
  isZero_stableHomotopyGroup_gammaSpace_of_pos ℤ q hq

end StableAdams.ConnectiveComplexKTheory.HZ
