module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.EvenBound
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.SphereTorsion
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Circle
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem oddEM_all (m : ℕ) : OddEM (2 * m + 1) := by
  induction m with
  | zero => simpa using oddEM_one
  | succ m ih =>
    have hprev : OddEM (2 * (m + 1) - 1) := by
      simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using ih
    have hb := evenEMBound_of_oddEM (m + 1) (by omega) hprev
    exact oddEM_of_sphere_torsion (2 * (m + 1) + 1) (by omega)
      (fun j hj => oddSphere_torsion_of_evenBound (m + 1) (by omega) hb j hj _)

theorem evenEMBound_all (m : ℕ) (hm : 1 ≤ m) : EvenEMBound (2 * m) := by
  apply evenEMBound_of_oddEM m hm
  simpa only [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] using oddEM_all (m - 1)

end StableAdams.OddSphereHomotopyType.Rational
