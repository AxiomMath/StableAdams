module

public import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.LoopSpaceMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Primitive
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.NormalizedGenerator
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.LoopSphere
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.LoopSpaceEilenbergMacLane
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.RankComparison
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem nativeLoop_homology_iso (n : ℕ) (hEven : Even (n + 2))
    (hBound : EvenEMBound (n + 2)) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere (n + 3))
    (q : ℕ) :
    IsIso (Cohomology.push
      (TopCat.ofHom (loopMap (EM.SpherePostnikovSection.incl (n + 3)) x)) q) := by
  let g := loopMap (EM.SpherePostnikovSection.incl (n + 3)) x
  have := sphereLoop_pathConnected (n + 3) (by omega) x
  obtain ⟨hK, hπ, hg⟩ := nativeLoop_generator_inputs n x
  letI := hK.pathConnectedSpace
  obtain ⟨s, c, u, hc⟩ := exists_normalized_generator g (n + 2) (by omega)
    (Path.refl x) (fun i hi hin y => hK.subsingleton_pi i hi (by omega) y) hπ hg
  exact Cohomology.isIso_push_of_normalized_generator g (n + 2) (by omega) hEven
    (loopSphere_homology_finite_finrank (n + 2) (by omega) x)
    (hBound _ hK) s u c hc q

end StableAdams.OddSphereHomotopyType.Rational
