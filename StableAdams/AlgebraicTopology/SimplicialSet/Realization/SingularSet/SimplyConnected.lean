module

public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.QuotientUnit
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.LocalHomotopy

@[expose] public section

/-!
# The realization of the singular set of a simply connected space

`simplyConnected_real_sing`: for a simply connected space `Z`, the realization `|Sing Z|` is simply
connected, because the counit `|Sing Z| → Z` is a weak equivalence
(`SingularCounitTriad.isCubicalWeakEquivalence_counit`).
-/

open CategoryTheory Limits AlgebraicTopology Simplicial
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime]

/-- The realization of `Sing Z` of a simply connected space is simply connected. -/
theorem simplyConnected_real_sing (Z : TopCat.{u}) [SimplyConnectedSpace Z] :
    SimplyConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj Z)) := by
  have : PathConnectedSpace ((𝟭 TopCat.{u}).obj Z) := inferInstanceAs (PathConnectedSpace Z)
  have : SimplyConnectedSpace ((𝟭 TopCat.{u}).obj Z) := inferInstanceAs (SimplyConnectedSpace Z)
  obtain ⟨hs0, hi0, hπ⟩ := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit Z
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨w, -⟩ := hs0 z₀
  have : PathConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj Z)) :=
    { nonempty := ⟨w⟩
      joined := fun e e' => hi0 e e' (PathConnectedSpace.joined _ _) }
  have : Subsingleton (HomotopyGroup (Fin 1) ((𝟭 TopCat.{u}).obj Z) ((sSetTopAdj.counit.app Z).hom w)) :=
    SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
  exact simplyConnectedSpace_of_subsingleton_pi1_at w (hπ 1 w).1.subsingleton

variable (A : RigSObj.{u}) {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)
  (U : RS m)

end StableAdams.ArithmeticFractureSquare.SerreLocal
