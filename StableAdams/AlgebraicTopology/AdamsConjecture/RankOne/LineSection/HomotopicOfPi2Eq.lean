module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpaceTruncation
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import StableAdams.AlgebraicTopology.EilenbergMacLane.OneSkeleton
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfPi2Eq

@[expose] public section

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.HigherEM StableAdams.ArithmeticFractureSquare.AbelianPresentation
open TauCeti Set Topology Topology.RelCWComplex
open scoped Topology.Homotopy
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq

theorem placMarkedRFLine_homotopic_of_EMSource_piTwo_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hJ : Iv J 0 = 1)
    {A X : Type*} [AddCommGroup A] [TopologicalSpace X]
    (u : ContinuousMap.HomotopyEquiv (KA A 0) X) (x : X) (hu : u.toFun (kPt A 0) = x)
    (y : line p q J) (f g : C(X, line p q J)) (hf : f x = y) (hg : g x = y)
    (hπ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 2) f hf = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg) :
    f.Homotopic g := by
  let e := (Homeomorph.Set.univ (KA A 0)).toHomotopyEquiv.trans u
  let a : (univ : Set (KA A 0)) := ⟨kPt A 0, trivial⟩
  have he : e.toFun a = x := hu
  have hsk (z : (univ : Set (KA A 0))) (hz : (z : KA A 0) ∈ (skeletonLT (univ : Set (KA A 0)) 2 : Set _)) :
      z = a := by
    apply Subtype.ext
    simpa only [skeletonLT_two_KA, mem_singleton_iff] using hz
  have hb (v : HomotopyGroup (Fin 2) _ a) :
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (f.comp e.toFun) ((congrArg f he).trans hf) v =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (g.comp e.toFun) ((congrArg g he).trans hg) v := by
    rw [← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply f hf e.toFun he,
      ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g hg e.toFun he, hπ]
  have H := placMarkedRFLine_homotopicRel_of_piTwo_eq p q hpq J hJ a hsk
    ((congrArg f he).trans hf) ((congrArg g he).trans hg) (funext hb)
  have h := H.homotopic.comp (ContinuousMap.Homotopic.refl e.invFun)
  have left := (ContinuousMap.Homotopic.refl f).comp e.right_inv
  have right := (ContinuousMap.Homotopic.refl g).comp e.right_inv
  exact left.symm.trans (h.trans right)

end StableAdams.PLocalStableAdamsConjecture
