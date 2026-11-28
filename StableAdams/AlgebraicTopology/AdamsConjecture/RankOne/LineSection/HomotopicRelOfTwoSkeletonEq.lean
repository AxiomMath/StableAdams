module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Postnikov.ObstructionFreeExtension
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HigherHomotopyReedyReplacement

@[expose] public section

open CategoryTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.PostnikovSkeleton
open Set Topology Topology.RelCWComplex
open scoped Topology.Homotopy

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

open private secReal frac from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
variable (J : Vec 1) (hJ : Iv J 0 = 1)
private abbrev line := secReal (RF.obj (frac p q)) 1 J (zeroRS 1)
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

include hpq hJ in
private theorem line_higher (n : ℕ) (hn : 3 ≤ n) (x : line p q J) :
    Subsingleton (HomotopyGroup (Fin n) _ x) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  exact placMarkedRFSection_rankOne_piHigher_subsingleton p q hpq J hJ k x

include hpq hJ in
theorem placMarkedRFLine_homotopicRel_of_eq_twoSkeleton {f g : C(C, line p q J)}
    (h : ∀ x : C, (x : X) ∈ (skeletonLT C 3 : Set X) → f x = g x) :
    f.HomotopicRel g {x : C | (x : X) ∈ (skeletonLT C 3 : Set X)} :=
  homotopicRel_skeletonLT 3 (fun n hn _ => line_higher p q hpq J hJ n hn) h

end StableAdams.PLocalStableAdamsConjecture
