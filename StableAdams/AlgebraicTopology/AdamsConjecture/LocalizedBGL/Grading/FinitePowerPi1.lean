module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.Graded.ComponentRank
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LevelPi1
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fundamental groups of finite powers and special Γ-levels

The actual realization coordinate maps transfer trivial fundamental groups from
one factor to finite simplicial powers and every level of a special Γ-space.
-/

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et
open scoped Topology.Homotopy unitInterval
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Homotopy groups of a dependent product are trivial when those of its factors are trivial. -/
theorem homotopyGroup_pi_subsingleton {ι N : Type*} {T : ι → Type*}
    [∀ i, TopologicalSpace (T i)] (x : ∀ i, T i)
    (h : ∀ i, Subsingleton (HomotopyGroup N (T i) (x i))) :
    Subsingleton (HomotopyGroup N (∀ i, T i) x) := by
  classical
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  have hh : ∀ i, GenLoop.Homotopic
      (genLoopMap (ContinuousMap.eval i) x p)
      (genLoopMap (ContinuousMap.eval i) x q) := by
    intro i
    exact Quotient.exact (@Subsingleton.elim (HomotopyGroup N (T i) (x i)) (h i)
      ⟦genLoopMap (ContinuousMap.eval i) x p⟧
      ⟦genLoopMap (ContinuousMap.eval i) x q⟧)
  let H := fun i => (hh i).some
  exact Quotient.sound ⟨{
    toHomotopy := ContinuousMap.Homotopy.pi fun i => (H i).toHomotopy
    prop' := by
      intro t z hz
      funext i
      exact (H i).prop' t z hz }⟩

/-- Every realized level of a special Γ-space inherits trivial π₁ from its one-factor level. -/
theorem specialLevel_piOne_subsingleton (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (h : ∀ x : SSet.toTop.obj (B.level 1),
      Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj (B.level 1)) x))
    (n : ℕ) (y : SSet.toTop.obj (B.level n)) :
    Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj (B.level n)) y) := by
  let _ := homotopyGroup_pi_subsingleton (B.realizedSegalMap n y)
    (fun i => h (B.realizedSegalMap n y i))
  exact (((B.isSpecial_iff_realized.1 hB) n).2 0 y).injective.subsingleton

/-- The literal localized GL zero Γ-space has trivial π₁ at every point of every Γ-level. -/
theorem localizedGL_zero_allLevels_piOne_subsingleton (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ)
    (y : SSet.toTop.obj
      ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.level n)) :
    Subsingleton (HomotopyGroup (Fin 1)
      (SSet.toTop.obj
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.level n)) y) :=
  specialLevel_piOne_subsingleton _ (localizedGL_zero_isSpecial p eT)
    (localizedGL_zero_level_piOne_subsingleton p eT) n y

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
