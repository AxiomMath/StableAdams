module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LevelComponents
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.FiberRealization
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# First homology of localized GL Γ-levels

Each actual grading fibre is path connected with trivial fundamental group.
Singular homology additivity then gives vanishing in degree one for the entire
possibly disconnected Γ-level, over any same-universe coefficient ring.
-/

open CategoryTheory Limits Opposite Simplicial Topology AlgebraicTopology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- A connected simplicial set has path-connected realization, in the same universe. -/
theorem realization_pathConnected (K : SSet.{u}) (hK : K.IsConnected) :
    PathConnectedSpace (SSet.toTop.obj K) := by
  let _ := hK
  let _ : Subsingleton (ZerothHomotopy (SSet.toTop.obj K)) :=
    (piZeroRealizationEquiv K).subsingleton
  obtain ⟨x⟩ : Nonempty (K _⦋0⦌) := inferInstance
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (RealizationPiZero.vertex x)⟩, inferInstance⟩

/-- Trivial π₁ of a connected actual simplicial realization kills its first singular homology. -/
theorem isZero_firstHomology_of_connected_piOne (K : SSet.{u}) (hK : K.IsConnected)
    (h : ∀ x : SSet.toTop.obj K,
      Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj K) x))
    (R : Type u) [Ring R] :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj (SSet.toTop.obj K)) := by
  let _ := realization_pathConnected K hK
  obtain ⟨x⟩ : Nonempty (SSet.toTop.obj K) := inferInstance
  refine TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
    (x := x) (n := 2) ?_ R (by decide) (by decide)
  intro k hk
  have h0 : k = 0 ∨ k = 1 := by omega
  rcases h0 with rfl | rfl
  · exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton
  · exact h x

/-- First singular homology vanishes in every actual localized GL zero grading fibre. -/
theorem localizedGL_zero_allLevels_fiber_firstHomology_isZero (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n)
    (R : Type 1) [Ring R] :
    IsZero (((singularHomologyFunctor (ModuleCat.{1} R) 1).obj (ModuleCat.of R R)).obj
      (SSet.toTop.obj
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber n I))) :=
  isZero_firstHomology_of_connected_piOne _
    (localizedGL_zero_allLevels_fiber_isConnected p eT n I)
    (localizedGL_zero_allLevels_fiber_piOne_subsingleton p eT n I) R

/-- Fibrewise vanishing gives vanishing of a graded level's singular homology. -/
theorem gradingLevel_homology_isZero (G : GradedGamma.{u}) (n k : ℕ)
    (R : Type u) [Ring R]
    (h : ∀ I : Vec n,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
        (SSet.toTop.obj (G.fiber n I)))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
      (SSet.toTop.obj (G.E.level n))) := by
  let X : ULift.{u} (Vec n) → TopCat.{u} := fun I => SSet.toTop.obj (G.fiber n I.down)
  let F := (singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)
  have hc := TauCeti.isColimitCofanSingularHomology
    X (ModuleCat.{u} R) (ModuleCat.of R R) k
  have hz : IsZero (F.obj (TopCat.of (Σ I, X I))) := by
    rw [IsZero.iff_id_eq_zero]
    apply hc.hom_ext
    intro I
    exact (h I.as.down).eq_of_src _ _
  exact hz.of_iso (F.mapIso (asIso (gradingRealizationMap G n))).symm

/-- First singular homology of every literal localized GL zero Γ-level vanishes. -/
theorem localizedGL_zero_allLevels_firstHomology_isZero (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (R : Type 1) [Ring R] :
    IsZero (((singularHomologyFunctor (ModuleCat.{1} R) 1).obj (ModuleCat.of R R)).obj
      (SSet.toTop.obj
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.level n))) :=
  gradingLevel_homology_isZero
    (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded n 1 R
    (fun I => localizedGL_zero_allLevels_fiber_firstHomology_isZero p eT n I R)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
