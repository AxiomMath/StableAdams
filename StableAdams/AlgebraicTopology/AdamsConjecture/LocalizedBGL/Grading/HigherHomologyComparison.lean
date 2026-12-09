module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyLowDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.BarColumn
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LevelHomologyComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.BarHomologyComparison
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.BottomHomologyIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The grading comparison through one degree above every positive level

Repeated circle shifts retain the original Γ-level H₀/H₁ comparison and
positive epimorphisms. The point in outer degree zero raises the finite
comparison range at every literal Segal level.
-/

open CategoryTheory Limits Opposite Simplicial HomologicalComplex
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private theorem zeroColumn_homology_square {B C : GammaSpace.{u}} (f : B ⟶ C)
    (a : SimplexCategoryᵒᵖ) (R : Type u) [Ring R] (i : ℕ) :
    SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f 0).app a)) (ModuleCat.of R R) i ≫
        SSet.homologyMap (PtSSet.toSSet.map (nablaBisZeroColumnIso C a).hom) (ModuleCat.of R R) i =
      SSet.homologyMap (PtSSet.toSSet.map (nablaBisZeroColumnIso B a).hom) (ModuleCat.of R R) i ≫
        SSet.homologyMap (PtSSet.toSSet.map (f.hom.app (smashObj (circle.obj a) (FinPt.of 1))))
          (ModuleCat.of R R) i := by
  have h := congrArg (fun g => PtSSet.toSSet.map g) (nablaBisZeroColumnIso_naturality f a)
  simp only [Functor.map_comp] at h
  have hh := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) i) h
  simpa only [SSet.homologyMap_comp] using hh

private theorem zeroColumn_homology_isIso {B C : GammaSpace.{u}} (f : B ⟶ C)
    (a : SimplexCategoryᵒᵖ) (R : Type u) [Ring R] (i : ℕ)
    (h : IsIso (SSet.homologyMap (PtSSet.toSSet.map
      (f.hom.app (smashObj (circle.obj a) (FinPt.of 1)))) (ModuleCat.of R R) i)) :
    IsIso (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f 0).app a)) (ModuleCat.of R R) i) := by
  let _ := h
  rw [← isIso_comp_right_iff _ (SSet.homologyMap
    (PtSSet.toSSet.map (nablaBisZeroColumnIso C a).hom) (ModuleCat.of R R) i),
    zeroColumn_homology_square]
  infer_instance

private theorem zeroColumn_homology_epi {B C : GammaSpace.{u}} (f : B ⟶ C)
    (a : SimplexCategoryᵒᵖ) (R : Type u) [Ring R] (i : ℕ)
    (h : Epi (SSet.homologyMap (PtSSet.toSSet.map
      (f.hom.app (smashObj (circle.obj a) (FinPt.of 1)))) (ModuleCat.of R R) i)) :
    Epi (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f 0).app a)) (ModuleCat.of R R) i) := by
  let _ := h
  rw [← epi_comp_iff_of_isIso _ (SSet.homologyMap
    (PtSSet.toSSet.map (nablaBisZeroColumnIso C a).hom) (ModuleCat.of R R) i),
    zeroColumn_homology_square]
  infer_instance

private theorem nablaBisMap_shift_app {B C : GammaSpace.{u}} (f : B ⟶ C)
    (a : SimplexCategoryᵒᵖ) (n : ℕ) :
    (nablaBisMap f n).app a =
      GammaSpace.nablaLevelMap (StableAdams.ConnectiveComplexKTheory.HZ.gammaShiftHom f a) n := by
  ext K x
  rfl

/-- Γ-level H₀/H₁ isomorphisms and epimorphisms give one-above-level homology comparison. -/
theorem nabla_homology_one_above_comparison (n : ℕ)
    {B C : GammaSpace.{u}} (f : B ⟶ C) (R : Type u) [Ring R]
    (hIso : ∀ Y i, i ≤ 1 → IsIso (SSet.homologyMap
      (PtSSet.toSSet.map (f.hom.app Y)) (ModuleCat.of R R) i))
    (hEpi : ∀ Y i, Epi (SSet.homologyMap
      (PtSSet.toSSet.map (f.hom.app Y)) (ModuleCat.of R R) i)) :
    (∀ k, k ≤ n + 2 → IsIso (SSet.homologyMap
      (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1))) (ModuleCat.of R R) k)) ∧
    Epi (SSet.homologyMap (PtSSet.toSSet.map (GammaSpace.nablaLevelMap f (n + 1)))
      (ModuleCat.of R R) (n + 3)) := by
  induction n generalizing B C with
  | zero =>
    have hi : ∀ a i, i ≤ 1 → IsIso (SSet.homologyMap
        (PtSSet.toSSet.map ((nablaBisMap f 0).app a)) (ModuleCat.of R R) i) :=
      fun a i hi => zeroColumn_homology_isIso f a R i (hIso _ i hi)
    have he : ∀ a i, i ≤ 2 → Epi (SSet.homologyMap
        (PtSSet.toSSet.map ((nablaBisMap f 0).app a)) (ModuleCat.of R R) i) :=
      fun a i _ => zeroColumn_homology_epi f a R i (hEpi _ i)
    exact ⟨fun k hk => nabla_homology_isIso_step f 0 1 R hi he k hk,
      nabla_homology_epi_step f 0 1 R hi he⟩
  | succ n ih =>
    have hs : ∀ a,
        (∀ k, k ≤ n + 2 → IsIso (SSet.homologyMap
          (PtSSet.toSSet.map ((nablaBisMap f (n + 1)).app a)) (ModuleCat.of R R) k)) ∧
        Epi (SSet.homologyMap (PtSSet.toSSet.map ((nablaBisMap f (n + 1)).app a))
          (ModuleCat.of R R) (n + 3)) := by
      intro a
      rw [nablaBisMap_shift_app]
      exact ih (StableAdams.ConnectiveComplexKTheory.HZ.gammaShiftHom f a)
        (fun Y i hi => hIso (smashObj (circle.obj a) Y) i hi)
        (fun Y i => hEpi (smashObj (circle.obj a) Y) i)
    have hi : ∀ a i, i ≤ n + 2 → IsIso (SSet.homologyMap
        (PtSSet.toSSet.map ((nablaBisMap f (n + 1)).app a)) (ModuleCat.of R R) i) :=
      fun a i hi => (hs a).1 i hi
    have he : ∀ a i, i ≤ n + 2 + 1 → Epi (SSet.homologyMap
        (PtSSet.toSSet.map ((nablaBisMap f (n + 1)).app a)) (ModuleCat.of R R) i) := by
      intro a i hi'
      by_cases hi'': i ≤ n + 2
      · have := hi a i hi''
        infer_instance
      · have heq : i = n + 3 := by omega
        subst i
        exact (hs a).2
    refine ⟨fun k hk => nabla_homology_isIso_step f (n + 1) (n + 2) R hi he k (by omega), ?_⟩
    exact nabla_homology_epi_step f (n + 1) (n + 2) R hi he

private theorem gradingHom_levelMap_eq (G : GradedGamma.{u}) (Y : FinPt) :
    PtSSet.toSSet.map ((gradingHom G).hom.app Y) = gradingLevelMap G Y.n := by
  cases Y
  rfl

/-- The literal localized GL grading map is an isomorphism through one above every positive level. -/
theorem localizedGL_zero_gradingNabla_higher_homology_isIso
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (R : Type 1) [CommRing R] (n k : ℕ) (hk : k ≤ n + 2) :
    IsIso (SSet.homologyMap (PtSSet.toSSet.map (GammaSpace.nablaLevelMap
      (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) (n + 1)))
      (ModuleCat.of R R) k) := by
  apply (nabla_homology_one_above_comparison n
    (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) R ?_ ?_).1 k hk
  · intro Y i hi
    rw [gradingHom_levelMap_eq]
    rcases i with _ | _ | i
    · exact localizedGL_zero_gradingLevelMap_homologyZero_isIso p eT Y.n R
    · exact localizedGL_zero_gradingLevelMap_homologyOne_isIso p eT Y.n R
    · omega
  · intro Y i
    rw [gradingHom_levelMap_eq]
    by_cases hi : i = 0
    · subst i
      have := localizedGL_zero_gradingLevelMap_homologyZero_isIso p eT Y.n R
      infer_instance
    · exact localizedGL_zero_gradingLevelMap_positive_homology_epi p eT Y.n R i hi

/-- The same literal grading map is epimorphic one degree beyond the finite isomorphism range. -/
theorem localizedGL_zero_gradingNabla_higher_homology_epi
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (R : Type 1) [CommRing R] (n : ℕ) :
    Epi (SSet.homologyMap (PtSSet.toSSet.map (GammaSpace.nablaLevelMap
      (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) (n + 1)))
      (ModuleCat.of R R) (n + 3)) := by
  apply (nabla_homology_one_above_comparison n
    (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) R ?_ ?_).2
  · intro Y i hi
    rw [gradingHom_levelMap_eq]
    rcases i with _ | _ | i
    · exact localizedGL_zero_gradingLevelMap_homologyZero_isIso p eT Y.n R
    · exact localizedGL_zero_gradingLevelMap_homologyOne_isIso p eT Y.n R
    · omega
  · intro Y i
    rw [gradingHom_levelMap_eq]
    by_cases hi : i = 0
    · subst i
      have := localizedGL_zero_gradingLevelMap_homologyZero_isIso p eT Y.n R
      infer_instance
    · exact localizedGL_zero_gradingLevelMap_positive_homology_epi p eT Y.n R i hi

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
