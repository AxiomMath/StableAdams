module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Components
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LevelComponents
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LowDegreeChains
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual grading comparison in low degrees

The components of the discrete grading target identify with its lifted grade
vectors. The literal grading map induces this identification, and consequently
is a homology isomorphism in degrees zero and one on every localized GL level.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Components of a constant simplicial set are its original elements. -/
def constantComponentEquiv (A : Type u) :
    SSet.π₀ ((Functor.const SimplexCategoryᵒᵖ).obj A) ≃ A where
  toFun := SSet.π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj A) id
    (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
  invFun := SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj A)
  left_inv a := by
    induction a with | mk x => rfl
  right_inv _ := rfl

/-- The constant-component identification evaluates a vertex literally. -/
theorem constantComponentEquiv_mk (A : Type u) (x : A) :
    constantComponentEquiv A
      (SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj A) x) = x := rfl

/-- The underlying actual grading map at a Γ-level. -/
def gradingLevelMap (G : GradedGamma.{u}) (n : ℕ) :
    G.E.level n ⟶ gradingGamma.{u}.level n :=
  PtSSet.toSSet.map ((gradingHom G).hom.app (FinPt.of n))

/-- Components of the actual discrete grading target are its lifted grade vectors. -/
def gradingTargetComponentEquiv (n : ℕ) :
    (gradingGamma.{u}.level n).π₀ ≃ ULift.{u} (Vec n) :=
  constantComponentEquiv (ULift.{u} (Vec n))

/-- The actual component map of grading recovers the lifted original component grade. -/
theorem gradingLevelMap_components (G : GradedGamma.{u}) (n : ℕ)
    (a : (G.E.level n).π₀) :
    gradingTargetComponentEquiv.{u} n
        (SSet.mapπ₀ (gradingLevelMap G n) a) =
      ULift.up (gradingComponent G n a) := by
  induction a with | mk x => rfl

/-- Bijective original component grading gives bijectivity of the literal level map on components. -/
theorem gradingLevelMap_components_bijective (G : GradedGamma.{u}) (n : ℕ)
    (h : Function.Bijective (gradingComponent G n)) :
    Function.Bijective (SSet.mapπ₀ (gradingLevelMap G n)) := by
  constructor
  · intro a b hab
    apply h.injective
    have he := congrArg (gradingTargetComponentEquiv.{u} n) hab
    rw [gradingLevelMap_components, gradingLevelMap_components] at he
    exact ULift.up_injective he
  · intro b
    obtain ⟨a, ha⟩ := h.surjective (gradingTargetComponentEquiv.{u} n b).down
    refine ⟨a, (gradingTargetComponentEquiv.{u} n).injective ?_⟩
    rw [gradingLevelMap_components]
    apply ULift.ext
    exact ha

/-- Every actual localized GL grading level map is bijective on simplicial components. -/
theorem localizedGL_zero_gradingLevelMap_components_bijective
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) :
    Function.Bijective (SSet.mapπ₀
      (gradingLevelMap (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded n)) :=
  gradingLevelMap_components_bijective _ n
    (localizedGL_zero_allLevels_gradingComponent_bijective p eT n)

/-- Constant simplicial sets have zero positive homology with arbitrary module coefficients. -/
theorem constant_simplicial_homology_isZero (A : Type u) (R : Type u) [Ring R]
    (k : ℕ) (hk : k ≠ 0) :
    IsZero (SSet.homology ((Functor.const SimplexCategoryᵒᵖ).obj A)
      (ModuleCat.of R R) k) := by
  let e := (alternatingFaceMapComplex (ModuleCat R)).mapIso
      (Functor.constComp SimplexCategoryᵒᵖ A (sigmaConst.obj (ModuleCat.of R R))) ≪≫
    alternatingFaceMapComplexConst.app ((sigmaConst.obj (ModuleCat.of R R)).obj A)
  have hz := (exactAt_iff_isZero_homology _ k).1
    (ChainComplex.alternatingConst_exactAt
      ((sigmaConst.obj (ModuleCat.of R R)).obj A) k hk)
  exact hz.of_iso ((homologyFunctor _ _ k).mapIso e)

/-- Every actual discrete grade-vector Γ-level has zero positive homology. -/
theorem gradingGamma_level_homology_isZero (n : ℕ) (R : Type u) [Ring R]
    (k : ℕ) (hk : k ≠ 0) :
    IsZero (gradingGamma.{u}.level n |>.homology (ModuleCat.of R R) k) :=
  constant_simplicial_homology_isZero (ULift.{u} (Vec n)) R k hk

/-- The actual localized GL grading map is an isomorphism on zeroth simplicial homology. -/
theorem localizedGL_zero_gradingLevelMap_homologyZero_isIso
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (R : Type 1) [Ring R] :
    IsIso (SSet.homologyMap
      (gradingLevelMap (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded n)
      (ModuleCat.of R R) 0) :=
  homologyZero_isIso_of_components_bijective _ R
    (localizedGL_zero_gradingLevelMap_components_bijective p eT n)

/-- The actual localized GL grading map is an isomorphism on first simplicial homology. -/
theorem localizedGL_zero_gradingLevelMap_homologyOne_isIso
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (R : Type 1) [CommRing R] :
    IsIso (SSet.homologyMap
      (gradingLevelMap (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded n)
      (ModuleCat.of R R) 1) := by
  exact IsZero.isIso
    (localizedGL_zero_allLevels_simplicial_firstHomology_isZero p eT n R)
    (gradingGamma_level_homology_isZero n R 1 (by decide)) _

/-- The actual localized GL grading map is epimorphic on all positive simplicial homology. -/
theorem localizedGL_zero_gradingLevelMap_positive_homology_epi
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (R : Type 1) [Ring R] (k : ℕ) (hk : k ≠ 0) :
    Epi (SSet.homologyMap
      (gradingLevelMap (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded n)
      (ModuleCat.of R R) k) :=
  (gradingGamma_level_homology_isZero n R k hk).epi _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
