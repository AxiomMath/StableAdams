module

public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.HomotopyInvariance
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomotopyGroups
public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.Pinch
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed
import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.DirectSum
import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SmashHomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegreeGen

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationDegree

abbrev smashH (X : CofSp) := (fzC ⋙ tensorLeft X) ⋙ cofibrantToMonoidalHo

abbrev smashGroup (X : CofSp) (q : ℤ) (K : PointedSSet.{0}) :=
  piH q ((smashH X).obj K)

def smashMap (X : CofSp) (q : ℤ) {K L : PointedSSet.{0}} (f : K ⟶ L) :
    smashGroup X q K →+ smashGroup X q L :=
  pmap q ((smashH X).map f)

theorem smashMap_comp (X : CofSp) (q : ℤ) {K L M : PointedSSet.{0}}
    (f : K ⟶ L) (g : L ⟶ M) (x : smashGroup X q K) :
    smashMap X q (f ≫ g) x = smashMap X q g (smashMap X q f x) := by
  rw [smashMap, (smashH X).map_comp, pmap_comp]
  rfl

theorem smashMap_id (X : CofSp) (q : ℤ) (K : PointedSSet.{0}) (x : smashGroup X q K) :
    smashMap X q (𝟙 K) x = x := by
  rw [smashMap, CategoryTheory.Functor.map_id, pmap_id]

theorem smashH_eq_of_freeH (X : CofSp) {K L : PointedSSet.{0}} {f g : K ⟶ L}
    (h : freeH.map f = freeH.map g) : (smashH X).map f = (smashH X).map g := by
  apply (cancel_epi (μI X (fzC.obj K)).hom).1
  change Functor.LaxMonoidal.μ cofibrantToMonoidalHo X (fzC.obj K) ≫
      cofibrantToMonoidalHo.map (X ◁ fzC.map f) =
    Functor.LaxMonoidal.μ cofibrantToMonoidalHo X (fzC.obj K) ≫
      cofibrantToMonoidalHo.map (X ◁ fzC.map g)
  rw [← Functor.LaxMonoidal.μ_natural_right, ← Functor.LaxMonoidal.μ_natural_right]
  exact congrArg (fun φ => ob X ◁ φ ≫ (μI X (fzC.obj L)).hom) h

theorem smashMap_homotopic (X : CofSp) (q : ℤ) {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}
    (f g : PtMapSet y z) (h : ContinuousMap.HomotopicRel f.1 g.1 {y}) :
    smashMap X q (singMap f) = smashMap X q (singMap g) :=
  congrArg (pmap q) (smashH_eq_of_freeH X (freeH_eq_of_homotopicRel f g h))

def toZero (K : PointedSSet.{0}) : K ⟶ zP :=
  Under.homMk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

def fromZero (K : PointedSSet.{0}) : zP ⟶ K :=
  Under.homMk K.hom (Category.id_comp _)

theorem singMap_const {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (y : Y) (z : Z) :
    singMap (⟨ContinuousMap.const Y z, rfl⟩ : PtMapSet y z) =
      toZero (sT (TopCat.of Y) y) ≫ fromZero (sT (TopCat.of Z) z) := by
  apply Under.UnderMorphism.ext
  ext m a
  apply (TopCat.toSSetObjEquiv (TopCat.of Z) m).injective
  rfl

theorem smashGroup_zero (X : CofSp) (q : ℤ) : Subsingleton (smashGroup X q zP) :=
  (sub_Phi q (X ⊗ fzC.obj zP)).2
    (true_subsingleton_of_isZero q (isZero_G_zP (smashF X.obj)))

theorem smashMap_const (X : CofSp) (q : ℤ) {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] (y : Y) (z : Z)
    (a : smashGroup X q (sT (TopCat.of Y) y)) :
    smashMap X q (singMap (⟨ContinuousMap.const Y z, rfl⟩ : PtMapSet y z)) a = 0 := by
  rw [singMap_const, smashMap_comp]
  have := smashGroup_zero X q
  rw [Subsingleton.elim (smashMap X q (toZero _) a) 0, map_zero]

variable (n : ℕ) [NeZero n]

abbrev cubeFamily (_ : Fin 2) : TopCat.{0} := TopCat.of (CubeSphere n)

abbrev cubeBase (_ : Fin 2) : cubeFamily n 0 := sphereBase n

theorem wedge_surjective (X : CofSp) (q : ℤ)
    (z : smashGroup X q (sT (TopCat.of (SphereWedge n)) (wedgeBase n))) :
    ∃ a : Fin 2 → smashGroup X q (sT (TopCat.of (CubeSphere n)) (sphereBase n)),
      ∑ j, smashMap X q (singMap (wedgeIncl n j)) (a j) = z := by
  let Q := cubeFamily n
  let b : ∀ j, Q j := cubeBase n
  have hb : ∀ j, StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({b j} : Set (Q j)) :=
    fun _ => isClosedHEP_sphereBase n
  obtain ⟨y, hy⟩ := (pSm X q (splitW Q b 0) (splitW_weak Q b 0 hb)).surjective z
  obtain ⟨a, ha⟩ := (wedgeSumEquiv X Q b 0 q).surjective y
  refine ⟨a, ?_⟩
  rw [← hy, ← ha]
  change (∑ j, smashMap X q (singMap (wedgeIncl n j)) (a j)) =
    smashMap X q (splitW Q b 0) (∑ j, smashMap X q (psi Q b 0 j) (a j))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smashMap_comp, psi_splitW]
  rfl

end StableAdams.LocalizedTwoSphere.LocalizationDegree
