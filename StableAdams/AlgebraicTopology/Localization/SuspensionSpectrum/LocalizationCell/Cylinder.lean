module

public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.LocalEquivalence
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SmashingLocalization StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWHEP
open StableAdams.LocalizedTwoSphere.LocalizationDegree

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

def localMap (p : ℕ) (q : ℤ) {K L : PointedSSet.{0}} (f : K ⟶ L) :
    lpi p q ((freeSpectrum 0).obj K) →+ lpi p q ((freeSpectrum 0).obj L) :=
  (lpiMap p q ((freeSpectrum 0).map f)).hom

theorem localMap_comp (p : ℕ) (q : ℤ) {K L M : PointedSSet.{0}}
    (f : K ⟶ L) (g : L ⟶ M) (x : lpi p q ((freeSpectrum 0).obj K)) :
    localMap p q (f ≫ g) x = localMap p q g (localMap p q f x) := by
  simp only [localMap, lpiMap, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
  rfl

theorem localMap_id (p : ℕ) (q : ℤ) (K : PointedSSet.{0})
    (x : lpi p q ((freeSpectrum 0).obj K)) : localMap p q (𝟙 K) x = x := by
  simp only [localMap, lpiMap, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  rfl

theorem localMap_homotopic (p : ℕ) (q : ℤ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f g : PtMapSet x y) (h : ContinuousMap.HomotopicRel f.1 g.1 {x})
    (a : lpi p q ((freeSpectrum 0).obj (sT (TopCat.of X) x))) :
    localMap p q (singMap f) a = localMap p q (singMap g) a := by
  apply (localFreeEquiv p q _).injective
  change localFreeEquiv p q _ (lpiMap p q ((freeSpectrum 0).map (singMap f)) a) =
    localFreeEquiv p q _ (lpiMap p q ((freeSpectrum 0).map (singMap g)) a)
  rw [localFreeEquiv_natural, localFreeEquiv_natural, smashMap_homotopic (RpC p) q f g h]

variable (s : ℤ) (n : ℕ) [NeZero n]

def cylinderBottom : PtMapSet (sphereBase n) (bBase s n) := ⟨i s n, i_base s n⟩

def cylinderTop : PtMapSet (sphereBase n) (bBase s n) :=
  ⟨cylTop (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n),
    cylTop_base _ _ _⟩

def cylinderProjection : PtMapSet (bBase s n) (sphereBase n) :=
  ⟨cylProj (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n),
    degreeMap_base s n⟩

theorem cylinder_top_projection :
    (cylinderProjection s n).1.comp (cylinderTop s n).1 = ContinuousMap.id _ := rfl

theorem cylinder_bottom_projection :
    (cylinderProjection s n).1.comp (cylinderBottom s n).1 = degreeMap s n := rfl

def cylinderDeformation : ContinuousMap.HomotopyRel (ContinuousMap.id (B s n))
    ((cylinderTop s n).1.comp (cylinderProjection s n).1) {bBase s n} where
  toHomotopy := cylDeformation (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)
  prop' t x hx := by
    rcases hx with rfl
    change cylPt (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)
      (sphereBase n, t) = _
    exact cylPt_base _ _ _ t

theorem cylinder_projection_top_sing :
    singMap (cylinderTop s n) ≫ singMap (cylinderProjection s n) = 𝟙 _ := by
  rw [← singMap_comp]
  exact singMap_id _

theorem cylinder_bottom_projection_sing :
    singMap (cylinderBottom s n) ≫ singMap (cylinderProjection s n) = degreeSingMap s n := by
  rw [← singMap_comp]
  rfl

theorem cylinder_projection_top_local (p : ℕ) (q : ℤ)
    (x : lpi p q ((freeSpectrum 0).obj (sT (TopCat.of (B s n)) (bBase s n)))) :
    localMap p q (singMap (cylinderTop s n))
      (localMap p q (singMap (cylinderProjection s n)) x) = x := by
  rw [← localMap_comp, ← singMap_comp]
  have h := localMap_homotopic p q
    (⟨ContinuousMap.id (B s n), rfl⟩ : PtMapSet (bBase s n) (bBase s n))
    ⟨(cylinderTop s n).1.comp (cylinderProjection s n).1,
      (congrArg (cylinderTop s n).1 (cylinderProjection s n).2).trans (cylinderTop s n).2⟩
    ⟨cylinderDeformation s n⟩ x
  rw [singMap_id, localMap_id] at h
  exact h.symm

theorem cylinder_top_projection_local (p : ℕ) (q : ℤ)
    (x : lpi p q ((freeSpectrum 0).obj (sT (TopCat.of (CubeSphere n)) (sphereBase n)))) :
    localMap p q (singMap (cylinderProjection s n))
      (localMap p q (singMap (cylinderTop s n)) x) = x := by
  rw [← localMap_comp, cylinder_projection_top_sing, localMap_id]

theorem cylinder_projection_bijective (p : ℕ) (q : ℤ) :
    Function.Bijective (localMap p q (singMap (cylinderProjection s n))) :=
  ⟨Function.LeftInverse.injective (cylinder_projection_top_local s n p q),
    Function.RightInverse.surjective (cylinder_top_projection_local s n p q)⟩

theorem cylinder_bottom_bijective (p : ℕ) [Fact p.Prime]
    (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (q : ℤ) :
    Function.Bijective (localMap p q (singMap (cylinderBottom s n))) := by
  have hd : Function.Bijective (localMap p q (degreeSingMap s n)) :=
    lpiMap_bijective_of_WJp p q _ (degree_WJp p s hs n)
  have hp := cylinder_projection_bijective s n p q
  have he : localMap p q (degreeSingMap s n) =
      (localMap p q (singMap (cylinderProjection s n))).comp
        (localMap p q (singMap (cylinderBottom s n))) := by
    ext x
    rw [← cylinder_bottom_projection_sing s n, localMap_comp]
    rfl
  constructor
  · intro x y h
    apply hd.1
    rw [he]
    exact congrArg (localMap p q (singMap (cylinderProjection s n))) h
  · intro y
    obtain ⟨x, hx⟩ := hd.2 (localMap p q (singMap (cylinderProjection s n)) y)
    refine ⟨x, hp.1 ?_⟩
    rw [he] at hx
    exact hx

theorem cylinder_bottom_WJp (p : ℕ) [Fact p.Prime]
    (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) :
    WJp p ((freeSpectrum 0).map (singMap (cylinderBottom s n))) := by
  refine (WJp_iff_smash_WOmega p _).2 ((WOmega_iff_piSeq_omegaRep _).2 fun q => ?_)
  rw [ConcreteCategory.isIso_iff_bijective]
  exact cylinder_bottom_bijective s n p hs q

end StableAdams.LocalizedTwoSphere.LocalizationCells
