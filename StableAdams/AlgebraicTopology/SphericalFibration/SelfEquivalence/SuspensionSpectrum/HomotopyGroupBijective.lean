module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.TopologicalFactorization
import StableAdams.AlgebraicTopology.GammaSpace.Delooping.AssemblyMapWeakEquiv
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
import StableAdams.Topology.Homotopy.PointedMappingSpace.CompactOpenComparison

@[expose] public section

open CategoryTheory Opposite Simplicial Topology SimplicialCategory MonoidalClosed
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SmashingLocalization

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private lower lower_post from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private topSing_eval from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.TopologicalFactorization
attribute [local instance] symSimplicial

private def bij {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (j : ℕ) (f : C(A,B)) :=
  ∀ x : A, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) f (x := x) rfl)

private theorem bij_comp_iff {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (j : ℕ) (f : C(A,B)) (g : C(B,C)) (hg : bij j g) : bij j (g.comp f) ↔ bij j f := by
  have h (x : A) : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) (g.comp f) (x := x) rfl =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g (x := f x) rfl ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (x := x) rfl :=
    funext fun a => (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g rfl f rfl a).symm
  constructor
  · intro hw x
    have he := hw x
    rw [h] at he
    refine ⟨fun _ _ eqn => he.injective (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g (x := f x) rfl) eqn), fun b => ?_⟩
    obtain ⟨a,ha⟩ := he.surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl b)
    exact ⟨a,(hg _).injective ha⟩
  · intro hf x
    rw [h]
    exact (hg _).comp (hf _)

universe u
private abbrev eps (A : TopCat.{u}) := (sSetTopAdj.counit.app A).hom
private theorem eps_bij (A : TopCat.{u}) (j : ℕ) : bij j (eps A) :=
  ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).mp
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit A)).2.2 j

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
private abbrev W (m : ℕ) := nativePositivePointedCGWH X m
private abbrev Maps (m : ℕ) := TopCat.of ((ihom (W X m)).obj (W X m))
private abbrev Labels (m : ℕ) := TopCat.of (SM X (m+1))
private abbrev forgetMap (m : ℕ) := nativeMapStarToCompactOpen (rpt (smallPointed X) (m+1))

private theorem compact_square (m : ℕ) :
    ((forgetMap X m).comp (eps (Maps X m))).comp (lower (nativePositiveTopMappingSing X m)) =
      (nativePositiveSmallCompactOpen X m).comp (eps (Labels X m)) := by
  ext y x
  obtain ⟨n,s,t,rfl⟩ := exists_simplex y
  let f := nativePositiveTopMappingSing X m
  have low : lower f (simplex s t) = simplex ((f.app (op ⦋n⦌) s).down) t :=
    (congrArg (realULiftHomeo.{1,0} _) (simplex_naturality f s t)).trans (realULiftHomeo_simplex _ _ t)
  change ((forgetMap X m) (eps (Maps X m) (lower f (simplex s t)))).1 x =
    (nativePositiveSmallCompactOpen X m (eps (Labels X m) (simplex s t))).1 x
  rw [low]
  simp only [eps, DeloopingAssemblyMap.counit_simplex]
  exact topSing_eval X m (op ⦋n⦌) s t x

theorem nativePositiveEnrichedSingMap_higher_bijective (m j : ℕ)
    (x : |TopCat.toSSet.obj (Labels X m)|) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (lower (nativePositiveEnrichedSingMap X m)) (x := x) rfl) := by
  let W₀ := W X m
  let : T2Space W₀ := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space _
  let : CWComplex (Set.univ : Set W₀) := RealizationCW.instCWComplex _
  have hc := (nativeSingularMappingComparison_weak W₀ W₀).2.2 (j+1)
  have hw : bij (j+1) (forgetMap X m) := fun b => nativeMapStarToCompactOpen_bijective _ b _
  have hb := (bij_comp_iff _ (eps (Maps X m)) _ hw).mpr (eps_bij _ _)
  have hg : bij (j+1) (nativePositiveSmallCompactOpen X m) := nativePositiveSmallCompactOpen_bijective X m j
  have he := (bij_comp_iff _ (eps (Labels X m)) _ hg).mpr (eps_bij _ _)
  rw [← compact_square] at he
  have h := (bij_comp_iff _ _ _ hb).mp he
  have eqn := (congrArg lower (nativePositiveEnrichedSingMap_topologicalFactor X m)).trans
    (lower_post (nativePositiveTopMappingSing X m) (nativeSingularMappingComparison W₀ W₀))
  exact ((congrArg (bij (j+1)) eqn).mpr ((bij_comp_iff _ _ _ hc).mpr h)) x

end StableAdams.EvenPicardSpectrum.MayRectification
