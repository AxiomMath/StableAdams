module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import all Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import all Mathlib.Algebra.Algebra.Subalgebra.Lattice
import all Mathlib.Algebra.Star.NonUnitalSubalgebra
import all Mathlib.AlgebraicGeometry.Spec
import all Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all Mathlib.Order.BooleanAlgebra.Defs
import all Mathlib.Order.BoundedOrder.Basic
import all Mathlib.Topology.Category.CompHausLike.Basic
import all Mathlib.Topology.Category.CompactlyGenerated
import all Mathlib.Topology.Category.FinTopCat
import all Mathlib.Topology.Category.Sequential
import all TauCeti.AlgebraicTopology.SimplicialComplex.Cell
import all TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.ConcreteCategory.Notation
import all Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import all TauCeti.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Basic.Opposite
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupCriterion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamilyUnit
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
public import StableAdams.AlgebraicTopology.Quasicategory.Core.MappingSpaceComponents

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.Core
open StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar StableAdams.PLocalStableAdamsConjecture.CoreMappingComponents

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private I z x from StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
open private O kan qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
open private sourceMark from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamilyUnit
open private unitPt from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private test test_comp_left test_based from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
open private ambient_test from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupCriterion
attribute [local instance] symSimplicial

universe u
private def rt {S T : SSet.{u}} (n : ℕ) (g : S ⟶ T) (a : S _⦋0⦌) :=
  test n (SSet.toTop.map g).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex a)

private theorem rt_post {S T U : SSet.{u}} {n : ℕ} (g : S ⟶ T) (h : T ⟶ U)
    (a : S _⦋0⦌) (hh : rt n h (g.app _ a)) : rt n (g ≫ h) a ↔ rt n g a := by
  unfold rt at *
  rw [vertex_naturality] at hh
  rw [Functor.map_comp]
  exact test_comp_left n _ _ _ hh

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem core_rt_of_label (p m n : ℕ) (a : _)
    (hl : rt n (nativePositiveCentralEnrichedSingMap X p m) a) :
    rt n (nativePositiveCentralCoreLoopFamily X p m) a := by
  letI := centralModelStructure p
  let B : O p := Y X p m
  letI := kan p B B
  letI := qcat p
  let g := nativePositiveCentralCoreLoopFamily X p m
  let l := nativePositiveCentralEnrichedSingMap X p m
  let i := fmapPost (I (O := O p)) (z B) (z B)
  let c := eqToHom (congrArg (fun t => FMap t t) (endAutBarToCore_ambient_vertex B))
  have hc : rt n (cMap (x B) (x B)) (l.app _ a) := (cMap_weq (x B) (x B)).2 n _
  have hr := (rt_post l _ a hc).mpr hl
  have hs : rt n (g ≫ i ≫ c) a := (congrArg (fun k => rt n k a)
    (nativePositiveCentralCoreLoopFamily_ambient X p m)).mpr hr
  have hi : rt n i (g.app _ a) := (test_based n _ (vertex_naturality i (g.app _ a)).symm).mp
    (coreFMapComponent_real_bijective (z B) (z B) (g.app _ a) n)
  have he : rt n c (i.app _ (g.app _ a)) := (SSetW.isWeakEquivalence_of_isIso c).2 n _
  exact (rt_post g (i ≫ c) a ((rt_post i c _ he).mpr hi)).mp hs

private theorem core_rt (p m n : ℕ) (h : Function.Bijective (nativePositiveCentralEnrichedHomotopyMap X p m n)) :
    rt n (nativePositiveCentralCoreLoopFamily X p m) (sourceMark X m) :=
  core_rt_of_label X p m n _ ((test_comp_left n _ _ _ ((IsWeakHomotopyEquivalence.of_homeomorph
    (realULiftHomeo.{1,0} _)).2 n _)).mp ((ambient_test X p m n).mp h))

end StableAdams.EvenPicardSpectrum.MayRectification
