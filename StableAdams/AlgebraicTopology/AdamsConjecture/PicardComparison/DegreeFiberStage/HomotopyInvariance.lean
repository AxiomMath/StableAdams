module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.BarSubdivision
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCore
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SimplicialHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeZero
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCoreRealization
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Quasicategory.Core.PrismVerticalEdge
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

private abbrev degree : ℤ := 2 * (k : ℤ)
private abbrev K := selfEqRankBarSubdivision p k
private abbrev L := LocalizedFunctorJHomotopy.LL (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p)
private abbrev stage := selfEqRankBarSubdivisionCoreStage p k
private abbrev toLoc := degreeFiberToLocalizationCore p (degree k)

/-- The literal subdivision of every May rank bar has one component. -/
theorem selfEqRankBarSubdivision_components_subsingleton : Subsingleton (K p k).π₀ := by
  let := originalMayUnaryFiber_components_subsingleton p k
  exact ((selfEqRankBarSubdivisionInclude_weak p k).comp
    (nativeMaySubdivisionGradeInclude_weak p k)).bijective_mapπ₀.injective.subsingleton

/-- Higher bijectivity at the fixed source mark is invariant under
simplicial homotopy in the localization core. -/
theorem selfEqRankBarSubdivisionCoreStage_realPi_bijective_iff_of_coreHomotopy
    (comparison : K p k ⟶ (core (L p) : SSet.{1}))
    (h : StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic (stage p k ≫ toLoc p k) comparison)
    (x : (K p k) _⦋0⦌) (n : ℕ) :
    Function.Bijective (realVertexMapPi (stage p k) x (n + 2)) ↔
      Function.Bijective (realVertexMapPi comparison x (n + 2)) := by
  have hcomp := simpHomotopic_realizedPi_bijective_iff h (vertex x) (n + 2)
  rw [StableAdams.SectionedFibrationClassification.SimpWeak.toTop_comp_hom, homotopyGroupMap_comp] at hcomp
  let y := (stage p k).app _ x
  have hy := (bijective_hgMap_iff (N := Fin (n + 2)) (SSet.toTop.map (toLoc p k)).hom
    (vertex_naturality (toLoc p k) y).symm).mp
    (degreeFiberToLocalizationCore_real_bijective p (degree k) y n)
  have hy' : Function.Bijective (homotopyGroupMap (Fin (n + 2))
      (SSet.toTop.map (toLoc p k)).hom (SSet.toTop.map (stage p k) (vertex x))) := by
    rw [← vertex_naturality]
    exact hy
  simp only [realVertexMapPi, bijective_hgMap_iff]
  exact (Function.Bijective.of_comp_iff' hy' _).symm.trans hcomp

open StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology.Homotopy

section
variable (comparison : K p k ⟶ (core (L p) : SSet.{1}))
  (H : K p k ⊗ Δ[1] ⟶ L p)
  (h₀ : SSet.ι₀ ≫ H = (stage p k ≫ toLoc p k) ≫ (core (L p)).ι)
  (h₁ : SSet.ι₁ ≫ H = comparison ≫ (core (L p)).ι)
  (x : (K p k) _⦋0⦌)
  (hx : IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H x)))

local instance : Subsingleton (K p k).π₀ := selfEqRankBarSubdivision_components_subsingleton p k

end

end StableAdams.EvenPicardSpectrum.MayRectification
