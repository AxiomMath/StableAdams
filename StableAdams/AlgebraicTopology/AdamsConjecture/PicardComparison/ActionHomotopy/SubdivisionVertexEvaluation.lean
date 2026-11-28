module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.CotensorChartRestriction

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite Simplicial SimplicialCategory SSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private X from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
open private mark from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.PrismOfCylinder

attribute [local instance] symSimplicial

private abbrev Path01 := EnrichedCategory.Hom (V := SSet.{0}) t0.{0} t1.{0}

private def chartEvaluation {A B C : NativeCofSpectrum} (f : A ⟶ B) (g : B ⟶ C) :=
  (toUnit Path01 ≫ eHomEquiv SSet.{0} g) ≫ eHomWhiskerRight SSet.{0} f C

private theorem chartedEvaluation_coherentEdge
    {A A' B C : NativeCofSpectrum} (h : A = A') (f : A ⟶ B) (f' : A' ⟶ B)
    (chart : HEq f f') (g : B ⟶ C) (q : A' ⟶ C) (hq : f' ≫ g = q)
    (E : Path01 ⟶ sHom A C) (hE : E = chartEvaluation f g)
    (e : (hcNerve.{0,1} NativeCofSpectrum) _⦋1⦌)
    (he : e = (MappingComplexComponents.nerveToCoherent NativeCofSpectrum).app (op ⦋1⦌) (ComposableArrows.mk₁ q)) :
    HEq (E.app (op ⦋0⦌) p01) ((e.map t0 t1).app (op ⦋0⦌) p01) := by
  subst A' E e
  rw [eq_of_heq chart, chartEvaluation]
  have value := (MappingComplexComponents.eHomEquiv_comp_whiskerRight f' g).trans (congrArg (eHomEquiv SSet.{0}) hq)
  have hvalue := ConcreteCategory.congr_hom (NatTrans.congr_app value (op ⦋0⦌)) PUnit.unit
  exact (hvalue.trans (nativeMayOrdinaryCoherentEdge_atPath q).symm).heq

open private RankVertex degree from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluation

private abbrev degeneracy := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0

section

variable (Y : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj Y).obj U)]
  (laws : MayOperatorBarGrothLaws Y) {m : ℕ} (c : RankVertex Y m)
  (v : ⦋0⦌ ⟶ ⦋degree Y c⦌)

private abbrev degenerateVertex :=
  (nerve (simplexCategoryOf (selfEqRankSing Y (m + 1)))).map degeneracy.op c

private abbrev freeEvaluation :
    nativeMayRankCotensor Y (m + 1) (degree Y c) ⟶ nativeMayRawRankActionObject Y m :=
  asCofSpectrumMap (cotensorAtVertex v (maySingularPower (smallPointed Y) (m + 1)))

private def degenerateCotensorEvaluation :=
  chartEvaluation (nativeMayRawRankOrdinary_cotensorIso Y laws (degenerateVertex Y c) 0).hom
    (freeEvaluation Y c v)

private theorem degenerateCotensorEvaluation_atPath
    (e : (hcNerve.{0, 1} NativeCofSpectrum) _⦋1⦌)
    (he : e = (MappingComplexComponents.nerveToCoherent NativeCofSpectrum).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (nativeMayRawRankVertexEvaluation Y laws c v))) :
    HEq ((degenerateCotensorEvaluation Y laws c v).app (op ⦋0⦌) p01)
      ((e.map t0 t1).app (op ⦋0⦌) p01) := by
  have ho := NatTrans.naturality_apply (nativeMayRawRankOrdinary Y laws (m + 1)) degeneracy.op c
  let A := ((nativeMayRawRankOrdinary Y laws (m + 1)).app (op ⦋1⦌) (degenerateVertex Y c)).obj 0
  let A' := ((nativeMayRawRankOrdinary Y laws (m + 1)).app (op ⦋0⦌) c).obj 0
  let B := nativeMayRankCotensor Y (m + 1) (degree Y c)
  let C := nativeMayRawRankActionObject Y m
  have obj : A = A' := congrArg (fun d : ComposableArrows NativeCofSpectrum 1 => d.obj 0) ho
  have chart := (nativeMayRawRankOrdinary_cotensorIso_reindex Y laws degeneracy c 0).2.1
  let f : A ⟶ B := (nativeMayRawRankOrdinary_cotensorIso Y laws (degenerateVertex Y c) 0).hom
  let f' : A' ⟶ B := (nativeMayRawRankOrdinary_cotensorIso Y laws c 0).hom
  let g : B ⟶ C := freeEvaluation Y c v
  have hc : HEq f f' := chart
  apply chartedEvaluation_coherentEdge (A := A) (A' := A') (B := B) (C := C) obj f f' hc g
    (nativeMayRawRankVertexEvaluation Y laws c v)
  · rfl
  · rfl
  · exact he

end

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

/-- The constant free cotensor evaluation with the actual chart for the
degenerate marked simplex. -/
abbrev originalMayMarkedDegenerateCotensorEvaluation :=
  degenerateCotensorEvaluation (X p) (originalMayStrictLaws p) (mark p m) (𝟙 ⦋0⦌)

/-- The degree-zero evaluation with the degenerate source chart has the
same marked crossing value as the literal ordinary cotensor edge. -/
theorem originalMayMarkedDegenerateCotensorEvaluation_atPath :
    HEq ((originalMayMarkedDegenerateCotensorEvaluation p m).app (op ⦋0⦌) p01)
      (((originalMayMarkedCotensorRawEdge p m).map t0 t1).app (op ⦋0⦌) p01) :=
  degenerateCotensorEvaluation_atPath (X p) (originalMayStrictLaws p) (mark p m) (𝟙 ⦋0⦌)
    (originalMayMarkedCotensorRawEdge p m) rfl

end StableAdams.EvenPicardSpectrum.MayRectification
