module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.CubeParameter
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChain
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainEnrichedFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial SSet
open StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem mem_mixedSelection {n : ℕ} {a b : T.{0} n} {U : SimplexCategoryᵒᵖ}
    (x : (EnrichedCategory.Hom (V := SSet.{0}) a b).obj U) (i : Fin (U.unop.len+1))
    {z : Fin (n+1)} (ha : a.as.down < z) (hb : z < b.as.down) :
    ULift.up z ∈ mayCotensorCubeSelections ((toCube a.as b.as).app U x) i ↔
      z ∈ pathSet (x.obj i) := by
  classical
  rw [mem_mayCotensorCubeSelections]
  constructor
  · rintro ⟨ha', hb', hz⟩
    rw [toCube_app] at hz
    by_contra h
    change ULift.up z ∉ (x.obj i).I at h
    rw [ite_eq_right h] at hz
    exact (by decide : (0 : Fin 2) ≠ 1) hz
  · intro hz
    refine ⟨ha, hb, ?_⟩
    rw [toCube_app, ite_eq_left]
    exact hz

/-- At the first target gap, the mixed evaluation cut equals the actual
coordinate of the diagonal-to-coherent comparison. -/
theorem mayCotensorLastSourceCut_eq_uMax {n : ℕ} {a b : T.{0} n}
    (colour : Fin (n+1) →o Fin 2) (r : Gap a.as.down b.as.down)
    (hcolour : ∀ z, colour z = 0 ↔ z < r.1) {U : SimplexCategoryᵒᵖ}
    (x : (EnrichedCategory.Hom (V := SSet.{0}) a b).obj U) (i : Fin (U.unop.len+1)) :
    (mayCotensorLastSourceCut (colour.comp OrderHom.id.uliftLeftMap) a.as
      (mayCotensorCubeSelections ((toCube a.as b.as).app U x) i)).down =
        uMax (pathSet (x.obj i)) (pathSet_left (x.obj i)) r := by
  let selected := mayCotensorCubeSelections ((toCube a.as b.as).app U x) i
  let cut := mayCotensorLastSourceCut (colour.comp OrderHom.id.uliftLeftMap) a.as selected
  have spec := mayCotensorLastSourceCut_spec (colour.comp OrderHom.id.uliftLeftMap) a.as selected
  symm
  apply uMax_eq _ _ r
  · rcases spec.1 with h | ⟨h, _⟩
    · rw [h]
      exact pathSet_left (x.obj i)
    · obtain ⟨ha, hb, _⟩ := (mem_mayCotensorCubeSelections _ _).mp h
      exact (mem_mixedSelection x i ha hb).mp h
  · rcases spec.1 with h | ⟨_, h⟩
    · rw [h]
      exact r.property.1
    · exact (hcolour _).mp h
  · intro z hz hzr
    have lower : a.as.down ≤ z := (x.obj i).left_le _ hz
    change ULift.up z ≤ cut
    apply spec.2
    rcases lower.eq_or_lt with h | h
    · exact Or.inl (congrArg ULift.up h.symm)
    · exact Or.inr ⟨(mem_mixedSelection x i h (hzr.trans_le r.property.2)).mpr hz,
        (hcolour _).mpr hzr⟩

/-- The coordinate of an actual `thetaMap` gap, regarded as a choice of
cut in the chain of simplices starting at the left endpoint. -/
def mayCotensorEtaGapCuts {n : ℕ} {a b : T.{0} n}
    (r : Gap a.as.down b.as.down) {U : SimplexCategoryᵒᵖ}
    (x : (EnrichedCategory.Hom (V := SSet.{0}) a b).obj U) :
    Fin (U.unop.len+1) →o Set.Ici a.as where
  toFun i := ⟨ULift.up (uMax (pathSet (x.obj i)) (pathSet_left (x.obj i)) r),
    (x.obj i).left_le _ (uMax_spec (pathSet (x.obj i)) (pathSet_left (x.obj i)) r).1⟩
  monotone' i j h := uMax_mono (pathSet_left (x.obj i)) (pathSet_left (x.obj j))
    (fun _ hz => (x.map (homOfLE h)).1.1.1 hz) r

/-- At any starting simplex, evaluation uses the corresponding first
vertex of the exact diagonal-to-coherent gap cut. -/
theorem mayCotensorPathParameter_firstTargetGap_from {n : ℕ} {a b : T.{0} n}
    (F : (ULift.{0} (Fin (n+1)))ᵒᵖ ⥤ SimplexCategory)
    (colour : Fin (n+1) →o Fin 2) (r : Gap a.as.down b.as.down)
    (hcolour : ∀ z, colour z = 0 ↔ z < r.1) {U : SimplexCategoryᵒᵖ}
    (x : (EnrichedCategory.Hom (V := SSet.{0}) a b).obj U) :
    stdSimplex.objEquiv ((mayCotensorPathParameter F
      (colour.comp OrderHom.id.uliftLeftMap) a.as b.as).app U x) =
      mayCotensorCutParameter F a.as (mayCotensorEtaGapCuts r x) := by
  ext i : 3
  let cut := mayCotensorLastSourceCut (colour.comp OrderHom.id.uliftLeftMap) a.as
    (mayCotensorCubeSelections ((toCube a.as b.as).app U x) i)
  have hcut : cut = (mayCotensorEtaGapCuts r x i).val :=
    ULift.down_injective (mayCotensorLastSourceCut_eq_uMax colour r hcolour x i)
  let read := mayCotensorFirstVertexOrderHom F a.as
  change read ⟨cut, _⟩ = read (mayCotensorEtaGapCuts r x i)
  exact congrArg read (Subtype.ext hcut)

end StableAdams.EvenPicardSpectrum.MayRectification
