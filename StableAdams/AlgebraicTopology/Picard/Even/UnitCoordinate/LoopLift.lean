module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertexIsUnit
import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The even-level marked edge at the native unit mark

For **every** loop `σ` of the Picard core at the native unit vertex, `mayUnitVertex_evenLift`
produces a vertex `y` of the even zero space `targetZero p` over the image of the native unit
vertex, a loop `s` at `y`, and the equation `hs` comparing its projection with the pushed core
loop `σ`:

* the native unit vertex lies in the basepoint component of the Picard zero space
  (`unit_components`, `spectralZero_basepoint`, and the factorization of `u₀` through
  `unitFibreToZero`);
* `projectionZero` is a Kan fibration (level zero of the fibration `evenProjection`), so the
  connecting edge from the projected basepoint lifts (`lift_edge`), giving
  `y` with `h`;
* `projectionZero` is bijective on `π₁` (`projectionVertexEquiv`) and every class is an edge loop
  of the Kan complex `targetZero p` (`exists_edgeLoop_eq`), giving `s` with `hs`.

Kitchloo, proof of Theorem 5.12 (`Pic^ev` as the even part of the Picard space). The
lift is unique up to the choices of `y` and `s`, which are not constrained by the paper.
The stable trace comparison for such a lift is `htrace_of_projected`.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.EvenLift

universe u

/-- `Δ[1] → Δ[0]` is weak. -/
lemma toPt_Δ1_weak : SSetW.IsWeakEquivalence (RelNerve.toPt (Δ[1] : SSet.{u})) := by
  have := StableAdams.SectionedFibrationClassification.Core.nerve_terminal_weak StableAdams.SectionedFibrationClassification.Core.ulTerminal.{u}
  rw [show RelNerve.toPt (Δ[1] : SSet.{u}) = (SSet.stdSimplex.isoNerve.{u} 1).hom ≫ RelNerve.toPt _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp this

/-- The vertex inclusions `Δ[0] ⟶ Δ[1]` are weak. -/
lemma δ_weak (k : Fin 2) :
    SSetW.IsWeakEquivalence (SSet.stdSimplex.δ k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  refine SSetW.IsWeakEquivalence.of_comp_left toPt_Δ1_weak ?_
  rw [show SSet.stdSimplex.δ k ≫ RelNerve.toPt (Δ[1] : SSet.{u}) = 𝟙 _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact SSetW.isWeakEquivalence_id _

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- Edges lift along Kan fibrations with a prescribed end. -/
theorem lift_edge {E S : SSet.{u}} (p : E ⟶ S) (hp : SSet.modelCategoryQuillen.J.rlp p) (k : Fin 2)
    (x : (Δ[0] : SSet.{u}) ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ S)
    (h : SSet.stdSimplex.δ k ≫ e = x ≫ p) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ E, SSet.stdSimplex.δ k ≫ e' = x ∧ e' ≫ p = e := by
  have : Fibration p := by rw [SSet.modelCategoryQuillen.fibration_iff]; exact hp
  have : Cofibration (SSet.stdSimplex.δ k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [SSet.modelCategoryQuillen.cofibration_iff]; infer_instance
  have : WeakEquivalence (SSet.stdSimplex.δ k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff]; exact δ_weak k
  have sq : CommSq x (SSet.stdSimplex.δ k) p e := ⟨h.symm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **A vertex whose component meets the image of a Kan fibration into a Kan complex lifts.** -/
theorem exists_vertex_lift {E S : SSet.{u}} [SSet.KanComplex S] (p : E ⟶ S)
    (hp : SSet.modelCategoryQuillen.J.rlp p) (x : E _⦋0⦌) (b : S _⦋0⦌)
    (h : SSet.π₀.mk (p.app _ x) = SSet.π₀.mk b) : ∃ y : E _⦋0⦌, p.app _ y = b := by
  obtain ⟨e⟩ := StableAdams.SectionedFibrationClassification.SimpComp.edge_of_π₀_eq h
  obtain ⟨e', h₁, h₂⟩ := lift_edge p hp 1 (SSet.yonedaEquiv.symm x)
    (SSet.yonedaEquiv.symm e.edge) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_comp])
  refine ⟨E.δ 0 (SSet.yonedaEquiv e'), ?_⟩
  have h₃ := congrArg (fun f ↦ S.δ 0 (SSet.yonedaEquiv f)) h₂
  simp only [Equiv.apply_symm_apply, e.tgt_eq] at h₃
  rw [← h₃, SSet.yonedaEquiv_comp]
  exact SSet.δ_naturality_apply p 0 _

end StableAdams.PLocalStableAdamsConjecture.EvenLift

namespace StableAdams.PLocalStableAdamsConjecture

open StableAdams.PLocalStableAdamsConjecture.EvenLift StableAdams.PicardGammaSpace StableAdams.EvenPicardSpectrum.Positive
open CategoryTheory.Limits MorphismProperty StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

variable {p : ℕ} [Fact p.Prime]

set_option backward.isDefEq.respectTransparency false in
/-- **A unit mark lies in the basepoint component of the Picard zero space.** -/
theorem unit_zero_component (uU : UnitMark p)
    (hU : InvertibleComponents.Unit
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) uU) :
    SSet.π₀.mk ((coreToZero p).app _ (unitCoreVertex uU)) =
      SSet.π₀.mk (OmegaSpectrumReplacement.pt0 ((PicardSpectrum.spectrum (StableAdams.EvenPicardSpectrum.presentation p)
        (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).E 0)) := by
  have e₁ : (coreToZero p).app _ (unitCoreVertex uU) =
      (CommaRect.incl (PicardSpectrum.coreProjection (StableAdams.EvenPicardSpectrum.presentation p)
          (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) (CoCart.pt 1) ≫
        (GammaNormalize.quotientMap (PicardGamma.diagram (PicardSpectrum.coreProjection
          (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)))).app
            (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) ≫
        PicardSpectrum.zeroUnit (StableAdams.EvenPicardSpectrum.presentation p)
          (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).app _ uU := by
    simp only [coreToZero, u₀, PicardSpectrum.invertibleCoreToZero, unitCoreVertex, coreVertex,
      PicardSpectrum.unitFibreToZero, PicardSpecial.fibreIncl, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply, Iso.inv_hom_id_app_apply]
    rfl
  rw [e₁, ← SSet.mapπ₀_mk, ← PicardSpectrumRankOne.actualComponents_apply,
    PicardSpectrumRankOne.unit_components _ _ uU hU, PicardSpectrumRankOne.spectralZero_basepoint]
  rfl

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory in
/-- `projectionZero` is a Kan fibration (level zero of the fibration `evenProjection`). -/
theorem projectionZero_rlp :
    SSet.modelCategoryQuillen.J.rlp (StableAdams.EvenPicardSpectrum.projectionZero p) := by
  have hb : fibrations StableDerivedMappingSpace.SpQ.{1}
      (ProperModelDerivedPullback.fibRepP stF (spQMap StableAdams.EvenPicardSpectrum.doubleSpectrum)) :=
    ProperModelDerivedPullback.fibration_fibRepP stF _
  have hp : fibrations StableDerivedMappingSpace.SpQ.{1} (StableAdams.EvenPicardSpectrum.evenProjection p) :=
    MorphismProperty.of_isPullback
      (CategoryTheory.IsPullback.of_hasPullback (spQMap (StableAdams.EvenPicardSpectrum.rankSpectrum p))
        (ProperModelDerivedPullback.fibRepP stF (spQMap StableAdams.EvenPicardSpectrum.doubleSpectrum))).flip hb
  exact levelFib_of_fib _ hp 0

/-- **The even-level marked edge at any unit mark, for any core loop `σ`.** -/
theorem unit_even_marked_edge (uU : UnitMark p)
    (hU : InvertibleComponents.Unit
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)) uU)
    (σ : (Core.LMap (unitCoreVertex uU) (unitCoreVertex uU)) _⦋0⦌) :
    ∃ (y : (targetZero p) _⦋0⦌)
      (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ (unitCoreVertex uU))
      (s : (Core.LMap y y) _⦋0⦌),
      vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
        edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex uU) σ) := by
  have : SSet.KanComplex (StableAdams.EvenPicardSpectrum.picardZero p) :=
    (OmegaSpectrumReplacement.isKanOmegaSpectrum_qSpectrum _).2 0
  have : SSet.KanComplex (targetZero p) := (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p).2 0
  obtain ⟨y, h⟩ := exists_vertex_lift (StableAdams.EvenPicardSpectrum.projectionZero p) projectionZero_rlp
    (OmegaSpectrumReplacement.pt0 (((StableAdams.EvenPicardSpectrum.evenPicard p : StableDerivedMappingSpace.SpQ.{1}) : Spectrum.{1}).E 0))
    ((coreToZero p).app _ (unitCoreVertex uU))
    (by rw [OmegaSpectrumReplacement.pt0_naturality, unit_zero_component uU hU])
  obtain ⟨s, hs⟩ := exists_edgeLoop_eq y ((StableAdams.EvenPicardSpectrum.projectionVertexEquiv p y).symm
    ((vertexCast h).symm (edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex uU) σ))))
  refine ⟨y, h, s, ?_⟩
  rw [← StableAdams.EvenPicardSpectrum.projectionVertexEquiv_positive_edge, hs, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

/-- **The even-level marked edge at the native unit mark `mayUnitVertex p`, for any core loop
`σ`.** -/
theorem mayUnitVertex_evenLift (p : ℕ) [Fact p.Prime]
    (σ : (Core.LMap (unitCoreVertex (mayUnitVertex p)) (unitCoreVertex (mayUnitVertex p))) _⦋0⦌) :
    ∃ (y : (targetZero p) _⦋0⦌)
      (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y =
        (coreToZero p).app _ (unitCoreVertex (mayUnitVertex p)))
      (s : (Core.LMap y y) _⦋0⦌),
      vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
        edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex (mayUnitVertex p)) σ) :=
  unit_even_marked_edge (mayUnitVertex p) (unit_mayUnitVertex p) σ

end StableAdams.PLocalStableAdamsConjecture
