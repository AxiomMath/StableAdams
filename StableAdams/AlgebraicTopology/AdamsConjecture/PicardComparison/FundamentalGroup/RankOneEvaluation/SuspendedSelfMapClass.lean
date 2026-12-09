module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.CotensorEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.OperatorVertexEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.PLocalPicardGroup.InvertibleSpectra

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

local notation "v₀" => SimplexCategory.δ (n := 0) 1
local notation "v₁" => SimplexCategory.δ (n := 0) 0

private theorem nativeRankOneInitial_post_eval :
    let A := nativeRankOneSingular X
    let k := (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom
    nativeRankOneInitial X ≫ nativeRankOneEvaluation X =
      k ≫ asCofSpectrumMap (cotensorAtVertex v₀ A) := by
  intro A k
  have h := nativeCofibrantOperator_edge_vertex X (n := 0) 1 v₀
  have hL : nativeConstantLabelAtPoint X (n := 0) 1 = 𝟙 (commonRealPointed X 0) := by
    apply PtTop.hom_ext
    apply ContinuousMap.ext
    intro x
    rw [nativeConstantLabelAtPoint_read, sv_one]
    exact (smallPowerTensorHomeo X 0).apply_symm_apply x
  change nativeRankOneInitial X ≫ nativeRankOneEvaluation X =
    k ≫ asCofSpectrumMap (cotensorAtVertex v₀ A ≫ PtTop.singFunctor.map _) at h
  rw [hL, PtTop.singFunctor.map_id] at h
  exact h.trans (congrArg
    (fun f : ptCotensor (Δ[1] : SSet.{0}) A ⟶ A ↦ k ≫ asCofSpectrumMap f)
    (Category.comp_id (cotensorAtVertex v₀ A)))

private theorem nativeRankOneTerminal_post_eval (a : SM X 1) :
    let A := nativeRankOneSingular X
    let k := (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom
    nativeRankOneTerminal X a ≫ nativeRankOneEvaluation X =
      k ≫ asCofSpectrumMap (cotensorAtVertex v₁ A) ≫ nativeRankOneSuspendedLabel X a := by
  intro A k
  refine (nativeCofibrantOperator_edge_vertex X (n := 0) a v₁).trans (congrArg (k ≫ ·) ?_)
  unfold nativeRankOneSuspendedLabel asCofSpectrumMap
  rw [Functor.map_comp, Functor.map_comp]

theorem nativeRankOneEvaluation_HP_isIso (p : ℕ) :
    IsIso ((obPF p).map (nativeRankOneEvaluation X)) :=
  obPF_inverts p _ (asCofSpectrumMap_WCW p _
    (nativeCotensorAtVertex_weak (smallPointed X) 1 (𝟙 ⦋0⦌)))

theorem nativeRankOneFoldedCutClass (p : ℕ) (D : CofSp) (a : SM X 1)
    [h₀ : IsIso (obP p D ◁ (obPF p).map (nativeRankOneInitial X))]
    [he : IsIso (obP p D ◁ (obPF p).map (nativeRankOneEvaluation X))] :
    inv (obP p D ◁ (obPF p).map (nativeRankOneInitial X)) ≫
      (obP p D ◁ (obPF p).map (nativeRankOneTerminal X a)) =
        (obP p D ◁ (obPF p).map (nativeRankOneEvaluation X)) ≫
        (obP p D ◁ (obPF p).map (nativeRankOneSuspendedLabel X a)) ≫
        inv (obP p D ◁ (obPF p).map (nativeRankOneEvaluation X)) := by
  let A := nativeRankOneSingular X
  let k := (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom
  let F := obPF p ⋙ tensorLeft (obP p D)
  have hv' : IsIso ((obPF p).map (asCofSpectrumMap (cotensorAtVertex v₀ A))) :=
    obPF_inverts p _ (asCofSpectrumMap_WCW p _ (nativeCotensorAtVertex_weak (smallPointed X) 1 v₀))
  letI := hv'
  have hv : IsIso (F.map (asCofSpectrumMap (cotensorAtVertex v₀ A))) :=
    Functor.map_isIso (tensorLeft (obP p D)) _
  exact @cofibrantCotensorTrack_class _ _ F A v₀ v₁ hv _ _
    (nativeRankOneInitial X) (nativeRankOneTerminal X a) (nativeRankOneEvaluation X)
    k (nativeRankOneSuspendedLabel X a) h₀ he (nativeRankOneInitial_post_eval X)
    (nativeRankOneTerminal_post_eval X a)

end StableAdams.EvenPicardSpectrum.MayRectification
