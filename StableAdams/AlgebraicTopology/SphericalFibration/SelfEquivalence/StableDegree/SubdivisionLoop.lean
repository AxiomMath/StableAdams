module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.LocalizedCotensorEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SelfMapOfRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.CotensorEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.OperatorVertexEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

local notation "v₀" => SimplexCategory.δ (n := 0) 1
local notation "v₁" => SimplexCategory.δ (n := 0) 0

abbrev nativePositiveInitial (n : ℕ) :=
  maySingularPowerOperatorOfSimplex X v₀ [n + 1] (ContinuousMap.const (simplexParameter 1) 1)

abbrev nativePositiveTerminal {n : ℕ} (a : SM X (n + 1)) :=
  maySingularPowerOperatorOfSimplex X v₁ [n + 1] (ContinuousMap.const (simplexParameter 1) a)

abbrev nativePositiveEvaluation (n : ℕ) :=
  asCofSpectrumMap (cotensorAtVertex (𝟙 ⦋0⦌) (PtTop.sing (commonRealPointed X n)))

abbrev nativePositiveSuspendedLabel {n : ℕ} (a : SM X (n + 1)) :=
  asCofSpectrumMap (PtTop.singMap (nativeConstantLabelAtPoint X a))

theorem nativePositiveInitial_Q_isIso (p n : ℕ) :
    IsIso ((nativeQLoc p).map (nativePositiveInitial X n)) :=
  Localization.inverts (nativeQLoc p) (WCW (WJp p)) _
    (maySingularPowerOperatorOfSimplex_WCW X p v₀ [n + 1] (ContinuousMap.const (simplexParameter 1) 1))

theorem nativePositiveEvaluation_Q_isIso (p n : ℕ) :
    IsIso ((nativeQLoc p).map (nativePositiveEvaluation X n)) :=
  nativeCofibrantCotensorIso p (smallPointed X) (n + 1) 0 (𝟙 ⦋0⦌)

private theorem nativeConstantLabelAtPoint_identity (n : ℕ) :
    nativeConstantLabelAtPoint X (n := n) 1 = 𝟙 (commonRealPointed X n) := by
  apply PtTop.hom_ext
  apply ContinuousMap.ext
  intro x
  rw [nativeConstantLabelAtPoint_read, sv_one]
  exact (smallPowerTensorHomeo X n).apply_symm_apply x

private theorem asCofSpectrumMap_comp' {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g := by
  unfold asCofSpectrumMap
  rw [Functor.map_comp, Functor.map_comp]

private theorem nativePositiveInitial_eval (n : ℕ) :
    let A := PtTop.sing (commonRealPointed X n)
    let k := (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom
    nativePositiveInitial X n ≫ nativePositiveEvaluation X n =
      k ≫ asCofSpectrumMap (cotensorAtVertex v₀ A) := by
  intro A k
  have h := nativeCofibrantOperator_edge_vertex X (n := n) 1 v₀
  change nativePositiveInitial X n ≫ nativePositiveEvaluation X n =
    k ≫ asCofSpectrumMap (cotensorAtVertex v₀ A ≫
      PtTop.singFunctor.map (nativeConstantLabelAtPoint X (n := n) 1)) at h
  rw [nativeConstantLabelAtPoint_identity, PtTop.singFunctor.map_id] at h
  exact h.trans (congrArg
    (fun f : ptCotensor (Δ[1] : SSet.{0}) A ⟶ A ↦ k ≫ asCofSpectrumMap f)
    (Category.comp_id (cotensorAtVertex v₀ A)))

private theorem nativePositiveTerminal_eval {n : ℕ} (a : SM X (n + 1)) :
    let A := PtTop.sing (commonRealPointed X n)
    let k := (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom
    nativePositiveTerminal X a ≫ nativePositiveEvaluation X n =
      k ≫ asCofSpectrumMap (cotensorAtVertex v₁ A) ≫ nativePositiveSuspendedLabel X a := by
  intro A k
  let ev := cotensorAtVertex v₁ A
  let f := PtTop.singMap (nativeConstantLabelAtPoint X a)
  exact (nativeCofibrantOperator_edge_vertex X a v₁).trans
    (congrArg (k ≫ ·) (asCofSpectrumMap_comp' ev f))

/-- The localized two-edge subdivision loop of a constant label in
positive rank is the suspension spectrum of the label, conjugated by
the actual zero-cotensor evaluation. -/
theorem nativePositiveSubdivisionClass (p : ℕ) {n : ℕ} (a : SM X (n + 1)) :
    letI := nativePositiveInitial_Q_isIso X p n
    letI := nativePositiveEvaluation_Q_isIso X p n
    inv ((nativeQLoc p).map (nativePositiveInitial X n)) ≫ (nativeQLoc p).map (nativePositiveTerminal X a) =
      (nativeQLoc p).map (nativePositiveEvaluation X n) ≫
        (nativeQLoc p).map (nativePositiveSuspendedLabel X a) ≫
          inv ((nativeQLoc p).map (nativePositiveEvaluation X n)) := by
  let A := PtTop.sing (commonRealPointed X n)
  let k := (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom
  have hV : IsIso ((nativeQLoc p).map (asCofSpectrumMap (cotensorAtVertex v₀ A))) :=
    nativeCofibrantCotensorIso p (smallPointed X) (n + 1) 1 v₀
  exact @cofibrantCotensorTrack_class _ _ (nativeQLoc p) A v₀ v₁ hV _ _
    (nativePositiveInitial X n) (nativePositiveTerminal X a) (nativePositiveEvaluation X n)
    k (nativePositiveSuspendedLabel X a) (nativePositiveInitial_Q_isIso X p n)
    (nativePositiveEvaluation_Q_isIso X p n) (nativePositiveInitial_eval X n)
    (nativePositiveTerminal_eval X a)

end StableAdams.EvenPicardSpectrum.MayRectification
