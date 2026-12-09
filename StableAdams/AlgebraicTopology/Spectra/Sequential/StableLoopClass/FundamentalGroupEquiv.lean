module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

private theorem fundamentalMap_bijective {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (a : X)
    (h : Function.Bijective (homotopyGroupMap (Fin 1) g a)) :
    Function.Bijective (FundamentalGroup.map g a) := by
  let e₁ := HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := a)
  let e₂ := HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := g a)
  have he : e₂ ∘ homotopyGroupMap (Fin 1) g a = FundamentalGroup.map g a ∘ e₁ := by
    funext z
    induction z using Quotient.inductionOn
    rfl
  have hb := e₂.bijective.comp h
  rw [he] at hb
  exact (Function.Bijective.of_comp_iff _ e₁.bijective).1 hb

private def reflTransPath {X : Type*} [TopologicalSpace X] {b : X} (γ : Path b b) :
    Path ((Path.refl b).trans γ) γ := by
  let H := Path.Homotopy.reflTrans γ
  refine ⟨⟨H.eval, ?_⟩, Path.Homotopy.eval_zero H, Path.Homotopy.eval_one H⟩
  exact Path.continuous_uncurry_iff.1 (H.continuous.comp continuous_id)

def rightTranslationPiOne {X : Type*} [TopologicalSpace X] {b : X} (γ : Path b b) :
    FundamentalGroup (Path b b) (Path.refl b) ≃* FundamentalGroup (Path b b) γ :=
  (MulEquiv.ofBijective (FundamentalGroup.map (RelativeCategoryHammocks.LoopWeak.transR γ) (Path.refl b))
    (fundamentalMap_bijective _ _
      ((RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_transR γ).2 0 (Path.refl b)))).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (reflTransPath γ))

def stableFundamentalGroupAt {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum)
    (x : SSet.toTop.obj (toSSet.obj (E.E 0))) :
    Additive (FundamentalGroup (SSet.toTop.obj (toSSet.obj (E.E 0))) x) ≃+
      E.stableHomotopyGroup 1 :=
  let e := MulEquiv.ofBijective (FundamentalGroup.map (E.realAdjoint 0) x)
    (fundamentalMap_bijective _ _ ((hE 0).2 0 x))
  let d := (e.trans (rightTranslationPiOne (E.realAdjoint 0 x)).symm).trans
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm
  (d.trans (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv 0 (E.rb 1))).toAdditive.trans
    (AddEquiv.ofBijective ((colimit.ι (E.stableDiagram 1) 0).hom)
      (OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum hE 1 0))

end StableAdams.PLocalStableAdamsConjecture
