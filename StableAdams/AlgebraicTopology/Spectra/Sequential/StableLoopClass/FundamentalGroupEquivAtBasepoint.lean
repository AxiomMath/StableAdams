module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupEquiv
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open scoped unitInterval Topology.Homotopy FundamentalGroupoid

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

private def transReflHomotopy {X : Type*} [TopologicalSpace X] (b : X) :
    (RelativeCategoryHammocks.LoopWeak.transR (Path.refl b)).Homotopy (ContinuousMap.id (Path b b)) where
  toFun s := (Path.Homotopy.transRefl s.2).eval s.1
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.1 ?_
    change Continuous fun q : (I × Path b b) × I =>
      q.1.2 ⟨σ (σ q.1.1) * q.2 + σ q.1.1 *
        Path.Homotopy.transReflReparamAux q.2, _⟩
    refine continuous_eval.comp (continuous_fst.snd.prodMk ?_)
    refine Continuous.subtype_mk ?_ _
    fun_prop
  map_zero_left p := Path.Homotopy.eval_zero (Path.Homotopy.transRefl p)
  map_one_left p := Path.Homotopy.eval_one (Path.Homotopy.transRefl p)

private theorem fundamentalGroup_map_homotopy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopy g) (x : X)
    (z : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x) (FundamentalGroup.map f x z) =
      FundamentalGroup.map g x z := by
  let α := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  let e : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk (g x) :=
    (Groupoid.isoEquivHom _ _).symm ⟦H.evalAt x⟧
  have h := α.naturality z.asHom
  change (FundamentalGroupoid.map f).map z.asHom ≫ e.hom =
    e.hom ≫ (FundamentalGroupoid.map g).map z.asHom at h
  ext
  change e.inv ≫ (FundamentalGroupoid.map f).map z.asHom ≫ e.hom =
    (FundamentalGroupoid.map g).map z.asHom
  exact (congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc _)

theorem rightTranslationPiOne_refl {X : Type*} [TopologicalSpace X] (b : X)
    (z : FundamentalGroup (Path b b) (Path.refl b)) :
    rightTranslationPiOne (Path.refl b) z = z := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath _
    (FundamentalGroup.map (RelativeCategoryHammocks.LoopWeak.transR (Path.refl b)) (Path.refl b) z) = z
  have h := fundamentalGroup_map_homotopy (transReflHomotopy b) (Path.refl b) z
  refine (congrArg (fun p =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map (RelativeCategoryHammocks.LoopWeak.transR (Path.refl b)) (Path.refl b) z))
    (?_)).trans (h.trans ?_)
  · ext s t
    rfl
  · obtain ⟨z⟩ := z
    change End.of ((FundamentalGroupoid.map (ContinuousMap.id (Path b b))).map z) = End.of z
    induction z using Quotient.inductionOn
    rfl


private theorem inverseTranslationAtRefl {X : Type*} [TopologicalSpace X] {b : X}
    (γ : Path b b) (hγ : γ = Path.refl b) (z : FundamentalGroup (Path b b) γ) :
    (rightTranslationPiOne γ).symm z =
      .of (Path.Homotopic.Quotient.cast z.asHom hγ.symm hγ.symm) := by
  subst γ
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact (rightTranslationPiOne_refl b _).symm.trans
    ((rightTranslationPiOne (Path.refl b)).apply_symm_apply z)

theorem stableFundamentalGroupAt_zero {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum)
    (z : FundamentalGroup (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
    stableFundamentalGroupAt hE (E.rb 0) (Additive.ofMul z) =
      stableFundamentalGroupZeroEquiv hE (Additive.ofMul z) := by
  let a := E.realAdjoint 0
  let ha := RelativeCategoryHammocks.realAdjoint_base E 0
  let e := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := SSet.toTop.obj (toSSet.obj (E.E 0))) (x := E.rb 0)
  let d := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := Path (E.rb 1) (E.rb 1)) (x := Path.refl (E.rb 1))
  let w := FundamentalGroup.map a (E.rb 0) z
  have h₁ : (rightTranslationPiOne (a (E.rb 0))).symm w =
      FundamentalGroup.mapOfEq a ha z :=
    (inverseTranslationAtRefl _ ha w).trans (FundamentalGroup.mapOfEq_apply a ha z).symm
  have h₂ (v : HomotopyGroup (Fin 1) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
      d (hgMap a ha v) = FundamentalGroup.mapOfEq a ha (e v) := by
    induction v using Quotient.inductionOn
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  have h₃ : d.symm (FundamentalGroup.mapOfEq a ha z) = hgMap a ha (e.symm z) := by
    apply d.injective
    exact (d.apply_symm_apply _).trans
      ((h₂ (e.symm z)).trans (congrArg (FundamentalGroup.mapOfEq a ha) (e.apply_symm_apply z))).symm
  change OmegaSpectrumReplacement.ιS 1 E 0 (loopShiftMulEquiv 0 (E.rb 1)
    (d.symm ((rightTranslationPiOne (a (E.rb 0))).symm w))) =
      OmegaSpectrumReplacement.ιS 1 E 0 (E.suspMap 0 1 (e.symm z))
  exact congrArg (OmegaSpectrumReplacement.ιS 1 E 0 ∘ loopShiftMulEquiv 0 (E.rb 1))
    ((congrArg d.symm h₁).trans h₃) |>.trans
    (congrArg (OmegaSpectrumReplacement.ιS 1 E 0) (congrFun (RelativeCategoryHammocks.suspMap_eq E 0 0) (e.symm z)).symm)

private abbrev changePoint {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

end StableAdams.PLocalStableAdamsConjecture
