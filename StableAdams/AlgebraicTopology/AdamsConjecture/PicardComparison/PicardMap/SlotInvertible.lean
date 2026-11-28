module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Basic
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.RelativeCoreLift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PairingWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem pic_transfer (p : ℕ) {A B : CofSp}
    (e : (WCW (WJp p)).Q.obj A ≅ (WCW (WJp p)).Q.obj B)
    (hA : IsPicSpectrum p A) : IsPicSpectrum p B := by
  rw [IsPicSpectrum, ← isInvertible_sing1_iff] at hA ⊢
  exact core_saturated p _ _ ((vtx_eqRel_iff_spectra p _ _).2
    ⟨sing1_iso p A ≪≫ e ≪≫ (sing1_iso p B).symm⟩) hA

private theorem pic_of_weak (p : ℕ) {A B : CofSp} (f : A ⟶ B)
    (hf : WCW (WJp p) f) (hB : IsPicSpectrum p B) : IsPicSpectrum p A := by
  letI := Localization.inverts (WCW (WJp p)).Q (WCW (WJp p)) f hf
  exact pic_transfer p (asIso ((WCW (WJp p)).Q.map f)).symm hB

theorem nativePositivePower_isPic (p : ℕ) (Y : PtSSet.{0})
    (hY : IsPicSpectrum p (asCofSpectrum (maySingularPower Y 1))) (k : ℕ) :
    IsPicSpectrum p (asCofSpectrum (maySingularPower Y (k + 1))) := by
  induction k with
  | zero => exact hY
  | succ k ih =>
    let A := maySingularPower Y 1
    let B := maySingularPower Y (k + 1)
    let f : asCofSpectrum A ⊗ asCofSpectrum B ⟶
        asCofSpectrum (maySingularPower Y (1 + (k + 1))) :=
      (asCofSpectrumSmash A B).hom ≫ asCofSpectrumMap (maySingularPowerMul Y 1 (k + 1))
    have hf : WCW (WJp p) f :=
      (WCW (WJp p)).comp_mem _ _ (WCW_iso _ _ (Iso.isIso_hom _))
        (asCofSpectrumMap_WCW p _ (maySingularTensor_weak Y 0 k))
    letI := Localization.inverts (WCW (WJp p)).Q (WCW (WJp p)) f hf
    have h := pic_transfer p (asIso ((WCW (WJp p)).Q.map f))
      (isPic_tensor p ⟨asCofSpectrum A, hY⟩ ⟨asCofSpectrum B, ih⟩)
    simpa only [Nat.add_comm 1 (k + 1)] using h

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem powerSlotSpectrum_isPic (p q : ℕ)
    (hX : IsPicSpectrum p (asCofSpectrum (PtTop.sing (commonRealPointed X 0)))) (k : ℕ) :
    IsPicSpectrum p (powerSlotSpectrum X q k) := by
  cases k with
  | zero => exact isPic_unit p
  | succ k =>
    let Y := smallPointed X
    let v : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const _ _ 0
    exact pic_of_weak p (asCofSpectrumMap (cotensorAtVertex v (maySingularPower Y (k + 1))))
      (asCofSpectrumMap_WCW p _ (nativeCotensorAtVertex_weak Y _ v))
      (nativePositivePower_isPic p Y hX k)

private theorem orderedSlots_isPic (p : ℕ) {ι : Type} (A : ι → CofSp)
    (hA : ∀ i, IsPicSpectrum p (A i)) (l : List ι) :
    IsPicSpectrum p (tensorFam A l) := by
  induction l with
  | nil => exact isPic_unit p
  | cons i l ih => exact isPic_tensor p ⟨A i, hA i⟩ ⟨tensorFam A l, ih⟩

theorem localizedFamily_vertexPredicate (p n : ℕ) (A : SObj CofSp n)
    (hA : ∀ i : Fin A.k, IsPicSpectrum p (A.X i)) :
    vertexPredicate (pres p) (pres_monoidal p)
      (coreV (pres p) (pres_monoidal p) n (fv n (lvn p n A))).val := by
  let hm := pres_monoidal p
  let P := InvertiblePresentation.coreProjection (pres p)
  let hP := InvertiblePresentation.core_left (pres p) hm
  let hM := InvertiblePresentation.core_monoidal (pres p) hm
  let x := coreV (pres p) hm n (fv n (lvn p n A))
  refine ⟨n, x, rfl, ?_⟩
  letI := InvertibleComponents.componentMonoid P hP hM
  intro i
  let f := FinPt.proj n i
  let a := InvertibleComponents.baseMap f
  let B := (pushA a).obj A
  have hproj := InvertibleComponents.lifted_component P hP f x _
    (lifted_fv hm f (lvn p n A))
  rw [map_lvn] at hproj
  have hact : InvertibleComponents.act P hP f (π₀.mk x) =
      π₀.mk (coreV (pres p) hm 1 (fv 1 (lvn p 1 B))) := hproj
  change IsUnit (InvertibleComponents.act P hP f (π₀.mk x))
  rw [hact, coreV_one]
  change IsInvertible p (vtx p B)
  apply (isInvertible_vtx_iff_smash p B).2
  exact orderedSlots_isPic p A.X hA _

end StableAdams.EvenPicardSpectrum.MayRectification
