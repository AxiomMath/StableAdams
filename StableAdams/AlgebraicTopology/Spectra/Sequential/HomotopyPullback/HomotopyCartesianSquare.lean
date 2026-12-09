module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationBaseChange
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesPullback
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

universe u

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

private theorem stable_model_weak {E F : SpQ.{u}} {f : E ⟶ F}
    (hf : weakEquivalences SpQ.{u} f) :
    Spectrum.IsStableWeakEquivalence (f : (E : Spectrum.{u}) ⟶ (F : Spectrum.{u})) :=
  (wQ_iff _).1 hf

private theorem stable_model_fib {E F : SpQ.{u}} {f : E ⟶ F}
    (hf : fibrations SpQ.{u} f) :
    Spectrum.IsLevelFibration (f : (E : Spectrum.{u}) ⟶ (F : Spectrum.{u})) :=
  fibQ_le_fibrations _ hf

private theorem stableWeak_underlyingIso {A B : SpQ.{u}} (i : A ≅ B) :
    Spectrum.IsStableWeakEquivalence (i.hom : (A : Spectrum.{u}) ⟶ (B : Spectrum.{u})) := by
  let e : (A : Spectrum.{u}) ≅ (B : Spectrum.{u}) :=
    { hom := i.hom
      inv := i.inv
      hom_inv_id := i.hom_inv_id
      inv_hom_id := i.inv_hom_id }
  exact @StablePushoutMayerVietoris.isStableWeak_of_isIso _ _ e.hom e.isIso_hom

private theorem levelFibration_comp {E F G : Spectrum.{u}} {f : E ⟶ F} {g : F ⟶ G}
    (hf : Spectrum.IsLevelFibration f) (hg : Spectrum.IsLevelFibration g) :
    Spectrum.IsLevelFibration (f ≫ g) := by
  intro n
  change SSet.modelCategoryQuillen.J.rlp (PtSSet.toSSet.map (f.f n ≫ g.f n))
  rw [Functor.map_comp]
  exact MorphismProperty.comp_mem _ _ _ (hf n) (hg n)

private theorem levelFibration_fst {E F G : Spectrum.{u}} (f : E ⟶ G) (g : F ⟶ G)
    (hg : Spectrum.IsLevelFibration g) : Spectrum.IsLevelFibration (pullback.fst f g) := by
  intro n
  have sq := (Spectrum.isPullback_level (IsPullback.of_hasPullback f g) n).map PtSSet.toSSet
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback sq.flip (hg n)

set_option maxHeartbeats 3200000 in
theorem isHomotopyCartesian_of_levelFactorization
    (F : FunctorialFactorizationData (trivialCofibrations SpQ.{u}) (fibrations SpQ.{u}))
    {A B D P Z : SpQ.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) (j : B ⟶ Z) (p : Z ⟶ D) (hjp : j ≫ p = b)
    (hj : Spectrum.IsStableWeakEquivalence (j : (B : Spectrum.{u}) ⟶ (Z : Spectrum.{u})))
    (hp : Spectrum.IsLevelFibration (p : (Z : Spectrum.{u}) ⟶ (D : Spectrum.{u})))
    (hc : Spectrum.IsStableWeakEquivalence
      (pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w]) :
        (P : Spectrum.{u}) ⟶ pullback a p)) :
    ProperModelDerivedPullback.IsHomotopyCartesian F a b pa pb w := by
  let Z' : SpQ.{u} := ProperModelDerivedPullback.fibRep (C := SpQ.{u}) F b
  let j' : B ⟶ Z' := ProperModelDerivedPullback.fibRepI (C := SpQ.{u}) F b
  let p' : Z' ⟶ D := ProperModelDerivedPullback.fibRepP (C := SpQ.{u}) F b
  have hjp' : j' ≫ p' = b := ProperModelDerivedPullback.fibRep_fac (C := SpQ.{u}) F b
  have hj' : Spectrum.IsStableWeakEquivalence
      (j' : (B : Spectrum.{u}) ⟶ (Z' : Spectrum.{u})) :=
    stable_model_weak (ProperModelDerivedPullback.trivialCofibration_fibRepI (C := SpQ.{u}) F b).2
  have hp' : Spectrum.IsLevelFibration
      (p' : (Z' : Spectrum.{u}) ⟶ (D : Spectrum.{u})) :=
    stable_model_fib (ProperModelDerivedPullback.fibration_fibRepP (C := SpQ.{u}) F b)
  let pair := pullback.lift j j' (hjp.trans hjp'.symm)
  let k := F.factorizationData pair
  let r := k.p ≫ pullback.fst p p'
  let s := k.p ≫ pullback.snd p p'
  let d := r ≫ p
  have hs : s ≫ p' = d := by
    simp only [s, d, r, Category.assoc, pullback.condition]
  have hkr : k.i ≫ r = j := by
    simp only [r, ← Category.assoc, k.fac, pair, pullback.lift_fst]
  have hks : k.i ≫ s = j' := by
    simp only [s, ← Category.assoc, k.fac, pair, pullback.lift_snd]
  have hk : Spectrum.IsStableWeakEquivalence
      (k.i : (B : Spectrum.{u}) ⟶ (k.Z : Spectrum.{u})) :=
    stable_model_weak k.hi.2
  have hr : Spectrum.IsStableWeakEquivalence (r : (k.Z : Spectrum.{u}) ⟶ (Z : Spectrum.{u})) := by
    exact Spectrum.IsStableWeakEquivalence.of_comp_right hk
      ((congrArg (fun f : B ⟶ Z => Spectrum.IsStableWeakEquivalence
        (f : (B : Spectrum.{u}) ⟶ (Z : Spectrum.{u}))) hkr).mpr hj)
  have hs' : Spectrum.IsStableWeakEquivalence
      (s : (k.Z : Spectrum.{u}) ⟶ (Z' : Spectrum.{u})) := by
    exact Spectrum.IsStableWeakEquivalence.of_comp_right hk
      ((congrArg (fun f : B ⟶ Z' => Spectrum.IsStableWeakEquivalence
        (f : (B : Spectrum.{u}) ⟶ (Z' : Spectrum.{u}))) hks).mpr hj')
  have hd : Spectrum.IsLevelFibration (d : (k.Z : Spectrum.{u}) ⟶ (D : Spectrum.{u})) :=
    levelFibration_comp (levelFibration_comp (stable_model_fib k.hp) (levelFibration_fst p p' hp')) hp
  let L := F.factorizationData a
  let m₀ := ProperModelDerivedPullback.bcMap r p d rfl a
  let m₁ := ProperModelDerivedPullback.bcMap s p' d hs a
  have hm₀ : Spectrum.IsStableWeakEquivalence m₀ :=
    stableWeak_bcMap_of_levelFibration hd hp r rfl hr a L.p L.i L.fac
      (stable_model_weak L.hi.2) (stable_model_fib L.hp)
  have hm₁ : Spectrum.IsStableWeakEquivalence m₁ :=
    stableWeak_bcMap_of_levelFibration hd hp' s hs hs' a L.p L.i L.fac
      (stable_model_weak L.hi.2) (stable_model_fib L.hp)
  have hkd : k.i ≫ d = b := by
    rw [show d = r ≫ p from rfl, ← Category.assoc, hkr, hjp]
  let cmpW := pullback.lift (pb ≫ k.i) pa (by rw [Category.assoc, hkd, w])
  let cmp₀ : P ⟶ pullback a p := pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w])
  let cmp₁ : P ⟶ ProperModelDerivedPullback.hPullback (C := SpQ.{u}) F a b :=
    ProperModelDerivedPullback.comparison (C := SpQ.{u}) F a b pa pb w
  have e₀ : cmpW ≫ m₀ = cmp₀ ≫ (pullbackSymmetry a p).hom := by
    apply pullback.hom_ext <;>
      simp only [m₀, cmpW, cmp₀, Category.assoc, ProperModelDerivedPullback.bcMap_fst, ProperModelDerivedPullback.bcMap_snd,
        ProperModelDerivedPullback.bcMap_fst_assoc, ProperModelDerivedPullback.bcMap_snd_assoc, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullback.lift_fst, pullback.lift_snd, hkr]
  have e₁ : cmpW ≫ m₁ = cmp₁ ≫ (pullbackSymmetry a p').hom := by
    apply pullback.hom_ext <;>
      simp only [m₁, cmpW, cmp₁, Category.assoc, ProperModelDerivedPullback.bcMap_fst, ProperModelDerivedPullback.bcMap_snd,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        pullback.lift_fst_assoc, pullback.lift_snd, hks, j'] <;>
      first
      | exact (ProperModelDerivedPullback.comparison_snd (C := SpQ.{u}) F a b pa pb w).symm
      | exact (ProperModelDerivedPullback.comparison_fst (C := SpQ.{u}) F a b pa pb w).symm
  have hW : Spectrum.IsStableWeakEquivalence cmpW :=
    Spectrum.IsStableWeakEquivalence.of_comp_left hm₀
      ((congrArg (fun f : P ⟶ pullback p a => Spectrum.IsStableWeakEquivalence
        (f : (P : Spectrum.{u}) ⟶ (pullback p a : Spectrum.{u}))) e₀).mpr
          (hc.comp (stableWeak_underlyingIso (pullbackSymmetry a p))))
  have hcomp : Spectrum.IsStableWeakEquivalence (cmp₁ ≫ (pullbackSymmetry a p').hom) :=
    (congrArg (fun f : P ⟶ pullback p' a => Spectrum.IsStableWeakEquivalence
      (f : (P : Spectrum.{u}) ⟶ (pullback p' a : Spectrum.{u}))) e₁).mp (hW.comp hm₁)
  change StablePushoutMayerVietoris.stableData.WQ cmp₁
  exact (StablePushoutMayerVietoris.wQ_iff _).2 (Spectrum.IsStableWeakEquivalence.of_comp_left
    (stableWeak_underlyingIso (pullbackSymmetry a p')) hcomp)

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
