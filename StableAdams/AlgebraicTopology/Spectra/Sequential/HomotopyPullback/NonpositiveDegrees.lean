module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.PositiveDegrees
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationLowDegrees
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.FiberExactSequence
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationPositiveDegrees
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
open StableAdams.AlgebraicPermutativeCategories.RankLocal (exact_eq_zero_of_surjective exact_injective_of_subsingleton
  exact_subsingleton)

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum.Positive

private theorem fib_vanishes_le_zero' {G X D : Spectrum.{u}} (a : X ⟶ D)
    (ha : IsLevelFibration a) (i : G ⟶ X) (hG : IsPullback i (toZero G) a (fromZero D))
    (hX : ∀ q < 0, Subsingleton (X.stableHomotopyGroup q))
    (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q))
    (ha0 : Function.Bijective (stableHomotopyGroupMap a 0)) (q : ℤ) (hq : q ≤ 1) :
    Subsingleton (G.stableHomotopyGroup (q - 1)) := by
  refine exact_subsingleton (fib_exact₃ a ha i hG q) (fun y => ?_) (fun x => ?_)
  · by_cases hd : q = 0
    · subst q
      exact exact_eq_zero_of_surjective (fib_exact₂ a ha i hG 0) ha0.2 y
    · have := hD q hd
      rw [Subsingleton.elim y 0, map_zero]
  · rcases hq.lt_or_eq with hq | rfl
    · have := hX (q - 1) (by omega)
      exact Subsingleton.elim _ _
    · have hinj : Function.Injective (stableHomotopyGroupMap a (1 - 1)) := by
        rw [sub_self]
        exact ha0.1
      apply hinj
      rw [map_zero]
      exact (fib_exact₁ a ha i hG (1 - 1) _).2 ⟨x, rfl⟩

private theorem fib_vanishes_le_zero {G X D : Spectrum.{u}} (a : X ⟶ D)
    (ha : IsLevelFibration a) (i : G ⟶ X) (hG : IsPullback i (toZero G) a (fromZero D))
    (hX : ∀ q < 0, Subsingleton (X.stableHomotopyGroup q))
    (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q))
    (ha0 : Function.Bijective (stableHomotopyGroupMap a 0)) (q : ℤ) (hq : q ≤ 0) :
    Subsingleton (G.stableHomotopyGroup q) := by
  have h := fib_vanishes_le_zero' a ha i hG hX hD ha0 (q + 1) (by omega)
  rwa [add_sub_cancel_right] at h

private theorem pb_low {P X Y D : Spectrum.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {a : X ⟶ D} {b : Y ⟶ D} (hpb : IsPullback fst snd a b) (ha : IsLevelFibration a)
    (hX : ∀ q < 0, Subsingleton (X.stableHomotopyGroup q))
    (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q))
    (ha0 : Function.Bijective (stableHomotopyGroupMap a 0)) (q : ℤ) (hq : q ≤ 0) :
    Function.Bijective (stableHomotopyGroupMap snd q) := by
  obtain ⟨G, i, hG⟩ := exists_fibre a
  have hj := fibSnd_isPullback hpb hG
  have hsnd := isLevelFibration_of_isPullback hpb ha
  have := fib_vanishes_le_zero a ha i hG hX hD ha0 q hq
  have := fib_vanishes_le_zero a ha i hG hX hD ha0 (q - 1) (by omega)
  exact ⟨exact_injective_of_subsingleton (g := (stableHomotopyGroupMap snd q).hom)
      (fib_exact₁ snd hsnd _ hj q) (fun x => by rw [Subsingleton.elim x 0, map_zero]),
    fun y => (fib_exact₂ snd hsnd _ hj q y).1 (Subsingleton.elim _ _)⟩

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable {X Y D : SpQ.{u}} (a : X ⟶ D) (b : Y ⟶ D)

abbrev homotopyPullbackSnd : homotopyPullback a b ⟶ fibRep stF b :=
  pullback.snd a (fibRepP stF b)

theorem homotopyPullbackSnd_low
    (hX : ∀ q < 0, Subsingleton ((X : Spectrum.{u}).stableHomotopyGroup q))
    (hD : ∀ q ≠ 0, Subsingleton ((D : Spectrum.{u}).stableHomotopyGroup q))
    (ha0 : Function.Bijective (stableHomotopyGroupMap (a : (X : Spectrum.{u}) ⟶ D) 0))
    (q : ℤ) (hq : q ≤ 0) :
    Function.Bijective (stableHomotopyGroupMap (homotopyPullbackSnd a b :
      ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _) q) := by
  let X' := (stF.factorizationData a).Z
  have hi (r : ℤ) := bij_of_stable _ (legI_stable a) r
  have hX' (r : ℤ) (hr : r < 0) : Subsingleton ((X' : Spectrum.{u}).stableHomotopyGroup r) := by
    have := hX r hr
    exact sub_transport _ (hi r)
  have ha' := (stF.factorizationData a).hp
  have hcomp := comp_fun_eq (legI a : (X : Spectrum.{u}) ⟶ _) (legP a :
    (X' : Spectrum.{u}) ⟶ _) (a : (X : Spectrum.{u}) ⟶ _) (stF.factorizationData a).fac 0
  have ha'0 := (Function.Bijective.of_comp_iff _ (hi 0)).1 (hcomp.symm ▸ ha0)
  have hb := pb_low (isPullback_homotopyPullback (legP a) b)
    (levelFib_of_fib (legP a) ha') hX' hD ha'0 q hq
  have hs : legMap a b ≫ homotopyPullbackSnd (legP a) b = homotopyPullbackSnd a b := by
    rw [homotopyPullbackSnd, ProperModelDerivedPullback.hPullbackMap_snd]
    rw [show Arrow.homMk (𝟙 Y) (𝟙 D) _ = 𝟙 (Arrow.mk b) from by ext <;> rfl,
      stF.mapZ_id, Category.comp_id]
  have he := comp_fun_eq (legMap a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _)
    (homotopyPullbackSnd (legP a) b : ((homotopyPullback (legP a) b : SpQ.{u}) : Spectrum.{u}) ⟶ _)
    (homotopyPullbackSnd a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _) hs q
  rw [← he]
  exact hb.comp (legMap_bij a b q)

end StableAdams.EvenPicardSpectrum.Positive
