module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationPositiveDegrees
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum.Positive

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

instance stableRightProper : ProperModelDerivedPullback.IsRightProper SpQ.{u} :=
  TwoSidedNerveBarComparison.QLocalModel.isRightProper stableData_A4 stableData_A5 stableData_A6

abbrev stF : FunctorialFactorizationData (trivialCofibrations SpQ.{u}) (fibrations SpQ.{u}) :=
  qLocFactTrivCof stableData stableData_A4 stableData_A5 stableData_A6

theorem weakEquivalence_iff_stable {E F : SpQ.{u}} (f : E ⟶ F) :
    WeakEquivalence f ↔ IsStableWeakEquivalence (f : (E : Spectrum.{u}) ⟶ F) :=
  (weakEquivalence_iff f).trans (wQ_iff f)

lemma bij_of_stable {E F : Spectrum.{u}} (f : E ⟶ F) (hf : IsStableWeakEquivalence f) (q : ℤ) :
    Function.Bijective (stableHomotopyGroupMap f q) :=
  (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective f).1 hf q

lemma stable_of_triv {E F : SpQ.{u}} (f : E ⟶ F) (hf : trivialCofibrations SpQ.{u} f) :
    IsStableWeakEquivalence (f : (E : Spectrum.{u}) ⟶ F) := by
  have : WeakEquivalence f := ((mem_trivialCofibrations_iff f).1 hf).2
  exact (weakEquivalence_iff_stable f).1 this

lemma levelFib_of_fib {E F : SpQ.{u}} (f : E ⟶ F) (hf : fibrations SpQ.{u} f) :
    IsLevelFibration (f : (E : Spectrum.{u}) ⟶ F) :=
  fibQ_le_fibrations f hf

lemma sub_transport {E F : Spectrum.{u}} (f : E ⟶ F) {q : ℤ} (hf : Function.Bijective (stableHomotopyGroupMap f q))
    [Subsingleton (E.stableHomotopyGroup q)] : Subsingleton (F.stableHomotopyGroup q) :=
  ⟨fun x y => by
    obtain ⟨x, rfl⟩ := hf.2 x
    obtain ⟨y, rfl⟩ := hf.2 y
    rw [Subsingleton.elim x y]⟩

lemma comp_fun_eq {E F G : Spectrum.{u}} (f : E ⟶ F) (g : F ⟶ G) (h : E ⟶ G) (hh : f ≫ g = h) (q : ℤ) :
    ⇑(stableHomotopyGroupMap g q) ∘ ⇑(stableHomotopyGroupMap f q) = ⇑(stableHomotopyGroupMap h q) := by
  funext x
  rw [← hh, stableHomotopyGroupMap_comp]
  rfl

variable {X Y D : SpQ.{u}} (a : X ⟶ D) (b : Y ⟶ D)

abbrev homotopyPullback : SpQ.{u} := hPullback stF a b
abbrev homotopyPullbackFst : homotopyPullback a b ⟶ X := pullback.fst _ _

lemma isPullback_homotopyPullback : IsPullback (C := Spectrum.{u})
    (pullback.fst a (fibRepP stF b)) (pullback.snd a (fibRepP stF b)) a (fibRepP stF b) :=
  IsPullback.of_hasPullback (C := SpQ.{u}) _ _

lemma fibRepI_stable : IsStableWeakEquivalence (fibRepI stF b : (Y : Spectrum.{u}) ⟶ _) :=
  stable_of_triv _ (trivialCofibration_fibRepI stF _)

abbrev legI : X ⟶ (stF.factorizationData a).Z := (stF.factorizationData a).i
abbrev legP : (stF.factorizationData a).Z ⟶ D := (stF.factorizationData a).p

lemma legI_stable : IsStableWeakEquivalence (legI a : (X : Spectrum.{u}) ⟶ _) :=
  stable_of_triv _ (stF.factorizationData a).hi

lemma legW : a ≫ 𝟙 _ = legI a ≫ legP a := by
  rw [Category.comp_id]
  exact (stF.factorizationData a).fac.symm

abbrev legMap : homotopyPullback a b ⟶ homotopyPullback (legP a) b :=
  ProperModelDerivedPullback.hPullbackMap stF a b (legP a) b (legI a) (𝟙 _) (𝟙 _) (legW a)
    (by rw [Category.comp_id, Category.id_comp])

lemma legMap_bij (q : ℤ) : Function.Bijective (stableHomotopyGroupMap
    (legMap a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _) q) := by
  have : WeakEquivalence (legI a) := (weakEquivalence_iff_stable _).2 (legI_stable a)
  exact bij_of_stable _ ((weakEquivalence_iff_stable _).1
    (PuncturedCellRetraction.weakEquivalence_hPullbackMap stF _ _ _ _ _ _ _ _ _)) q

variable (hD : ∀ q ≠ 0, Subsingleton ((D : Spectrum.{u}).stableHomotopyGroup q))
  (hY : ∀ q ≠ 0, Subsingleton ((Y : Spectrum.{u}).stableHomotopyGroup q))

include hY in
lemma sub_fibRep (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (((fibRep stF b : SpQ.{u}) : Spectrum.{u}).stableHomotopyGroup q) := by
  have := hY q hq
  exact sub_transport _ (bij_of_stable _ (fibRepI_stable b) q)

include hD hY

theorem homotopyPullbackFst_pos_fib (ha : fibrations SpQ.{u} a) (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (stableHomotopyGroupMap
      (homotopyPullbackFst a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _) q) :=
  pb_pos (isPullback_homotopyPullback a b) (levelFib_of_fib a ha) hD (sub_fibRep b hY) q hq

theorem homotopyPullbackFst_pos (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (stableHomotopyGroupMap
      (homotopyPullbackFst a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _) q) := by
  have h1 := homotopyPullbackFst_pos_fib (legP a) b hD hY (stF.factorizationData a).hp q hq
  have hs : legMap a b ≫ homotopyPullbackFst (legP a) b = homotopyPullbackFst a b ≫ legI a :=
    ProperModelDerivedPullback.hPullbackMap_fst _ _ _ _ _ _ _ _ _ _
  have hc1 := comp_fun_eq (legMap a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _)
    (homotopyPullbackFst (legP a) b : ((homotopyPullback (legP a) b : SpQ.{u}) : Spectrum.{u}) ⟶ _) _ hs q
  have hc2 := comp_fun_eq (homotopyPullbackFst a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _)
    (legI a : (X : Spectrum.{u}) ⟶ _) _ rfl q
  have h2 := h1.comp (legMap_bij a b q)
  rw [hc1] at h2
  have h3 : Function.Bijective (⇑(stableHomotopyGroupMap (legI a : (X : Spectrum.{u}) ⟶ _) q) ∘
      ⇑(stableHomotopyGroupMap (homotopyPullbackFst a b : ((homotopyPullback a b : SpQ.{u}) : Spectrum.{u}) ⟶ _) q)) := by
    rw [hc2]
    exact h2
  exact (Function.Bijective.of_comp_iff' (bij_of_stable _ (legI_stable a) q) _).1 h3

end StableAdams.EvenPicardSpectrum.Positive
