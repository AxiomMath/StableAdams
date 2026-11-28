module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Cospan
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationLowDegrees
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity and low homotopy of the actual rank pullback `C = k ×ʰ_{H R} Hℤ`

For the actual cospan `a : k ⟶ H R`, `coefMap c : Hℤ ⟶ H R` in `SpQ`, with `k` connective and
`a_* : π₀ k → π₀ H R` bijective (the shape of `ku_{(p)} → Hℤ_{(p)}`), and for every additive `c`:

* **`rankPb_neg`**: `π_q C = 0` for `q < 0` — `C` is connective, proved from the actual fibre sequences (`pb_neg`) and not assumed for pullbacks of connective spectra;
* **`rankPb_zero`**: the second projection `C ⟶ Hℤ^f` is bijective on `π₀`, and `Hℤ ⟶ Hℤ^f` is a stable weak
  equivalence (**`fibRepI_coef_stable`**): `π₀ C ≅ π₀ Hℤ = ℤ` along the actual coefficient leg;
* for the actual componentwise-localized source and any strict square `e ≫ a = rankQ ≫ coefQ c`:
  **`rankPbCmp_snd`** (`rankPbCmp ≫ snd = rankQ ≫ j`), and **`rankPbCmp_le_zero`**: if `rankQ` is bijective on `π₀`
  (which holds for `𝒫_p`), the comparison `E ⟶ C` is bijective on `π_q` for every `q ≤ 0`.

The reduction to a fibration leg uses the chosen factorization `a = i ≫ p` (`legI`, `legP`) and the
induced map `legMap` of homotopy pullbacks, which is bijective on every `π_q` (`legMap_bij`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable {R : Type} [AddCommGroup R] (c : ℤ →+ R)

lemma bij_of_stable {E F : Spectrum.{0}} (f : E ⟶ F) (hf : IsStableWeakEquivalence f) (q : ℤ) :
    Function.Bijective (stableHomotopyGroupMap f q) :=
  (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective f).1 hf q

lemma stable_of_triv {E F : SpQ.{0}} (f : E ⟶ F) (hf : trivialCofibrations SpQ.{0} f) :
    IsStableWeakEquivalence (f : (E : Spectrum.{0}) ⟶ F) := by
  have : WeakEquivalence f := ((mem_trivialCofibrations_iff f).1 hf).2
  exact (weakEquivalence_iff_stable f).1 this

lemma levelFib_of_fib {E F : SpQ.{0}} (f : E ⟶ F) (hf : fibrations SpQ.{0} f) :
    IsLevelFibration (f : (E : Spectrum.{0}) ⟶ F) :=
  fibQ_le_fibrations f hf

/-- `Hℤ ⟶ Hℤ^f` is a stable weak equivalence. -/
theorem fibRepI_coef_stable :
    IsStableWeakEquivalence (fibRepI stF (coefQ c) : ((spQ HZ : SpQ.{0}) : Spectrum.{0}) ⟶ _) :=
  stable_of_triv _ (trivialCofibration_fibRepI stF _)

lemma sub_HR (R' : Type) [AddCommGroup R'] (q : ℤ) (hq : q ≠ 0) : Subsingleton ((HR R').stableHomotopyGroup q) :=
  sub_of_isZero (isZero_stableHomotopyGroup_HR R' q hq)

lemma sub_transport {E F : Spectrum.{0}} (f : E ⟶ F) {q : ℤ} (hf : Function.Bijective (stableHomotopyGroupMap f q))
    [Subsingleton (E.stableHomotopyGroup q)] : Subsingleton (F.stableHomotopyGroup q) :=
  ⟨fun x y => by
    obtain ⟨x, rfl⟩ := hf.2 x
    obtain ⟨y, rfl⟩ := hf.2 y
    rw [Subsingleton.elim x y]⟩

lemma sub_transport' {E F : Spectrum.{0}} (f : E ⟶ F) {q : ℤ} (hf : Function.Bijective (stableHomotopyGroupMap f q))
    [Subsingleton (F.stableHomotopyGroup q)] : Subsingleton (E.stableHomotopyGroup q) :=
  ⟨fun x y => hf.1 (Subsingleton.elim _ _)⟩

section Fib

variable {k : SpQ.{0}} (p : k ⟶ spQ (HR R)) (hp : fibrations SpQ.{0} p)
  (hk : ∀ q < 0, Subsingleton ((k : Spectrum.{0}).stableHomotopyGroup q))
  (hp0 : Function.Bijective (stableHomotopyGroupMap (p : (k : Spectrum.{0}) ⟶ HR R) 0))

lemma isPullback_rankPb : IsPullback (C := Spectrum.{0}) (pullback.fst p (fibRepP stF (coefQ c)))
    (pullback.snd p (fibRepP stF (coefQ c))) p (fibRepP stF (coefQ c)) :=
  IsPullback.of_hasPullback (C := SpQ.{0}) _ _

lemma sub_fibRep_coef (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (((fibRep stF (coefQ c) : SpQ.{0}) : Spectrum.{0}).stableHomotopyGroup q) := by
  have := sub_HR ℤ q hq
  exact sub_transport _ (bij_of_stable _ (fibRepI_coef_stable c) q)

include hp hk hp0

theorem rankPb_neg_fib (q : ℤ) (hq : q < 0) :
    Subsingleton (((rankPb c p : SpQ.{0}) : Spectrum.{0}).stableHomotopyGroup q) :=
  pb_neg (isPullback_rankPb c p) (levelFib_of_fib p hp) hk (sub_HR R) (sub_fibRep_coef c) hp0 q hq

theorem rankPb_zero_fib : Function.Bijective (stableHomotopyGroupMap
    (pullback.snd p (fibRepP stF (coefQ c)) : ((rankPb c p : SpQ.{0}) : Spectrum.{0}) ⟶ _) 0) :=
  pb_zero (isPullback_rankPb c p) (levelFib_of_fib p hp) hk (sub_HR R) (sub_fibRep_coef c) hp0

end Fib

section General

lemma comp_fun_eq {E F G : Spectrum.{0}} (f : E ⟶ F) (g : F ⟶ G) (h : E ⟶ G) (hh : f ≫ g = h) (q : ℤ) :
    ⇑(stableHomotopyGroupMap g q) ∘ ⇑(stableHomotopyGroupMap f q) = ⇑(stableHomotopyGroupMap h q) := by
  funext x
  rw [← hh, stableHomotopyGroupMap_comp]
  rfl

variable {k : SpQ.{0}} (a : k ⟶ spQ (HR R))
  (hk : ∀ q < 0, Subsingleton ((k : Spectrum.{0}).stableHomotopyGroup q))
  (ha0 : Function.Bijective (stableHomotopyGroupMap (a : (k : Spectrum.{0}) ⟶ HR R) 0))

lemma mapZ_homMk_id {B D : SpQ.{0}} (b : B ⟶ D) :
    stF.mapZ (CategoryTheory.Arrow.homMk (𝟙 B) (𝟙 D) (by simp) :
      CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b) = 𝟙 _ := by
  have : (CategoryTheory.Arrow.homMk (𝟙 B) (𝟙 D) (by simp) :
      CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b) = 𝟙 _ := by
    ext <;> rfl
  rw [this]
  exact stF.Z.map_id _

/-- The factored leg `a = i ≫ p`. -/
abbrev legI : k ⟶ (stF.factorizationData a).Z := (stF.factorizationData a).i
/-- The fibration leg. -/
abbrev legP : (stF.factorizationData a).Z ⟶ spQ (HR R) := (stF.factorizationData a).p

lemma legI_stable : IsStableWeakEquivalence (legI a : (k : Spectrum.{0}) ⟶ _) :=
  stable_of_triv _ (stF.factorizationData a).hi

include hk in
lemma legZ_neg (q : ℤ) (hq : q < 0) :
    Subsingleton ((((stF.factorizationData a).Z : SpQ.{0}) : Spectrum.{0}).stableHomotopyGroup q) := by
  have := hk q hq
  exact sub_transport _ (bij_of_stable _ (legI_stable a) q)

include ha0 in
lemma legP_zero : Function.Bijective
    (stableHomotopyGroupMap (legP a : (((stF.factorizationData a).Z : SpQ.{0}) : Spectrum.{0}) ⟶ HR R) 0) := by
  have hc := comp_fun_eq (legI a : (k : Spectrum.{0}) ⟶ _) (legP a : _ ⟶ HR R) (a : (k : Spectrum.{0}) ⟶ HR R)
    (stF.factorizationData a).fac 0
  rw [← hc] at ha0
  exact (Function.Bijective.of_comp_iff _ (bij_of_stable _ (legI_stable a) 0)).1 ha0

lemma legW : a ≫ 𝟙 _ = legI a ≫ legP a := by rw [Category.comp_id]; exact (stF.factorizationData a).fac.symm

/-- The map `rankPb c a ⟶ rankPb c p` induced by the trivial cofibration `i`. -/
abbrev legMap : rankPb c a ⟶ rankPb c (legP a) :=
  ProperModelDerivedPullback.hPullbackMap stF a (coefQ c) (legP a) (coefQ c) (legI a) (𝟙 _) (𝟙 _) (legW a)
    (by rw [Category.comp_id, Category.id_comp])

lemma legMap_bij (q : ℤ) : Function.Bijective (stableHomotopyGroupMap (legMap c a :
    ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) q) := by
  have : WeakEquivalence (legI a) := (weakEquivalence_iff_stable _).2 (legI_stable a)
  exact bij_of_stable _ ((weakEquivalence_iff_stable _).1
    (PuncturedCellRetraction.weakEquivalence_hPullbackMap stF _ _ _ _ _ _ _ _ _)) q

include hk ha0

/-- **The actual rank pullback is connective.** -/
theorem rankPb_neg (q : ℤ) (hq : q < 0) :
    Subsingleton (((rankPb c a : SpQ.{0}) : Spectrum.{0}).stableHomotopyGroup q) := by
  have := rankPb_neg_fib c (legP a) (stF.factorizationData a).hp (legZ_neg a hk) (legP_zero a ha0) q hq
  exact sub_transport' _ (legMap_bij c a q)

/-- **`π₀ C ≅ π₀ Hℤ^f` along the actual second projection.** -/
theorem rankPb_zero : Function.Bijective (stableHomotopyGroupMap
    (pullback.snd a (fibRepP stF (coefQ c)) : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) 0) := by
  have h1 := rankPb_zero_fib c (legP a) (stF.factorizationData a).hp (legZ_neg a hk) (legP_zero a ha0)
  have hs : legMap c a ≫ pullback.snd (legP a) (fibRepP stF (coefQ c)) =
      pullback.snd a (fibRepP stF (coefQ c)) := by
    rw [ProperModelDerivedPullback.hPullbackMap_snd, mapZ_homMk_id, Category.comp_id]
  have hc := comp_fun_eq (legMap c a : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _)
    (pullback.snd (legP a) (fibRepP stF (coefQ c)) : ((rankPb c (legP a) : SpQ.{0}) : Spectrum.{0}) ⟶ _)
    (pullback.snd a (fibRepP stF (coefQ c)) : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) hs 0
  rw [← hc]
  exact h1.comp (legMap_bij c a 0)

end General

section Source

variable {k : SpQ.{0}} (a : k ⟶ spQ (HR R)) {L : SSet.{0} ⥤ SSet.{0}} (e : spQ (kuLoc L) ⟶ k)
  (w : e ≫ a = rankQ L ≫ coefQ c)

theorem rankPbCmp_snd : rankPbCmp c a e w ≫ pullback.snd a (fibRepP stF (coefQ c)) =
    rankQ L ≫ fibRepI stF (coefQ c) :=
  comparison_snd _ _ _ _ _ _

lemma bij_of_subsingleton {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Subsingleton A] [Subsingleton B]
    (f : A →+ B) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

variable (hk : ∀ q < 0, Subsingleton ((k : Spectrum.{0}).stableHomotopyGroup q))
  (ha0 : Function.Bijective (stableHomotopyGroupMap (a : (k : Spectrum.{0}) ⟶ HR R) 0))

include hk ha0 in
/-- **The comparison `E ⟶ C` is bijective on `π_q` for every `q ≤ 0`** when the rank is bijective on `π₀`. -/
theorem rankPbCmp_le_zero (hE : Function.Bijective (stableHomotopyGroupMap (kuLocToHZ L) 0)) (q : ℤ) (hq : q ≤ 0) :
    Function.Bijective (stableHomotopyGroupMap (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _) q) := by
  rcases hq.lt_or_eq with hq | rfl
  · have := rankPb_neg c a hk ha0 q hq
    have := sub_of_isZero (isZero_stableHomotopyGroup_kuLoc L q hq)
    exact bij_of_subsingleton (stableHomotopyGroupMap _ q).hom
  · have hc1 := comp_fun_eq (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _)
      (pullback.snd a (fibRepP stF (coefQ c)) : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) _
      (rankPbCmp_snd c a e w) 0
    have hc2 := comp_fun_eq (kuLocToHZ L)
      (fibRepI stF (coefQ c) : ((spQ HZ : SpQ.{0}) : Spectrum.{0}) ⟶ _) _ rfl 0
    have h2 := (bij_of_stable _ (fibRepI_coef_stable c) 0).comp hE
    have h3 : Function.Bijective (⇑(stableHomotopyGroupMap (pullback.snd a (fibRepP stF (coefQ c)) :
        ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) 0) ∘
        ⇑(stableHomotopyGroupMap (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _) 0)) := by
      rw [hc1]; rw [hc2] at h2; exact h2
    exact (Function.Bijective.of_comp_iff' (rankPb_zero c a hk ha0) _).1 h3

end Source

end StableAdams.AlgebraicPermutativeCategories.RankLocal
