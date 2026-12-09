module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Cospan
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.FiberExactSequenceUniverseZero
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationLowDegrees
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Connectivity
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive homotopy of the actual rank pullback

Generic, from the fibre sequence (`fib_exact₁`, `fib_exact₃`).

* **`fibIncl_bij`**: the strict fibre inclusion of a level fibration is bijective on `π_q` when the base has
  `π_q = π_{q+1} = 0`;
* **`pb_pos`**: for a strict pullback `P = X ×_D Y` along a level fibration with `π_q D = π_q Y = 0` (`q ≠ 0`),
  `P ⟶ X` is bijective on every `π_q`, `q ≥ 1`;
* **`rankPb_pos`**: the actual rank pullback `C = k ×ʰ_{H R} Hℤ` has `π_q C ≅ π_q k` along the first projection for
  every `q ≥ 1` (no hypothesis on `k` or `a`); **`rankPbCmp_pos_iff`**: in degrees `q ≥ 1` the comparison
  `E ⟶ C` is bijective iff `e : E ⟶ k` is.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

section Generic

variable {F E B : Spectrum.{0}} (p : E ⟶ B) (hp : IsLevelFibration p) (i : F ⟶ E)
  (hpb : IsPullback i (toZero F) p (fromZero B))

include hp hpb in
/-- **The fibre inclusion is bijective on `π_q` when the base vanishes in degrees `q`, `q + 1`.** -/
theorem fibIncl_bij (q : ℤ) (h0 : Subsingleton (B.stableHomotopyGroup q))
    (h1 : Subsingleton (B.stableHomotopyGroup (q + 1))) : Function.Bijective (stableHomotopyGroupMap i q) := by
  constructor
  · have ex3 := fib_exact₃ p hp i hpb (q + 1)
    have h : Function.Injective (stableHomotopyGroupMap i (q + 1 - 1)) :=
      exact_injective_of_subsingleton (g := (stableHomotopyGroupMap i (q + 1 - 1)).hom) ex3
        (fun y => by rw [Subsingleton.elim y 0, map_zero])
    rwa [add_sub_cancel_right] at h
  · exact exact_surjective_of_subsingleton (fib_exact₁ p hp i hpb q)

end Generic

section Pullback

variable {P X Y D : Spectrum.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ D} {b : Y ⟶ D}
  (hpb : IsPullback fst snd a b) (ha : IsLevelFibration a)
  (hD : ∀ q ≠ 0, Subsingleton (D.stableHomotopyGroup q)) (hY : ∀ q ≠ 0, Subsingleton (Y.stableHomotopyGroup q))

include hpb ha hD hY in
/-- **`P ⟶ X` is bijective on `π_q` for every `q ≥ 1`.** -/
theorem pb_pos (q : ℤ) (hq : 1 ≤ q) : Function.Bijective (stableHomotopyGroupMap fst q) := by
  obtain ⟨G, i, hG⟩ := exists_fibre a
  have hj := fibSnd_isPullback hpb hG
  have hsnd := isLevelFibration_of_isPullback hpb ha
  have hi := fibIncl_bij a ha i hG q (hD q (by omega)) (hD (q + 1) (by omega))
  have hjb := fibIncl_bij snd hsnd _ hj q (hY q (by omega)) (hY (q + 1) (by omega))
  have hc : ⇑(stableHomotopyGroupMap fst q) ∘ ⇑(stableHomotopyGroupMap (fibSnd hpb hG) q) = ⇑(stableHomotopyGroupMap i q) := by
    funext x
    rw [Function.comp_apply, ← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp, fibSnd_fst]
  rw [← hc] at hi
  exact (Function.Bijective.of_comp_iff _ hjb).1 hi

end Pullback

variable {R : Type} [AddCommGroup R] (c : ℤ →+ R)

theorem rankPb_pos_fib {k : SpQ.{0}} (p : k ⟶ spQ (HR R)) (hp : fibrations SpQ.{0} p) (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (stableHomotopyGroupMap (rankPbFst c p : ((rankPb c p : SpQ.{0}) : Spectrum.{0}) ⟶ _) q) :=
  pb_pos (isPullback_rankPb c p) (levelFib_of_fib p hp) (sub_HR R) (sub_fibRep_coef c) q hq

/-- **The first projection `C ⟶ k` is bijective on `π_q` for every `q ≥ 1`.** -/
theorem rankPb_pos {k : SpQ.{0}} (a : k ⟶ spQ (HR R)) (q : ℤ) (hq : 1 ≤ q) : Function.Bijective (stableHomotopyGroupMap
    (rankPbFst c a : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) q) := by
  have h1 := rankPb_pos_fib c (legP a) (stF.factorizationData a).hp q hq
  have hs : legMap c a ≫ rankPbFst c (legP a) = rankPbFst c a ≫ legI a :=
    ProperModelDerivedPullback.hPullbackMap_fst _ _ _ _ _ _ _ _ _ _
  have hc1 := comp_fun_eq (legMap c a : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _)
    (rankPbFst c (legP a) : ((rankPb c (legP a) : SpQ.{0}) : Spectrum.{0}) ⟶ _) _ hs q
  have hc2 := comp_fun_eq (rankPbFst c a : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _)
    (legI a : (k : Spectrum.{0}) ⟶ _) _ rfl q
  have h2 := h1.comp (legMap_bij c a q)
  rw [hc1] at h2
  have h3 : Function.Bijective (⇑(stableHomotopyGroupMap (legI a : (k : Spectrum.{0}) ⟶ _) q) ∘
      ⇑(stableHomotopyGroupMap (rankPbFst c a : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) q)) := by
    rw [hc2]; exact h2
  exact (Function.Bijective.of_comp_iff' (bij_of_stable _ (legI_stable a) q) _).1 h3

/-- **In degrees `q ≥ 1` the comparison `E ⟶ C` is bijective iff `e` is.** -/
theorem rankPbCmp_pos_iff {k : SpQ.{0}} (a : k ⟶ spQ (HR R)) {L : SSet.{0} ⥤ SSet.{0}}
    (e : spQ (kuLoc L) ⟶ k) (w : e ≫ a = rankQ L ≫ coefQ c) (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (stableHomotopyGroupMap (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _) q) ↔
      Function.Bijective (stableHomotopyGroupMap (e : (kuLoc L : Spectrum.{0}) ⟶ (k : Spectrum.{0})) q) := by
  have hc := comp_fun_eq (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _)
    (rankPbFst c a : ((rankPb c a : SpQ.{0}) : Spectrum.{0}) ⟶ _) _ (rankPbCmp_fst c a e w) q
  rw [← hc]
  exact (Function.Bijective.of_comp_iff' (rankPb_pos c a q hq) _).symm

end StableAdams.AlgebraicPermutativeCategories.RankLocal
