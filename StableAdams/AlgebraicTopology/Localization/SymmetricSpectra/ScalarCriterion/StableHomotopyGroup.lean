module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.LevelComparison
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.CircleEvaluation
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The scalar comparison in the ordered stable convention

For a level-Kan `Ω`-spectrum `Z`, write `X = Z_n` and `U Z = forgetSeq Z` (its levels are definitionally
`toSimplicialPointed Z_n`, with realized basepoint `realBase = rbase X`).

* **`circOrdered`**: the bijection `π_{k+1}(|Map_*(C, Z_n)|) → π_{(k+2)-n}(U Z)` given by the
  circle loop (a weak equivalence), the one-step loop shift, the basepoint identification, and the
  ordered `levelToOrdered`; `circOrdered_pow`: it sends `a ^ s` to `s •`;
* **`dPoly_pre_bijective_iff_smul`**: `|Map_*(d_s, Z_n)|_*` is bijective on `π_{k+1}` iff multiplication
  by `s` is bijective on the stable group `π_{(k+2)-n}(U Z)` (`A_*⁻¹ D_* = (·)^s`, `A_*` bijective).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.LevelToStableHomotopyGroup

noncomputable section

/-- A bijection intertwining `s`-th powers with `s •` transfers bijectivity. -/
lemma pow_bijective_iff_of_map {G M : Type*} [Monoid G] [AddMonoid M] (Ψ : G → M)
    (hΨ : Function.Bijective Ψ) (s : ℕ) (hpow : ∀ x, Ψ (x ^ s) = s • Ψ x) :
    Function.Bijective (fun x : G => x ^ s) ↔ Function.Bijective (fun y : M => s • y) := by
  let e := Equiv.ofBijective Ψ hΨ
  have h : (fun x : G => x ^ s) = e.symm ∘ (fun y : M => s • y) ∘ e := by
    funext x; apply e.injective; simp [e, hpow]
  rw [h, Function.Bijective.of_comp_iff' e.symm.bijective, Function.Bijective.of_comp_iff _ e.bijective]

/-- The ordered level map sends `s`-th powers to `s •`. -/
lemma levelToOrdered_pow (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}) (n k : ℕ)
    (x : HomotopyGroup (Fin (k + 1)) (|StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (E.E n)|) (E.rb n)) (s : ℕ) :
    levelToOrdered E n (k + 1) (x ^ s) = s • levelToOrdered E n (k + 1) x := by
  have h1 : levelToOrdered E n (k + 1) 1 = 0 := by
    have := levelToOrdered_mul E n k 1 1
    rw [one_mul] at this
    exact left_eq_add.1 this
  induction s with
  | zero => rw [pow_zero, h1, zero_smul]
  | succ s ih => rw [pow_succ, levelToOrdered_mul, ih, succ_nsmul]

/-- **The circle-loop comparison in the ordered convention**:
`π_{k+1}(|Map_*(C, Z_n)|) → π_{(k+2)-n}(U Z)`, the circle loop, the one-step loop shift, the
basepoint identification `rbase = realBase`, and the ordered `levelToOrdered`. -/
def circOrdered (n k : ℕ) (Z : SymmetricSpectrum)
    (a : HomotopyGroup (Fin (k + 1)) |((ihom PointedSSet.circle).obj ((evSpectrum n).obj Z)).right|
      (rbase _)) :
    (forgetSeq.obj Z).stableHomotopyGroup (orderedDegree n (k + 2)) :=
  levelToOrdered (forgetSeq.obj Z) n (k + 2)
    (hgMap (ContinuousMap.id |((evSpectrum n).obj Z).right| :
        C(|((evSpectrum n).obj Z).right|, |StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)|))
      (realBase_toSP ((evSpectrum n).obj Z)).symm
      (loopShiftMulEquiv k (rbase ((evSpectrum n).obj Z))
        (hgMap (circLoop _) (evLoop_base _ _ _ _) a)))

lemma circOrdered_bijective (n k : ℕ) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) : Function.Bijective (circOrdered n k Z) := by
  have : SSet.KanComplex ((evSpectrum n).obj Z).right := kanComplex_of_isLevelKan hK n
  exact (levelToOrdered_bijective hΩ n (k + 2)).comp
    ((hgMap_bijective_of_weak IsWeakHomotopyEquivalence.id _ (k + 1)).comp
      ((loopShiftMulEquiv k _).bijective.comp
        (hgMap_bijective_of_weak (isWeakHomotopyEquivalence_circLoop _) _ k)))

lemma circOrdered_pow (n k : ℕ) (Z : SymmetricSpectrum)
    (a : HomotopyGroup (Fin (k + 1)) |((ihom PointedSSet.circle).obj ((evSpectrum n).obj Z)).right|
      (rbase _)) (s : ℕ) :
    circOrdered n k Z (a ^ s) = s • circOrdered n k Z a := by
  unfold circOrdered
  rw [hgMap_pow, map_pow]
  exact (congrArg (levelToOrdered (forgetSeq.obj Z) n (k + 2)) (hgMap_pow (k + 1) _ _ _ s)).trans
    (levelToOrdered_pow _ n (k + 1) _ s)

/-- `D_* = A_* ∘ (·)^s` as functions on `π_{k+1}(|Map_*(C, Z_n)|)`. -/
lemma dPoly_pre_eq_comp (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) (k : ℕ) :
    hgMap (N := Fin (k + 1)) (preC (dPoly s hs) ((evSpectrum n).obj Z)) (preC_base _ _) =
      hgMap (preC (aPoly s hs) _) (preC_base _ _) ∘ (fun a => a ^ s) :=
  funext fun a => dPoly_pre_eq_aPoly_pre_pow_level n s hs hK hΩ k a

/-- **`D_*` is bijective on `π_{k+1}(|Map_*(C, Z_n)|)` iff `s •` is bijective on `π_{(k+2)-n}(U Z)`.** -/
theorem dPoly_pre_bijective_iff_smul (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum}
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) (k : ℕ) :
    Function.Bijective
        (hgMap (N := Fin (k + 1)) (preC (dPoly s hs) ((evSpectrum n).obj Z)) (preC_base _ _)) ↔
      Function.Bijective
        (fun x : (forgetSeq.obj Z).stableHomotopyGroup (orderedDegree n (k + 2)) => s • x) := by
  rw [dPoly_pre_eq_comp n s hs hK hΩ k,
    Function.Bijective.of_comp_iff' (hgMap_bijective_of_weak (aPoly_pre_weak n s hs hK hΩ) _ k)]
  exact pow_bijective_iff_of_map (circOrdered n k Z) (circOrdered_bijective n k hK hΩ) s
    (fun x => circOrdered_pow n k Z x s)

/-- Bijectivity of `s •` is invariant under additive isomorphisms. -/
lemma smul_bijective_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (s : ℕ) :
    Function.Bijective (fun x : M => s • x) ↔ Function.Bijective (fun y : N => s • y) := by
  have h : (fun x : M => s • x) = e.symm ∘ (fun y : N => s • y) ∘ e := by
    funext x; simp [map_nsmul]
  rw [h, Function.Bijective.of_comp_iff' e.symm.bijective, Function.Bijective.of_comp_iff _ e.bijective]

end

end StableAdams.ConnectiveComplexKTheory.SymStab
