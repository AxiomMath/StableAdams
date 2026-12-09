module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StageMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.AllComponents
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.CircleEvaluation
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.PathComponents
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.StableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.DegreeCast
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# All components and all degrees: `|Map_*(d_s, Z_n)|` is weak iff `s` is invertible on `π_{≥1-n}`

For a level-Kan `Ω`-spectrum `Z` with `E = U Z` (retained levels definitionally those of `Z`):

* `loopSwap`: the coordinate-swap homeomorphism of the double loop space `Ω(ΩY)`; `mulLoop_weak_congr`;
* **`outerMulLoop_eq_swap`**: the uniform `s`-fold loop in the outer coordinate is the swap-conjugate of
  `Ω` (postcomposition, `pathPost`) of the uniform `s`-fold loop in the inner coordinate (an exact
  pointwise identity, no homotopy);
* **`mulLoop_pathPost`**: the uniform `s`-fold loop commutes with postcomposition by a based map;
* **`mulLoop_weak_of_pow`**: on `ΩY`, if `x ↦ x^s` is bijective on every `π_{k+2}(Y)`, the outer `s`-fold
  loop on `Ω(ΩY)` is a weak homotopy equivalence at *all* components (basepoint detection
  `isWeakHomotopyEquivalence_pathPost`, `loopShift_hgMap_mulLoop`);
* **`dPoly_pre_weak_iff`**: `|Map_*(d_s, Z_n)|` is a weak homotopy equivalence (all components, all
  degrees) **iff** multiplication by `s` is bijective on the ordered stable group
  `π_{(k+2)-(n+1)}(U Z)` for every `k`, i.e. on every `π_q(U Z)` with `q ≥ 1 - n`. Forward: the
  realized `Ω`-spectrum adjoint `|Z_n| → Ω|Z_{n+1}|` (weak) transports the `s`-fold loop on `Ω|Z_n|` to the outer `s`-fold loop on `Ω(Ω|Z_{n+1}|)`. Backward: the positive groups at the
  basepoint and `π₀`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial Topology unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.LevelToStableHomotopyGroup

noncomputable section

variable {Y : Type} [TopologicalSpace Y]

lemma continuous_path_eval2 (y : Y) :
    Continuous fun p : Path (Path.refl y) (Path.refl y) × I × I => p.1 p.2.2 p.2.1 :=
  continuous_eval.comp ((continuous_eval.comp ((continuous_fst).prodMk
    (continuous_snd.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd))

/-- The coordinate swap `γ ↦ (t ↦ (u ↦ γ u t))` of `Ω(Ω Y)`. -/
def loopSwapFun (y : Y) (γ : Path (Path.refl y) (Path.refl y)) : Path (Path.refl y) (Path.refl y) where
  toFun t :=
    { toFun := fun u => γ u t
      continuous_toFun := (continuous_path_eval2 y).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      source' := by simp
      target' := by simp }
  continuous_toFun := Path.continuous_uncurry_iff.1
    ((continuous_path_eval2 y).comp (continuous_const.prodMk continuous_id))
  source' := by ext u; exact (γ u).source
  target' := by ext u; exact (γ u).target

lemma loopSwapFun_apply (y : Y) (γ : Path (Path.refl y) (Path.refl y)) (t u : I) :
    loopSwapFun y γ t u = γ u t := rfl

lemma loopSwapFun_invol (y : Y) (γ : Path (Path.refl y) (Path.refl y)) :
    loopSwapFun y (loopSwapFun y γ) = γ := by ext t u; rfl

lemma continuous_loopSwapFun (y : Y) : Continuous (loopSwapFun y) :=
  Path.continuous_uncurry_iff.1 (Path.continuous_uncurry_iff.1
    ((continuous_path_eval2 y).comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

/-- **The coordinate-swap homeomorphism of `Ω(Ω Y)`.** -/
def loopSwap (y : Y) : Path (Path.refl y) (Path.refl y) ≃ₜ Path (Path.refl y) (Path.refl y) where
  toFun := loopSwapFun y
  invFun := loopSwapFun y
  left_inv := loopSwapFun_invol y
  right_inv := loopSwapFun_invol y
  continuous_toFun := continuous_loopSwapFun y
  continuous_invFun := continuous_loopSwapFun y

lemma fract_mem (r : ℝ) : Int.fract r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **The outer `s`-fold loop is the swap-conjugate of `Ω` of the inner `s`-fold loop.** -/
theorem outerMulLoop_eq_swap (y : Y) (s : ℕ) :
    mulLoopC (Path.refl y) s = (loopSwap y : C(_, _)).comp
      ((pathPost (mulLoopC y s) (fracLoopC_refl y _)).comp (loopSwap y : C(_, _))) := by
  ext γ t u
  change (γ.extend (Int.fract ((s : ℝ) * t))) u = (loopSwapFun y γ u).extend (Int.fract ((s : ℝ) * t))
  rw [Path.extend_apply _ (fract_mem _), Path.extend_apply _ (fract_mem _)]
  rfl

/-- **The uniform `s`-fold loop commutes with postcomposition by a based map.** -/
theorem mulLoop_pathPost {X : Type} [TopologicalSpace X] {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y)
    (s : ℕ) : (pathPost g hg).comp (mulLoopC x s) = (mulLoopC y s).comp (pathPost g hg) := by
  ext γ t
  change g ((γ.extend (Int.fract ((s : ℝ) * t)))) = (pathPost g hg γ).extend (Int.fract ((s : ℝ) * t))
  rw [Path.extend_apply _ (fract_mem _), Path.extend_apply _ (fract_mem _)]
  rfl

lemma mulLoop_weak_congr {a b : Y} (h : a = b) (s : ℕ) :
    IsWeakHomotopyEquivalence (mulLoopC a s) ↔ IsWeakHomotopyEquivalence (mulLoopC b s) := by
  subst h; rfl

/-- **Basepoint detection for the outer `s`-fold loop on `Ω(Ω Y)`**: if `s`-th powers are bijective
on every `π_{k+2}(Y)`, the outer `s`-fold loop is a weak homotopy equivalence at all components. -/
theorem mulLoop_weak_of_pow (y : Y) (s : ℕ)
    (h : ∀ k : ℕ, Function.Bijective (fun a : HomotopyGroup (Fin (k + 2)) Y y => a ^ s)) :
    IsWeakHomotopyEquivalence (mulLoopC (Path.refl y) s) := by
  rw [outerMulLoop_eq_swap]
  refine (IsWeakHomotopyEquivalence.of_homeomorph (loopSwap y)).comp
    ((isWeakHomotopyEquivalence_pathPost _ _ fun k => ?_).comp
      (IsWeakHomotopyEquivalence.of_homeomorph (loopSwap y)))
  refine (bijective_hgMap_iff (mulLoopC y s) (fracLoopC_refl y _)).1 ?_
  have e : hgMap (N := Fin (k + 1)) (mulLoopC y s) (fracLoopC_refl y _) =
      (loopShiftMulEquiv k y).symm ∘ (fun a => a ^ s) ∘ loopShiftMulEquiv k y := by
    funext a
    apply (loopShiftMulEquiv k y).injective
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
    exact loopShift_hgMap_mulLoop k s a
  rw [e]
  exact (loopShiftMulEquiv k y).symm.bijective.comp ((h k).comp (loopShiftMulEquiv k y).bijective)

/-- **All components, all degrees**: for a level-Kan `Ω`-spectrum `Z`, `|Map_*(d_s, Z_n)|` is a weak
homotopy equivalence iff multiplication by `s` is bijective on every ordered stable group
`π_{(k+2)-(n+1)}(U Z)`, `k ≥ 0` (i.e. every `π_q(U Z)` with `q ≥ 1 - n`). -/
theorem dPoly_pre_weak_iff (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) :
    IsWeakHomotopyEquivalence (preC (dPoly s hs) ((evSpectrum n).obj Z)) ↔
      ∀ k : ℕ, Function.Bijective
        (fun x : (forgetSeq.obj Z).stableHomotopyGroup (orderedDegree (n + 1) (k + 2)) => s • x) := by
  constructor
  · intro hw k
    rcases k with _ | j
    · have h0 := (dPoly_pre_pi0_bijective_iff_smul n s hs hK hΩ).1 hw.1
      have hq : orderedDegree n 1 = orderedDegree (n + 1) (0 + 2) := by
        simp [orderedDegree]; omega
      exact (smul_bijective_iff (degreeEquiv (forgetSeq.obj Z) hq) s).1 h0
    · have h1 := (dPoly_pre_bijective_iff_smul n s hs hK hΩ j).1
        (hgMap_bijective_of_weak hw (preC_base _ _) j)
      have hq : orderedDegree n (j + 2) = orderedDegree (n + 1) (j + 1 + 2) := by
        simp [orderedDegree]; omega
      exact (smul_bijective_iff (degreeEquiv (forgetSeq.obj Z) hq) s).1 h1
  · intro h
    rw [dPoly_pre_weak_iff_mulLoop n s hs hK hΩ]
    let E := forgetSeq.obj Z
    refine (mulLoop_weak_congr (Y := |((evSpectrum n).obj Z).right|)
      (realBase_toSP ((evSpectrum n).obj Z)).symm s).2 ?_
    change IsWeakHomotopyEquivalence (mulLoopC (E.rb n) s)
    have hR : E.realAdjoint n (E.rb n) = Path.refl _ := (E.alphaHom n).map_pt
    have hP : IsWeakHomotopyEquivalence (pathPost (E.realAdjoint n) hR) :=
      isWeakHomotopyEquivalence_pathPost _ hR fun k => (hΩ n).2 k (E.rb n)
    have hsq := mulLoop_pathPost (E.realAdjoint n) hR s
    rw [← IsWeakHomotopyEquivalence.comp_iff_left hP, hsq,
      IsWeakHomotopyEquivalence.comp_iff_right hP]
    refine mulLoop_weak_of_pow _ s fun k => ?_
    exact (pow_bijective_iff_of_map (levelToOrdered E (n + 1) (k + 2))
      (levelToOrdered_bijective hΩ (n + 1) (k + 2)) s
      (fun x => levelToOrdered_pow E (n + 1) (k + 1) x s)).2 (h k)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
