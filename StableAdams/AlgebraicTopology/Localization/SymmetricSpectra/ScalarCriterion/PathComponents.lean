module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.PiZeroUniversalProperty
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.AllComponents
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.CircleEvaluation
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.StableHomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The scalar comparison on path components (`π₀`)

* `loopClass y : π₀(Ω Y) → π₁(Y)` (`pathComponentsEquiv`, `unitFinEquiv`), bijective;
  `loopClass_trans`: concatenation of loops is the (reversed) product of `π₁` (`hgFG_mk`);
* `fracLoop_joined`: fractional-part loops of two parameter paths with the same integer endpoint lie in
  the same path component; **`loopClass_mulLoop`**: the uniform `s`-fold loop sends the class of `γ` to
  its `s`-th power in `π₁(Y)`;
* **`dPoly_pre_pi0_bijective_iff`**: for a level-Kan `Ω`-spectrum `Z`, `|Map_*(d_s, Z_n)|` is bijective on
  path components iff `x ↦ x ^ s` is bijective on `π₁(|Z_n|)`;
* **`dPoly_pre_pi0_bijective_iff_smul`**: equivalently, multiplication by `s` is bijective on the ordered
  stable group `π_{1-n}(U Z)` (`levelToOrdered` convention).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial Topology unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.LevelToStableHomotopyGroup

noncomputable section

variable {Y : Type} [TopologicalSpace Y]

/-- Path components of loops are elements of `π₁`. -/
def loopClass (y : Y) (c : ZerothHomotopy (Path y y)) : HomotopyGroup (Fin 1) Y y :=
  unitFinEquiv y (pathComponentsEquiv y c)

lemma loopClass_bijective (y : Y) : Function.Bijective (loopClass y) :=
  (unitFinEquiv y).bijective.comp (pathComponentsEquiv y).bijective

lemma loopClass_trans {y : Y} (γ δ : Path y y) :
    loopClass y (ZerothHomotopy.mk (γ.trans δ)) =
      loopClass y (ZerothHomotopy.mk δ) * loopClass y (ZerothHomotopy.mk γ) := by
  apply (StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG (rfl : y = y)).injective
  rw [map_mul]
  change StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG rfl
      (unitFinEquiv y (pathComponentsEquiv y (ZerothHomotopy.mk (γ.trans δ)))) =
    StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG rfl (unitFinEquiv y (pathComponentsEquiv y (ZerothHomotopy.mk δ))) *
    StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG rfl (unitFinEquiv y (pathComponentsEquiv y (ZerothHomotopy.mk γ)))
  rw [StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG_mk, StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG_mk, StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgFG_mk]
  rfl

lemma loopClass_refl (y : Y) : loopClass y (ZerothHomotopy.mk (Path.refl y)) = 1 := by
  have h := loopClass_trans (Path.refl y) (Path.refl y)
  have e : (Path.refl y).trans (Path.refl y) = Path.refl y := by ext t; simp
  rw [e] at h
  exact mul_eq_left.1 h.symm

lemma loopClass_powPath {y : Y} (γ : Path y y) (s : ℕ) :
    loopClass y (ZerothHomotopy.mk (powPath y s γ)) = loopClass y (ZerothHomotopy.mk γ) ^ s := by
  induction s with
  | zero => rw [pow_zero]; exact loopClass_refl y
  | succ s ih =>
    change loopClass y (ZerothHomotopy.mk (γ.trans (powPath y s γ))) = _
    rw [loopClass_trans, ih, pow_succ]

/-- Fractional-part loops of two parameter paths with the same integer endpoint are joined. -/
lemma fracLoop_joined {y : Y} {k : ℤ} (φ₀ φ₁ : Path (0 : ℝ) (k : ℝ)) (γ : Path y y) :
    Joined (fracLoop φ₀ γ) (fracLoop φ₁ γ) := by
  let φ : I → I → ℝ := fun τ t => (1 - (τ : ℝ)) * φ₀ t + τ * φ₁ t
  have hφ : Continuous fun p : I × I => φ p.1 p.2 := by
    simp only [φ]; fun_prop
  have hφ0 : ∀ τ, φ τ 0 = 0 := fun τ => by simp [φ]
  have hφ1 : ∀ τ, φ τ 1 = k := fun τ => by simp [φ]; ring
  refine ⟨{ toFun := fun τ => ⟨⟨fun t => γ.extend (Int.fract (φ τ t)), ?_⟩, by simp [hφ0],
              by simp [hφ1]⟩
            continuous_toFun := ?_
            source' := ?_
            target' := ?_ }⟩
  · exact ContinuousOn.comp_fract (s := fun t : I => φ τ t) (f := fun (_ : I) (u : ℝ) => γ.extend u)
      ((γ.continuous_extend.comp continuous_snd).continuousOn)
      (hφ.comp (continuous_const.prodMk continuous_id))
      (fun _ => by rw [Path.extend_zero, Path.extend_one])
  · rw [← Path.continuous_uncurry_iff]
    exact ContinuousOn.comp_fract (s := fun q : I × I => φ q.1 q.2)
      (f := fun (_ : I × I) (u : ℝ) => γ.extend u)
      ((γ.continuous_extend.comp continuous_snd).continuousOn) hφ
      (fun _ => by rw [Path.extend_zero, Path.extend_one])
  · ext t; simp [φ, fracLoop]
  · ext t; simp [φ, fracLoop]

/-- **The uniform `s`-fold loop is the `s`-th power on `π₀(Ω Y) = π₁(Y)`.** -/
theorem loopClass_mulLoop (y : Y) (s : ℕ) (c : ZerothHomotopy (Path y y)) :
    loopClass y (zerothMap (mulLoopC y s) c) = loopClass y c ^ s := by
  induction c using Quotient.inductionOn with
  | h γ =>
    change loopClass y (zerothMap _ (ZerothHomotopy.mk γ)) = loopClass y (ZerothHomotopy.mk γ) ^ s
    rw [zerothMap_mk]
    have e : ZerothHomotopy.mk (mulLoopC y s γ) = ZerothHomotopy.mk (powPath y s γ) := by
      rw [powPath_eq_fracLoop]
      exact ZerothHomotopy.sound (fracLoop_joined (linParam s) (powParam s) γ).somePath
    rw [e, loopClass_powPath]

/-- **Components**: `|Map_*(d_s, Z_n)|` is bijective on `π₀` iff `s`-th powers are bijective on
`π₁(|Z_n|)`. -/
theorem dPoly_pre_pi0_bijective_iff (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum}
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    Function.Bijective (zerothMap (preC (dPoly s hs) ((evSpectrum n).obj Z))) ↔
      Function.Bijective (fun x : HomotopyGroup (Fin 1) |((evSpectrum n).obj Z).right|
        (rbase ((evSpectrum n).obj Z)) => x ^ s) := by
  have : SSet.KanComplex ((evSpectrum n).obj Z).right := kanComplex_of_isLevelKan hK n
  have hP := (isWeakHomotopyEquivalence_polyLoop n s hs hK hΩ).1
  have hC := (isWeakHomotopyEquivalence_circLoop ((evSpectrum n).obj Z)).1
  have e : (polyLoop s hs ((evSpectrum n).obj Z)).comp (preC (dPoly s hs) _) =
      (mulLoopC _ s).comp (circLoop _) :=
    ContinuousMap.ext fun z => polyLoop_pre_dPoly s hs _ z
  have e2 : zerothMap (polyLoop s hs ((evSpectrum n).obj Z)) ∘ zerothMap (preC (dPoly s hs) _) =
      zerothMap (mulLoopC _ s) ∘ zerothMap (circLoop _) := by
    rw [← zerothMap_comp, ← zerothMap_comp, e]
  have e3 : (fun x : HomotopyGroup (Fin 1) |((evSpectrum n).obj Z).right|
      (rbase ((evSpectrum n).obj Z)) => x ^ s) =
      loopClass _ ∘ zerothMap (mulLoopC _ s) ∘ (Equiv.ofBijective _ (loopClass_bijective _)).symm := by
    funext x
    simp only [Function.comp_apply]
    rw [loopClass_mulLoop]
    congr 1
    exact ((Equiv.ofBijective _ (loopClass_bijective _)).apply_symm_apply x).symm
  rw [e3, Function.Bijective.of_comp_iff' (loopClass_bijective _),
    Function.Bijective.of_comp_iff _ (Equiv.ofBijective _ (loopClass_bijective _)).symm.bijective,
    ← Function.Bijective.of_comp_iff' hP, e2, Function.Bijective.of_comp_iff _ hC]

/-- The ordered level map on `π₁` sends `s`-th powers to `s •`. -/
lemma levelToOrdered_pow_one (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}) (n : ℕ)
    (x : HomotopyGroup (Fin 1) (|StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (E.E n)|) (E.rb n)) (s : ℕ) :
    levelToOrdered E n 1 (x ^ s) = s • levelToOrdered E n 1 x :=
  levelToOrdered_pow E n 0 x s

/-- **Components in the ordered convention**: `|Map_*(d_s, Z_n)|` is bijective on `π₀` iff
multiplication by `s` is bijective on `π_{1-n}(U Z)`. -/
theorem dPoly_pre_pi0_bijective_iff_smul (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum}
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    Function.Bijective (zerothMap (preC (dPoly s hs) ((evSpectrum n).obj Z))) ↔
      Function.Bijective
        (fun x : (forgetSeq.obj Z).stableHomotopyGroup (orderedDegree n 1) => s • x) := by
  rw [dPoly_pre_pi0_bijective_iff n s hs hK hΩ]
  let Ψ : HomotopyGroup (Fin 1) |((evSpectrum n).obj Z).right| (rbase ((evSpectrum n).obj Z)) →
      (forgetSeq.obj Z).stableHomotopyGroup (orderedDegree n 1) := fun x =>
    levelToOrdered (forgetSeq.obj Z) n 1
      (hgMap (ContinuousMap.id |((evSpectrum n).obj Z).right| :
          C(|((evSpectrum n).obj Z).right|, |StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)|))
        (realBase_toSP ((evSpectrum n).obj Z)).symm x)
  have hΨ : Function.Bijective Ψ :=
    (levelToOrdered_bijective hΩ n 1).comp
      (hgMap_bijective_of_weak IsWeakHomotopyEquivalence.id _ 0)
  exact pow_bijective_iff_of_map Ψ hΨ s fun x =>
    (congrArg (levelToOrdered (forgetSeq.obj Z) n 1) (hgMap_pow 0 _ _ x s)).trans
      (levelToOrdered_pow_one _ n _ s)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
