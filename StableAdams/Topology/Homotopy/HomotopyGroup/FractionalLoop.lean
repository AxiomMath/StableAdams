module

public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopPower
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Order.Floor
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopReparametrization

@[expose] public section

/-!
# Fractional-part loops: the uniform `s`-fold loop is the loop power

For a real path `φ` from `0` to an integer `k` and a based loop `γ`, `fracLoop φ γ` is
`t ↦ γ(fract(φ t))` (via `Path.extend`).

* `fracLoopC φ`: continuous in `γ`; **`hgMap_fracLoopC_eq`**: two parameter paths with the same integer
  endpoint induce the same map on every `π_N(Ω Y)` (straight-line homotopy of parameters in `ℝ`);
* `mulLoopC s`: the uniform `s`-fold loop `t ↦ γ(fract(s t))` (the realized `d_s` parameter);
* `powParam s`, **`powPath_eq_fracLoop`**: `powPath s` is the fractional-part loop of an explicit
  parameter path from `0` to `s`;
* **`loopShift_hgMap_mulLoop`**: under the one-step loop shift, the uniform `s`-fold loop induces
  `x ↦ x ^ s` on `π_{n+2}(Y)`.
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

lemma continuous_extend_uncurry (y : Y) :
    Continuous fun p : Path y y × ℝ => p.1.extend p.2 := by
  have : (fun p : Path y y × ℝ => p.1.extend p.2) =
      fun p => p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) := rfl
  rw [this]
  exact continuous_eval.comp (continuous_fst.prodMk
    ((continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one)).comp continuous_snd))

/-- `t ↦ γ(fract(φ t))`. -/
def fracLoop {k : ℤ} (φ : Path (0 : ℝ) (k : ℝ)) (γ : Path y y) : Path y y where
  toFun t := γ.extend (Int.fract (φ t))
  continuous_toFun := by
    have := ContinuousOn.comp_fract (s := fun t : I => φ t) (f := fun (_ : I) (u : ℝ) => γ.extend u)
      ((γ.continuous_extend.comp continuous_snd).continuousOn) φ.continuous
      (fun _ => by rw [Path.extend_zero, Path.extend_one])
    exact this
  source' := by simp
  target' := by simp

/-- `fracLoop φ` as a continuous self-map of `Ω Y`. -/
def fracLoopC (y : Y) {k : ℤ} (φ : Path (0 : ℝ) (k : ℝ)) : C(Path y y, Path y y) where
  toFun := fracLoop φ
  continuous_toFun := by
    rw [← Path.continuous_uncurry_iff]
    exact ContinuousOn.comp_fract (s := fun p : Path y y × I => φ p.2)
      (f := fun (p : Path y y × I) (u : ℝ) => p.1.extend u)
      ((continuous_extend_uncurry y).comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd)).continuousOn
      (φ.continuous.comp continuous_snd) (fun p => by rw [Path.extend_zero, Path.extend_one])

lemma fracLoopC_refl (y : Y) {k : ℤ} (φ : Path (0 : ℝ) (k : ℝ)) :
    fracLoopC y φ (Path.refl y) = Path.refl y := by
  ext t; simp [fracLoopC, fracLoop]

/-- **Parameter paths with the same integer endpoint induce the same map.** -/
theorem hgMap_fracLoopC_eq {N : Type*} {k : ℤ} (φ₀ φ₁ : Path (0 : ℝ) (k : ℝ)) :
    hgMap (N := N) (fracLoopC y φ₀) (fracLoopC_refl y φ₀) =
      hgMap (fracLoopC y φ₁) (fracLoopC_refl y φ₁) := by
  let φ : I → I → ℝ := fun τ t => (1 - (τ : ℝ)) * φ₀ t + τ * φ₁ t
  have hφ : Continuous fun p : I × I => φ p.1 p.2 := by
    simp only [φ]; fun_prop
  have hφ0 : ∀ τ, φ τ 0 = 0 := fun τ => by simp [φ]
  have hφ1 : ∀ τ, φ τ 1 = k := fun τ => by simp [φ]; ring
  let H : C(I × Path y y, Path y y) :=
    ⟨fun p => ⟨⟨fun t => p.2.extend (Int.fract (φ p.1 t)), by
        exact ContinuousOn.comp_fract (s := fun t : I => φ p.1 t)
          (f := fun (_ : I) (u : ℝ) => p.2.extend u)
          ((p.2.continuous_extend.comp continuous_snd).continuousOn)
          (hφ.comp (continuous_const.prodMk continuous_id))
          (fun _ => by rw [Path.extend_zero, Path.extend_one])⟩,
        by simp [hφ0], by simp [hφ1]⟩, by
      rw [← Path.continuous_uncurry_iff]
      exact ContinuousOn.comp_fract (s := fun q : (I × Path y y) × I => φ q.1.1 q.2)
        (f := fun (q : (I × Path y y) × I) (u : ℝ) => q.1.2.extend u)
        ((continuous_extend_uncurry y).comp (((continuous_snd.comp continuous_fst).comp
          continuous_fst).prodMk continuous_snd)).continuousOn
        (hφ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        (fun q => by rw [Path.extend_zero, Path.extend_one])⟩
  exact hgMap_eq_of_homotopy _ _ _ _ H
    (fun γ => by ext t; simp [H, φ, fracLoopC, fracLoop])
    (fun γ => by ext t; simp [H, φ, fracLoopC, fracLoop])
    (fun τ => by ext t; simp [H])

/-- The linear parameter path `t ↦ s t`. -/
def linParam (s : ℕ) : Path (0 : ℝ) ((s : ℤ) : ℝ) where
  toFun t := s * t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- **The uniform `s`-fold loop** `t ↦ γ(fract(s t))`. -/
abbrev mulLoopC (y : Y) (s : ℕ) : C(Path y y, Path y y) := fracLoopC y (linParam s)

/-- The unit path `t ↦ t` in `ℝ`. -/
def unitParam : Path (0 : ℝ) 1 where
  toFun t := t
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The parameter path of the loop power: first `[0, 1]` at double speed, then `1 + powParam s`. -/
def powParam : (s : ℕ) → Path (0 : ℝ) ((s : ℤ) : ℝ)
  | 0 => (Path.refl (0 : ℝ)).cast (by simp) (by simp)
  | s + 1 => unitParam.trans (((powParam s).map (continuous_const_add (1 : ℝ))).cast
      (by simp) (by push_cast; ring))

lemma extend_fract_eq_of_le (γ : Path y y) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    γ.extend (Int.fract u) = γ.extend u := by
  rcases h1.lt_or_eq with h | h
  · rw [Int.fract_eq_self.2 ⟨h0, h⟩]
  · subst h; simp

/-- **The loop power is a fractional-part loop.** -/
theorem powPath_eq_fracLoop : ∀ (s : ℕ) (γ : Path y y), powPath y s γ = fracLoop (powParam s) γ
  | 0, γ => by ext t; simp [powPath, fracLoop, powParam]
  | s + 1, γ => by
    ext t
    change (γ.trans (powPath y s γ)) t = γ.extend (Int.fract ((unitParam.trans _) t))
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h
    · change γ _ = γ.extend (Int.fract (2 * (t : ℝ)))
      rw [extend_fract_eq_of_le γ _ (mul_nonneg zero_le_two t.2.1) (by linarith), Path.extend_apply]
    · rw [powPath_eq_fracLoop s γ]
      change γ.extend (Int.fract (powParam s _)) = γ.extend (Int.fract (1 + powParam s _))
      rw [Int.fract_one_add]

lemma hgMap_congr {X : Type*} [TopologicalSpace X] {x : X} {N : Type*} {g g' : C(X, Y)} (h : g = g')
    (hg : g x = y) (hg' : g' x = y) : hgMap (N := N) g hg = hgMap g' hg' := by
  subst h; rfl

/-- **The uniform `s`-fold loop induces `x ↦ x ^ s`** under the one-step loop shift. -/
theorem loopShift_hgMap_mulLoop (n s : ℕ)
    (a : HomotopyGroup (Fin (n + 1)) (Path y y) (Path.refl y)) :
    loopShiftMulEquiv n y (hgMap (mulLoopC y s) (fracLoopC_refl y _) a) =
      (loopShiftMulEquiv n y a) ^ s := by
  rw [hgMap_fracLoopC_eq (linParam s) (powParam s),
    hgMap_congr (ContinuousMap.ext fun γ => (powPath_eq_fracLoop s γ).symm)
      (fracLoopC_refl y _) (powPath_refl y s)]
  exact loopShift_hgMap_powPath n s a

end

end StableAdams.ConnectiveComplexKTheory.SymStab
