module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

/-!
# Integer winding numbers of loops in `ℂ ∖ 0`

Through Mathlib's covering `Complex.isCoveringMap_exp` and its path and homotopy lifting:

* `lift γ`: the lift of a path `γ : I → ℂ ∖ 0` through `exp` starting at `log (γ 0)`; `lift_spec`, and
  `lift_unique`: any continuous lift differs from it by a constant in `2πiℤ`;
* `IsWind γ n`: `lift γ 1 - lift γ 0 = 2πi n`; **`wind_exists`** for loops, **`wind_unique`**,
  `isWind_iff_of_lift` (computable through any continuous lift);
* **`isWind_mul`**: winding numbers add under pointwise products;
* **`isWind_homotopy`**: winding numbers are invariant under free homotopies of loops (`liftHomotopy` and local
  constancy of an integer-valued difference).
-/

noncomputable section

open Complex Topology
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Wind

/-- `ℂ ∖ 0`. -/
abbrev Cx := {z : ℂ // z ≠ 0}

/-- `exp : ℂ → ℂ ∖ 0`. -/
abbrev expC : ℂ → Cx := fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})

theorem cov : IsCoveringMap expC := Complex.isCoveringMap_exp

theorem start (γ : C(I, Cx)) : γ 0 = expC (Complex.log (γ 0).1) :=
  Subtype.ext (Complex.exp_log (γ 0).2).symm

/-- The lift through `exp` starting at `log (γ 0)`. -/
def lift (γ : C(I, Cx)) : C(I, ℂ) := cov.liftPath γ (Complex.log (γ 0).1) (start γ)

theorem lift_spec (γ : C(I, Cx)) (t : I) : Complex.exp (lift γ t) = (γ t).1 :=
  congrArg Subtype.val (congrFun (cov.liftPath_lifts γ _ (start γ)) t)

theorem lift_zero (γ : C(I, Cx)) : lift γ 0 = Complex.log (γ 0).1 := cov.liftPath_zero ..

/-- `2πi`. -/
abbrev tpi : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem twoPiI_ne : tpi ≠ 0 := two_pi_I_ne_zero

/-- **Any continuous lift differs from `lift γ` by a constant in `2πiℤ`.** -/
theorem lift_unique (γ : C(I, Cx)) (Γ : C(I, ℂ)) (h : ∀ t, Complex.exp (Γ t) = (γ t).1) :
    ∃ n : ℤ, ∀ t, Γ t = lift γ t + (n : ℂ) * tpi := by
  have h0 : Complex.exp (Γ 0) = Complex.exp (lift γ 0) := by rw [h, lift_spec]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
  refine ⟨n, fun t => ?_⟩
  let Γ' : C(I, ℂ) := ⟨fun s => Γ s - (n : ℂ) * tpi, by fun_prop⟩
  have hΓ' : Γ' = lift γ := by
    refine (cov.eq_liftPath_iff' (γ_0 := start γ)).2 ⟨funext fun s => Subtype.ext ?_, ?_⟩
    · change Complex.exp (Γ s - (n : ℂ) * tpi) = (γ s).1
      rw [Complex.exp_sub, h, show Complex.exp ((n : ℂ) * tpi) = 1 by
        rw [Complex.exp_eq_one_iff]; exact ⟨n, rfl⟩, div_one]
    · change Γ 0 - (n : ℂ) * tpi = Complex.log (γ 0).1
      rw [hn, add_sub_cancel_right, lift_zero]
  have := congrArg (fun F : C(I, ℂ) => F t) hΓ'
  simp only [Γ', ContinuousMap.coe_mk] at this
  rw [← this]; ring

/-! ### Winding numbers -/

/-- `γ` winds `n` times. -/
def IsWind (γ : C(I, Cx)) (n : ℤ) : Prop := lift γ 1 - lift γ 0 = (n : ℂ) * tpi

theorem isWind_iff_of_lift (γ : C(I, Cx)) (Γ : C(I, ℂ)) (h : ∀ t, Complex.exp (Γ t) = (γ t).1) (n : ℤ) :
    IsWind γ n ↔ Γ 1 - Γ 0 = (n : ℂ) * tpi := by
  obtain ⟨m, hm⟩ := lift_unique γ Γ h
  rw [IsWind, hm 1, hm 0]
  constructor <;> intro h' <;> linear_combination h'

/-- **Every loop has a winding number.** -/
theorem wind_exists (γ : C(I, Cx)) (hloop : γ 0 = γ 1) : ∃ n, IsWind γ n := by
  have h : Complex.exp (lift γ 1) = Complex.exp (lift γ 0) := by rw [lift_spec, lift_spec, hloop]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by rw [IsWind, hn]; ring⟩

theorem wind_unique {γ : C(I, Cx)} {n m : ℤ} (hn : IsWind γ n) (hm : IsWind γ m) : n = m := by
  rw [IsWind] at hn hm
  have : (n : ℂ) * tpi = (m : ℂ) * tpi := hn.symm.trans hm
  exact_mod_cast mul_right_cancel₀ twoPiI_ne this

/-- The pointwise product of paths in `ℂ ∖ 0`. -/
def mulP (γ δ : C(I, Cx)) : C(I, Cx) :=
  ⟨fun t => ⟨(γ t).1 * (δ t).1, mul_ne_zero (γ t).2 (δ t).2⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp γ.continuous).mul (continuous_subtype_val.comp δ.continuous)⟩

/-- **Winding numbers add under products.** -/
theorem isWind_mul {γ δ : C(I, Cx)} {n m : ℤ} (hn : IsWind γ n) (hm : IsWind δ m) :
    IsWind (mulP γ δ) (n + m) := by
  let Γ : C(I, ℂ) := ⟨fun t => lift γ t + lift δ t, by fun_prop⟩
  rw [isWind_iff_of_lift (mulP γ δ) Γ (fun t => by
    change Complex.exp (lift γ t + lift δ t) = (γ t).1 * (δ t).1
    rw [Complex.exp_add, lift_spec, lift_spec])]
  change lift γ 1 + lift δ 1 - (lift γ 0 + lift δ 0) = _
  rw [IsWind] at hn hm
  push_cast
  linear_combination hn + hm

/-- **Winding numbers are invariant under free homotopies of loops.** -/
theorem isWind_homotopy (H : C(I × I, Cx)) (hloop : ∀ s, H (s, 0) = H (s, 1)) {n : ℤ}
    (h0 : IsWind (H.comp ⟨fun t => (0, t), by fun_prop⟩) n) :
    IsWind (H.comp ⟨fun t => (1, t), by fun_prop⟩) n := by
  -- the homotopy with the loop parameter first
  let H' : C(I × I, Cx) := H.comp ⟨fun p => (p.2, p.1), by fun_prop⟩
  let γ0 : C(I, Cx) := H.comp ⟨fun s => (s, 0), by fun_prop⟩
  have H_0 : ∀ s, H' (0, s) = expC (lift γ0 s) := fun s =>
    Subtype.ext (lift_spec γ0 s).symm
  let G := cov.liftHomotopy H' (lift γ0) H_0
  have hG : ∀ t s, Complex.exp (G (t, s)) = (H (s, t)).1 := fun t s =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H' (lift γ0) H_0) (t, s))
  let d : I → ℂ := fun s => G (1, s) - G (0, s)
  have hdc : Continuous d := by
    refine (G.continuous.comp ?_).sub (G.continuous.comp ?_) <;> fun_prop
  have hdint : ∀ s, ∃ k : ℤ, d s = (k : ℂ) * tpi := fun s => by
    have h : Complex.exp (G (1, s)) = Complex.exp (G (0, s)) := by rw [hG, hG, hloop]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    exact ⟨k, by simp only [d]; rw [hk]; ring⟩
  have hloc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hev : ∀ᶠ s' in 𝓝 s, dist (d s') (d s) < 2 * Real.pi :=
      (hdc.tendsto s).eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [hev] with s' hs'
    obtain ⟨k, hk⟩ := hdint s
    obtain ⟨k', hk'⟩ := hdint s'
    rw [hk, hk'] at hs' ⊢
    rw [dist_eq_norm, ← sub_mul, ← Int.cast_sub, norm_mul, Complex.norm_intCast,
      show ‖tpi‖ = 2 * Real.pi by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]; simp] at hs'
    have hlt : |((k' - k : ℤ) : ℝ)| < 1 := by
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith [abs_nonneg ((k' - k : ℤ) : ℝ)]
    have : k' - k = 0 := by
      by_contra hne
      have := Int.one_le_abs hne
      have h' : (1 : ℝ) ≤ |((k' - k : ℤ) : ℝ)| := by exact_mod_cast this
      linarith
    rw [show k' = k by omega]
  have hconst : d 1 = d 0 := hloc.apply_eq_of_preconnectedSpace 1 0
  -- the two ends
  have e0 : IsWind (H.comp ⟨fun t => (0, t), by fun_prop⟩) n ↔ d 0 = (n : ℂ) * tpi :=
    isWind_iff_of_lift _ ⟨fun t => G (t, 0), by fun_prop⟩ (fun t => hG t 0) n
  have e1 : IsWind (H.comp ⟨fun t => (1, t), by fun_prop⟩) n ↔ d 1 = (n : ℂ) * tpi :=
    isWind_iff_of_lift _ ⟨fun t => G (t, 1), by fun_prop⟩ (fun t => hG t 1) n
  rw [e1, hconst]
  exact e0.1 h0

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Wind
