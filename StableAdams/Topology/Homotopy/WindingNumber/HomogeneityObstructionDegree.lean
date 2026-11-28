

module

public import StableAdams.Topology.Homotopy.WindingNumber.HomogeneityObstruction
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Homotopy.Lifting
import StableAdams.Tactic.Extensions

@[expose] public section


/-!
# Positive-degree Bott winding obstruction

The exponential covering detects every nonzero integer winding of the
circle orbit.  The punctured-vector filling square then
rules out a nowhere-zero scalar of negative positive homogeneity.
-/

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.WindingHomogeneityObstruction

noncomputable section

/-- A square with three constant sides cannot fill a circle loop with any
positive winding number. -/
theorem no_winding_square_degree (k : ℕ) (hk : 0 < k) (c : ℂ) (hc : c ≠ 0)
    (Φ : unitInterval × unitInterval → ℂ)
    (hΦ : Continuous Φ)
    (hne : ∀ p, Φ p ≠ 0)
    (hleft : ∀ t : unitInterval,
      Φ (0, t) = (circleLoop (t : ℝ) ^ k)⁻¹ * c)
    (hright : ∀ t : unitInterval, Φ (1, t) = c)
    (hbot : ∀ s : unitInterval, Φ (s, 0) = c)
    (htop : ∀ s : unitInterval, Φ (s, 1) = c) : False := by
  have cov := Complex.isCoveringMap_exp
  have hlog : Complex.exp (Complex.log c) = c := Complex.exp_log hc
  have hedge : Continuous fun t : unitInterval => ((0 : unitInterval), t) :=
    continuous_const.prodMk continuous_id
  have hγ₀ : Continuous fun t : unitInterval =>
      (⟨Φ (0, t), hne (0, t)⟩ : {w : ℂ // w ≠ 0}) :=
    Continuous.subtype_mk (hΦ.comp' hedge) (fun t => hne (0, t))
  let γ₀ : C(unitInterval, {w : ℂ // w ≠ 0}) :=
    ⟨fun t => ⟨Φ (0, t), hne (0, t)⟩, hγ₀⟩
  let γ₁ : C(unitInterval, {w : ℂ // w ≠ 0}) :=
    ContinuousMap.const unitInterval ⟨c, hc⟩
  have hrel : γ₀.HomotopicRel γ₁ ({0, 1} : Set unitInterval) := by
    refine ⟨{ toFun := fun p => ⟨Φ p, hne p⟩
              continuous_toFun := Continuous.subtype_mk hΦ hne
              map_zero_left := fun _ => rfl
              map_one_left := fun t => Subtype.ext (hright t)
              prop' := ?_ }⟩
    intro s x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · apply Subtype.ext
      show Φ (s, (0 : unitInterval)) = Φ ((0 : unitInterval), (0 : unitInterval))
      exact (hbot s).trans (hbot 0).symm
    · apply Subtype.ext
      show Φ (s, (1 : unitInterval)) = Φ ((0 : unitInterval), (1 : unitInterval))
      exact (htop s).trans (htop 0).symm
  have h₀ : γ₀ 0 =
      (⟨Complex.exp (Complex.log c), Complex.exp_ne_zero _⟩ : {w : ℂ // w ≠ 0}) := by
    apply Subtype.ext
    show Φ ((0 : unitInterval), (0 : unitInterval)) = Complex.exp (Complex.log c)
    rw [hlog]
    exact hbot 0
  have h₁ : γ₁ 0 =
      (⟨Complex.exp (Complex.log c), Complex.exp_ne_zero _⟩ : {w : ℂ // w ≠ 0}) := by
    apply Subtype.ext
    show c = Complex.exp (Complex.log c)
    rw [hlog]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel (Complex.log c) h₀ h₁
  have hR : (ContinuousMap.const unitInterval (Complex.log c)) =
      cov.liftPath γ₁ (Complex.log c) h₁ :=
    (cov.eq_liftPath_iff' h₁).mpr ⟨funext fun _ => Subtype.ext hlog, rfl⟩
  have hR1 : cov.liftPath γ₁ (Complex.log c) h₁ 1 = Complex.log c :=
    congrArg (fun f : C(unitInterval, ℂ) => f 1) hR.symm
  have h0 : Continuous fun t : unitInterval => 2 * Real.pi * (t : ℝ) :=
    continuous_const.mul continuous_subtype_val
  have hΓcont : Continuous fun t : unitInterval =>
      Complex.log c - (k : ℂ) * ((↑(2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I) :=
    continuous_const.sub
      (continuous_const.mul
        ((Complex.continuous_ofReal.comp' h0).mul continuous_const))
  let Γ : C(unitInterval, ℂ) :=
    ⟨fun t => Complex.log c -
      (k : ℂ) * ((↑(2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I), hΓcont⟩
  have hL : Γ = cov.liftPath γ₀ (Complex.log c) h₀ := by
    refine (cov.eq_liftPath_iff' h₀).mpr ⟨funext fun t => ?_, ?_⟩
    · apply Subtype.ext
      show Complex.exp (Complex.log c -
          (k : ℂ) * ((↑(2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I)) =
        Φ ((0 : unitInterval), t)
      have hexp :
          Complex.exp ((k : ℂ) * ((↑(2 * Real.pi * (t : ℝ)) : ℂ) * Complex.I)) =
            circleLoop (t : ℝ) ^ k := by
        rw [Complex.exp_nat_mul]
        rfl
      rw [hleft t, Complex.exp_sub, hlog, hexp]
      simp [div_eq_mul_inv, mul_comm]
    · show Complex.log c -
        (k : ℂ) * ((↑(2 * Real.pi * (0 : ℝ)) : ℂ) * Complex.I) = Complex.log c
      simp
  have hend : Γ 1 = cov.liftPath γ₀ (Complex.log c) h₀ 1 :=
    congrArg (fun f : C(unitInterval, ℂ) => f 1) hL
  rw [key, hR1] at hend
  have e1 : Complex.log c -
      (k : ℂ) * ((↑(2 * Real.pi * (1 : ℝ)) : ℂ) * Complex.I) = Complex.log c :=
    hend
  have e2 : (k : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) = 0 := by
    have h := sub_eq_self.mp e1
    convert h using 1
    push_cast
    ring
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  exact (mul_ne_zero hkC Complex.two_pi_I_ne_zero) e2

attribute [local irreducible] fill

/-- No continuous everywhere-nonzero scalar on punctured complex coordinate
space has homogeneity of negative positive integer degree. -/
theorem not_nonvanishing_homogeneous_degree {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) (hk : 0 < k)
    (g : (Fin (N + 1) → ℂ) → ℂ)
    (hcont : ContinuousOn g (punctured N))
    (hhom : ∀ (c : ℂ) (z : Fin (N + 1) → ℂ), c ≠ 0 → z ≠ 0 →
      g (c • z) = (c ^ k)⁻¹ * g z)
    (hne : ∀ z : Fin (N + 1) → ℂ, z ≠ 0 → g z ≠ 0) : False := by
  obtain ⟨i₁, h₁⟩ : ∃ i : Fin (N + 1), i ≠ 0 := by
    refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    exact Nat.one_ne_zero hv
  have hbase : basePoint N ≠ 0 := basePoint_ne_zero N
  have hcne : g (basePoint N) ≠ 0 := hne _ hbase
  have hcoe : Continuous fun p : unitInterval × unitInterval => ((p.1 : ℝ), (p.2 : ℝ)) :=
    (continuous_subtype_val.comp' continuous_fst).prodMk
      (continuous_subtype_val.comp' continuous_snd)
  have hcf : Continuous fun p : unitInterval × unitInterval =>
      fill N i₁ (p.1 : ℝ) (p.2 : ℝ) := (continuous_fill N i₁).comp' hcoe
  have hmem : ∀ p : unitInterval × unitInterval,
      fill N i₁ (p.1 : ℝ) (p.2 : ℝ) ∈ punctured N :=
    fun _ => fill_ne_zero N i₁ h₁ _ _
  have hsq : Continuous fun p : unitInterval × unitInterval =>
      g (fill N i₁ (p.1 : ℝ) (p.2 : ℝ)) := hcont.comp_continuous hcf hmem
  refine no_winding_square_degree k hk (g (basePoint N)) hcne
    (fun p => g (fill N i₁ (p.1 : ℝ) (p.2 : ℝ))) hsq ?_ ?_ ?_ ?_ ?_
  · exact fun p => hne _ (hmem p)
  · intro t
    exact (congrArg g (fill_left_edge N i₁ t)).trans
      (hhom (circleLoop (t : ℝ)) (basePoint N) (circleLoop_ne_zero _) hbase)
  · intro t
    exact congrArg g (fill_right_edge N i₁ t)
  · intro s
    exact congrArg g (fill_bot_edge N i₁ s)
  · intro s
    exact congrArg g (fill_top_edge N i₁ s)

end

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.WindingHomogeneityObstruction
