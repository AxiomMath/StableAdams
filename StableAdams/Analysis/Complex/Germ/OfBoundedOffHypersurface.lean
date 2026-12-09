module

public import StableAdams.Analysis.Complex.Polydisc.Osgood
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.RiemannExtension

@[expose] public section

/-!
# Analytic germs from bounded holomorphic functions off a hypersurface

* `exists_analytic_extension`: under `SeriesAnalytic`, a function complex differentiable on
  `W ∖ Z` (`W` open, `Z` closed with finite axis slices) and locally bounded on `W` agrees on
  `W ∖ Z` with a function analytic on `W`. This is Riemann extension followed by Osgood.
-/

noncomputable section

open Filter Topology Set Function

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

open SCV

variable {n : ℕ}

/-- Complex differentiability gives separate holomorphy. -/
lemma sepHolOn_of_differentiableAt {g : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (h : ∀ y ∈ V, DifferentiableAt ℂ g y) : SepHolOn g V := by
  intro z hz i
  have hu : DifferentiableAt ℂ (fun t : ℂ => update z i t) (z i) := by
    have : (fun t : ℂ => update z i t) = fun t => z + t • Pi.single i (1 : ℂ) - (z i) • Pi.single i 1 := by
      funext t; ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [this]; fun_prop
  have := (h z hz)
  rw [← update_eq_self i z] at this
  exact this.comp (z i) hu

/-- **Analytic extensions across `Z`.** -/
theorem exists_analytic_extension (hSA : SeriesAnalytic) {W Z : Set (Fin (n + 1) → ℂ)}
    (hW : IsOpen W) (hZ : IsClosed Z)
    (hsl : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | update w j t ∈ Z}.Finite)
    {g : (Fin (n + 1) → ℂ) → ℂ} (hd : ∀ y ∈ W \ Z, DifferentiableAt ℂ g y)
    (hb : ∀ p ∈ W, ∃ V ∈ 𝓝 p, BddAbove ((norm ∘ g) '' (V \ Z))) :
    ∃ G : (Fin (n + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ G W ∧ EqOn G g (W \ Z) := by
  have hc : ContinuousOn g (W \ Z) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  obtain ⟨F, hFc, hFs, hFg⟩ := riemann_extension hW hZ hsl hc (sepHolOn_of_differentiableAt hd) hb
  exact ⟨F, analyticOnNhd_of_sepHol hSA hW hFc hFs, hFg⟩

end AnalyticLocal

end StableAdams.EtaleHomotopyType
