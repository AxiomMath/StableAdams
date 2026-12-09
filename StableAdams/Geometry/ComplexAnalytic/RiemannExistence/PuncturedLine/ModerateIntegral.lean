module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.LocallyConstant.Basic
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberSymmetricFunction

@[expose] public section

/-!
# Moderate growth on coverings of `ℂ ∖ S`

Let `S ⊆ ℂ` be finite and `p : E → ℂ ∖ S` a covering with finite fibres.

* `card_fibre_const`: the fibre cardinality is constant (`ℂ ∖ S` is connected);
* `IsModerate S p b`: `‖b e‖ ≤ C (1 + |t|)^N ∏_s |t - s|^{-N}` with `t = p e`, the right-hand
  side being the weight `C · mwt S N t`.
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type*} [TopologicalSpace E]

lemma isConnected_compl_finset (S : Finset ℂ) : IsConnected ((↑S : Set ℂ)ᶜ) :=
  (S.finite_toSet.countable).isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])

lemma isOpen_compl_finset (S : Finset ℂ) : IsOpen ((↑S : Set ℂ)ᶜ) :=
  S.finite_toSet.isClosed.isOpen_compl

/-- **The fibre cardinality of a covering of `ℂ ∖ S` is constant.** -/
theorem card_fibre_const {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) : ∃ d : ℕ, ∀ y, (hfin y).toFinset.card = d := by
  have hconn : PreconnectedSpace ((↑S : Set ℂ)ᶜ : Set ℂ) :=
    isPreconnected_iff_preconnectedSpace.1 (isConnected_compl_finset S).isPreconnected
  have hlc : IsLocallyConstant fun y : ((↑S : Set ℂ)ᶜ : Set ℂ) => (hfin y).toFinset.card := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have h := eventually_card_fibre_eq (isOpen_compl_finset S) hp hfin y.2
    have h' := (continuous_subtype_val.tendsto y).eventually h
    filter_upwards [h'] with z hz
    exact hz z.2
  obtain ⟨y₀⟩ : Nonempty ((↑S : Set ℂ)ᶜ : Set ℂ) :=
    (isConnected_compl_finset S).nonempty.to_subtype
  exact ⟨_, fun y => hlc.apply_eq_of_preconnectedSpace y y₀⟩

/-- The moderate-growth weight. -/
def mwt (S : Finset ℂ) (N : ℕ) (t : ℂ) : ℝ := (1 + ‖t‖) ^ N * ∏ s ∈ S, ‖t - s‖⁻¹ ^ N

lemma mwt_nonneg (S : Finset ℂ) (N : ℕ) (t : ℂ) : 0 ≤ mwt S N t := by
  unfold mwt; positivity

/-- **Moderate growth** of a function on a covering of `ℂ ∖ S`. -/
def IsModerate (S : Finset ℂ) (p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)) (b : E → ℂ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ e, ‖b e‖ ≤ C * mwt S N (p e)

end Artin

end StableAdams.EtaleHomotopyType
