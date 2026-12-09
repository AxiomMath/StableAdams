module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.LocalSection
public import StableAdams.Analysis.Complex.Wirtinger.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint

@[expose] public section

/-!
# Calculus on Riemann domains

For `F : X → ℂ` and `x : X`, the chart lift `lift hq F x = F ∘ sec hq x` is a function on `ℂⁿ`.
Near `q x` it is `F` read in the sheet through `x`. A local operator `D` on functions on `ℂⁿ`
induces `opX hq D F x = D (lift hq F x) (q x)`, and **`lift_opX`** states that the lift of
`opX D F` agrees with `D (lift F x)` near `q x`. This gives `∂ⱼ` and `∂̄ⱼ` on `X`, and smoothness.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

/-- The chart lift of `F` at `x`. -/
def lift {E : Type*} (F : X → E) (x : X) : (Fin n → ℂ) → E := fun z => F (sec hq x z)

include hΩ in
lemma tendsto_sec (x : X) : Tendsto (sec hq x) (𝓝 (q x : Fin n → ℂ)) (𝓝 x) := by
  have := continuousAt_sec hΩ hq x
  rwa [ContinuousAt, sec_self] at this

include hΩ in
lemma lift_eventuallyEq {E : Type*} (F : X → E) (x : X) :
    ∀ᶠ y in 𝓝 x, lift hq F y =ᶠ[𝓝 (q y : Fin n → ℂ)] lift hq F x := by
  filter_upwards [sec_eventually_eq hΩ hq x] with y hy
  filter_upwards [hy] with z hz
  simp only [lift, hz]

/-- Operators on functions on `ℂⁿ` that only depend on germs. -/
def IsLocalOp (D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ F G z, F =ᶠ[𝓝 z] G → D F z = D G z

/-- The operator induced on `X`. -/
def opX (D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ) (F : X → ℂ) (x : X) : ℂ :=
  D (lift hq F x) (q x)

include hΩ in
/-- **Lifts of induced operators.** -/
lemma lift_opX {D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ} (hD : IsLocalOp D) (F : X → ℂ)
    (x : X) : lift hq (opX hq D F) x =ᶠ[𝓝 (q x : Fin n → ℂ)] D (lift hq F x) := by
  filter_upwards [(tendsto_sec hΩ hq x).eventually (lift_eventuallyEq hΩ hq F x),
    q_sec_eventually hΩ hq x] with z h1 h2
  change D (lift hq F (sec hq x z)) (q (sec hq x z)) = D (lift hq F x) z
  rw [hD _ _ _ h1, h2]

lemma isLocalOp_dzJ (j : Fin n) : IsLocalOp (dzJ j) := fun _ _ _ h => dzJ_congr j h

lemma isLocalOp_dbarJ (j : Fin n) : IsLocalOp (SCV.dbarJ j) := fun _ _ _ h => dbarJ_congr j h

/-- `∂/∂zⱼ` on `X`. -/
def dzX (j : Fin n) : (X → ℂ) → X → ℂ := opX hq (dzJ j)

/-- `∂/∂z̄ⱼ` on `X`. -/
def dbarX (j : Fin n) : (X → ℂ) → X → ℂ := opX hq (SCV.dbarJ j)

include hΩ in
lemma lift_dzX (j : Fin n) (F : X → ℂ) (x : X) :
    lift hq (dzX hq j F) x =ᶠ[𝓝 (q x : Fin n → ℂ)] dzJ j (lift hq F x) :=
  lift_opX hΩ hq (isLocalOp_dzJ j) F x

include hΩ in
lemma lift_dbarX (j : Fin n) (F : X → ℂ) (x : X) :
    lift hq (dbarX hq j F) x =ᶠ[𝓝 (q x : Fin n → ℂ)] SCV.dbarJ j (lift hq F x) :=
  lift_opX hΩ hq (isLocalOp_dbarJ j) F x

include hΩ in
/-- Lifts of pullbacks of functions on `ℂⁿ`. -/
lemma lift_pullback {E : Type*} (g : (Fin n → ℂ) → E) (x : X) :
    lift hq (fun y => g (q y)) x =ᶠ[𝓝 (q x : Fin n → ℂ)] g := by
  filter_upwards [q_sec_eventually hΩ hq x] with z hz
  simp only [lift, hz]

/-- Smooth functions on `X`. -/
def SmoothX (F : X → ℂ) : Prop := ∀ x, ContDiffAt ℝ ∞ (lift hq F x) (q x : Fin n → ℂ)

include hΩ in
lemma SmoothX.eventually {F : X → ℂ} (hF : SmoothX hq F) (x : X) :
    ∀ᶠ z in 𝓝 (q x : Fin n → ℂ), ContDiffAt ℝ ∞ (lift hq F x) z := by
  filter_upwards [(tendsto_sec hΩ hq x).eventually (lift_eventuallyEq hΩ hq F x),
    q_sec_eventually hΩ hq x] with z h1 h2
  have := (hF (sec hq x z)).congr_of_eventuallyEq h1.symm
  rwa [h2] at this

include hΩ in
lemma SmoothX.exists_contDiffOn {F : X → ℂ} (hF : SmoothX hq F) (x : X) :
    ∃ V, IsOpen V ∧ (q x : Fin n → ℂ) ∈ V ∧ ContDiffOn ℝ ∞ (lift hq F x) V := by
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (hF.eventually hΩ hq x)
  exact ⟨V, hVo, hxV, fun z hz => (show ContDiffAt ℝ ∞ (lift hq F x) z from hV hz).contDiffWithinAt⟩

lemma SmoothX.add {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) :
    SmoothX hq (F + G) := fun x => (hF x).add (hG x)

lemma SmoothX.mul {F G : X → ℂ} (hF : SmoothX hq F) (hG : SmoothX hq G) :
    SmoothX hq (F * G) := fun x => (hF x).mul (hG x)

include hΩ in
lemma SmoothX.pullback {g : (Fin n → ℂ) → ℂ} (hg : ∀ z ∈ Ω, ContDiffAt ℝ ∞ g z) :
    SmoothX hq fun y => g (q y) := fun x =>
  (hg _ (q x).2).congr_of_eventuallyEq (lift_pullback hΩ hq g x)

include hΩ in
lemma SmoothX.opX {D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ} (hD : IsLocalOp D)
    (hDs : ∀ (G : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)), IsOpen V → ContDiffOn ℝ ∞ G V →
      ContDiffOn ℝ ∞ (D G) V)
    {F : X → ℂ} (hF : SmoothX hq F) : SmoothX hq (opX hq D F) := fun x => by
  obtain ⟨V, hVo, hxV, hV⟩ := hF.exists_contDiffOn hΩ hq x
  exact ((hDs _ V hVo hV).contDiffAt (hVo.mem_nhds hxV)).congr_of_eventuallyEq
    (lift_opX hΩ hq hD F x)

end RDom

end StableAdams.EtaleHomotopyType
