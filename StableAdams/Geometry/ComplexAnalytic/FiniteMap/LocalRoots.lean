module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Complex.Basic
import all Mathlib.Analysis.Calculus.Implicit
import all Mathlib.Topology.Defs.Filter
import all Mathlib.Data.Analysis.Topology
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Local root functions of an equation with nonvanishing `T`-derivative

For `F : G × ℂ → ℂ` (`G` a complex Banach space) strictly differentiable at `(y₀, T₀)` with
`L (0, 1) ≠ 0`, where `L` is the derivative:

* `implicitData`: the implicit function data for the pair `(F, Prod.fst)`;
* `exists_local_root`: there is a function `r`, continuous near `y₀`, with `r y₀ = T₀` and
  `F (y, r y) = F (y₀, T₀)` near `y₀`;
* `differentiableAt_of_implicit'`: every function continuous at `y₀`, with value `T₀` there and
  solving the equation near `y₀`, is complex differentiable at `y₀`.
-/

noncomputable section

open Filter Topology

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The implicit function data of `(F, Prod.fst)`. -/
def implicitData {F : G × ℂ → ℂ} {L : G × ℂ →L[ℂ] ℂ} {y₀ : G} {T₀ : ℂ}
    (hF : HasStrictFDerivAt F L (y₀, T₀)) (hL : L (0, 1) ≠ 0) : ImplicitFunctionData ℂ (G × ℂ) ℂ G where
  leftFun := F
  leftDeriv := L
  rightFun := Prod.fst
  rightDeriv := ContinuousLinearMap.fst ℂ G ℂ
  pt := (y₀, T₀)
  hasStrictFDerivAt_leftFun := hF
  hasStrictFDerivAt_rightFun := hasStrictFDerivAt_fst
  range_leftDeriv := by
    refine eq_top_iff.2 fun s _ => ⟨(0, s / L (0, 1)), ?_⟩
    have : ((0 : G), s / L (0, 1)) = (s / L (0, 1)) • ((0 : G), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_smul, smul_eq_mul]
    change s / L (0, 1) * L (0, 1) = s
    exact div_mul_cancel₀ s hL
  range_rightDeriv := LinearMap.range_eq_top.2 fun a => ⟨(a, 0), rfl⟩
  isCompl_ker := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro ⟨a, b⟩ h1 h2
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_fst'] at h1 h2
      subst h2
      have : ((0 : G), b) = b • ((0 : G), (1 : ℂ)) := by ext <;> simp
      rw [this, map_smul, smul_eq_mul] at h1
      have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right hL
      simp [hb]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, b⟩ -
      set b' : ℂ := -(L (a, 0)) / L (0, 1)
      have hdecomp : ((a, b) : G × ℂ) = (a, b') + (0, b - b') := by ext <;> simp
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        have : ((a, b') : G × ℂ) = (a, 0) + b' • ((0 : G), (1 : ℂ)) := by ext <;> simp
        rw [this, map_add, map_smul, smul_eq_mul]
        change L (a, 0) + b' * L (0, 1) = 0
        simp only [b', div_mul_cancel₀ _ hL]
        ring
      · simp

/-- **Continuous solutions are holomorphic.** -/
theorem differentiableAt_of_implicit' {F : G × ℂ → ℂ} {L : G × ℂ →L[ℂ] ℂ} {y₀ : G} {T₀ : ℂ}
    (hF : HasStrictFDerivAt F L (y₀, T₀)) (hL : L (0, 1) ≠ 0) {r : G → ℂ}
    (hr : ContinuousAt r y₀) (hr0 : r y₀ = T₀) (hzero : ∀ᶠ y in 𝓝 y₀, F (y, r y) = F (y₀, T₀)) :
    DifferentiableAt ℂ r y₀ := by
  let φ := implicitData hF hL
  have hT : Tendsto (fun y => (y, r y)) (𝓝 y₀) (𝓝 (y₀, T₀)) := by
    rw [← hr0]; exact (continuousAt_id.prodMk hr).tendsto
  have hev : ∀ᶠ y in 𝓝 y₀, φ.implicitFunction (F (y₀, T₀)) y = (y, r y) := by
    filter_upwards [hT.eventually φ.leftFun_eq_iff_implicitFunction, hzero] with y h1 h2
    exact h1.1 h2
  have hd : DifferentiableAt ℂ (φ.implicitFunction (F (y₀, T₀))) y₀ :=
    φ.differentiableAt_implicitFunction
  have hd2 : DifferentiableAt ℂ (fun y => (φ.implicitFunction (F (y₀, T₀)) y).2) y₀ :=
    (ContinuousLinearMap.snd ℂ G ℂ).differentiableAt.comp y₀ hd
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  rw [hy]

/-- **Local root functions.** -/
theorem exists_local_root {F : G × ℂ → ℂ} {L : G × ℂ →L[ℂ] ℂ} {y₀ : G} {T₀ : ℂ}
    (hF : HasStrictFDerivAt F L (y₀, T₀)) (hL : L (0, 1) ≠ 0) :
    ∃ r : G → ℂ, r y₀ = T₀ ∧ (∀ᶠ y in 𝓝 y₀, ContinuousAt r y) ∧
      ∀ᶠ y in 𝓝 y₀, F (y, r y) = F (y₀, T₀) := by
  let φ := implicitData hF hL
  set ψ := φ.implicitFunction (F (y₀, T₀))
  refine ⟨fun y => (ψ y).2, ?_, ?_, ?_⟩
  · have h1 : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
      φ.implicitFunction_apply_image.self_of_nhds
    exact congrArg Prod.snd h1
  · -- continuity of the local inverse
    have htgt : ∀ᶠ y in 𝓝 y₀, (F (y₀, T₀), y) ∈ φ.toOpenPartialHomeomorph.target := by
      have hmem := φ.map_pt_mem_toOpenPartialHomeomorph_target
      have hopen := φ.toOpenPartialHomeomorph.open_target.mem_nhds hmem
      have hc : Continuous fun y : G => (F (y₀, T₀), y) := by fun_prop
      have := hc.continuousAt (x := y₀) |>.preimage_mem_nhds (by exact hopen)
      exact this
    filter_upwards [htgt] with y hy
    have hcs : ContinuousAt φ.toOpenPartialHomeomorph.symm (F (y₀, T₀), y) :=
      φ.toOpenPartialHomeomorph.continuousAt_symm hy
    have hc2 : Continuous fun y : G => (F (y₀, T₀), y) := by fun_prop
    exact continuous_snd.continuousAt.comp (hcs.comp hc2.continuousAt)
  · have := φ.leftFun_implicitFunction_eq_leftFun
    have hT : Tendsto (fun y : G => (y, T₀)) (𝓝 y₀) (𝓝 (y₀, T₀)) := by
      exact (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hT.eventually this, hT.eventually φ.rightFun_implicitFunction_eq_rightFun]
      with y h1 h2
    change φ.leftFun (φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun (y, T₀))) = φ.leftFun φ.pt at h1
    change φ.rightFun (φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun (y, T₀))) = φ.rightFun (y, T₀) at h2
    have hψ : ψ y = (y, (ψ y).2) := by
      ext
      · exact h2
      · rfl
    change F (y, (ψ y).2) = F (y₀, T₀)
    rw [← hψ]
    exact h1

end AnalyticLocal

end StableAdams.EtaleHomotopyType
