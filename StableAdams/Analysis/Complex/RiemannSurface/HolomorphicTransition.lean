module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Holomorphic transition maps of one-dimensional complex charts

For the model `𝓘(ℂ)` (`modelWithCornersSelf ℂ ℂ`):

* `mem_contDiffGroupoid_iff_self`: an open partial homeomorphism of `ℂ` lies in `contDiffGroupoid n 𝓘(ℂ)`
  iff it and its inverse are `C^n` on their sources;
* `differentiableOn_of_mem_groupoid`: elements of `contDiffGroupoid ω 𝓘(ℂ)` are complex differentiable on
  their source;
* `deriv_ne_zero_of_mem_groupoid`: and have nonvanishing derivative there;
* `differentiableOn_symm_of_deriv_ne_zero`: the inverse of an open partial homeomorphism of `ℂ`,
  complex differentiable with nonvanishing derivative on its source, is complex differentiable on its
  target (one-variable inverse function theorem, `OpenPartialHomeomorph.hasDerivAt_symm`);
* `mem_groupoid_of_differentiableOn`: a partial homeomorphism complex differentiable on its source,
  whose inverse is complex differentiable on its target, lies in `contDiffGroupoid n 𝓘(ℂ)` for every `n`.
-/

open Topology Set
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma mem_contDiffGroupoid_iff_self {n : ℕ∞ω} (e : OpenPartialHomeomorph ℂ ℂ) :
    e ∈ contDiffGroupoid n 𝓘(ℂ) ↔ ContDiffOn ℂ n e e.source ∧ ContDiffOn ℂ n e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid]

lemma differentiableOn_of_mem_groupoid {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ contDiffGroupoid ω 𝓘(ℂ)) : DifferentiableOn ℂ e e.source :=
  ((mem_contDiffGroupoid_iff_self e).1 he).1.differentiableOn (by simp)

lemma differentiableOn_symm_of_mem_groupoid {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ contDiffGroupoid ω 𝓘(ℂ)) : DifferentiableOn ℂ e.symm e.target :=
  ((mem_contDiffGroupoid_iff_self e).1 he).2.differentiableOn (by simp)

lemma deriv_ne_zero_of_mem_groupoid {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ contDiffGroupoid ω 𝓘(ℂ)) {u : ℂ} (hu : u ∈ e.source) : deriv e u ≠ 0 := by
  have h1 : DifferentiableAt ℂ e u :=
    (differentiableOn_of_mem_groupoid he u hu).differentiableAt (e.open_source.mem_nhds hu)
  have hu' : e u ∈ e.target := e.map_source hu
  have h2 : DifferentiableAt ℂ e.symm (e u) :=
    (differentiableOn_symm_of_mem_groupoid he _ hu').differentiableAt (e.open_target.mem_nhds hu')
  have hcomp : HasDerivAt (e.symm ∘ e) (deriv e.symm (e u) * deriv e u) u :=
    h2.hasDerivAt.scomp_of_eq u h1.hasDerivAt rfl |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hid : HasDerivAt (e.symm ∘ e) 1 u := by
    have : e.symm ∘ e =ᶠ[𝓝 u] id :=
      Filter.eventually_of_mem (e.open_source.mem_nhds hu) fun y hy => e.left_inv hy
    exact (hasDerivAt_id u).congr_of_eventuallyEq this
  have := hcomp.unique hid
  intro h0
  rw [h0, mul_zero] at this
  exact zero_ne_one this

lemma differentiableOn_symm_of_deriv_ne_zero (e : OpenPartialHomeomorph ℂ ℂ)
    (hd : DifferentiableOn ℂ e e.source) (hne : ∀ u ∈ e.source, deriv e u ≠ 0) :
    DifferentiableOn ℂ e.symm e.target := by
  intro a ha
  have hs : e.symm a ∈ e.source := e.map_target ha
  have hda : DifferentiableAt ℂ e (e.symm a) := (hd _ hs).differentiableAt (e.open_source.mem_nhds hs)
  exact (e.hasDerivAt_symm ha (hne _ hs) hda.hasDerivAt).differentiableAt.differentiableWithinAt

lemma mem_groupoid_of_differentiableOn {n : ℕ∞ω} (e : OpenPartialHomeomorph ℂ ℂ)
    (hd : DifferentiableOn ℂ e e.source) (hd' : DifferentiableOn ℂ e.symm e.target) :
    e ∈ contDiffGroupoid n 𝓘(ℂ) :=
  (mem_contDiffGroupoid_iff_self e).2 ⟨hd.contDiffOn e.open_source, hd'.contDiffOn e.open_target⟩

end Artin

end StableAdams.EtaleHomotopyType
