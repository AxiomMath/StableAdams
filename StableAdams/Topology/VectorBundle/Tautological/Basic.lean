module

public import StableAdams.Topology.Grassmannian.FrameBundle
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tautological range bundle

* **`Taut n N = {(P, v) | P ∈ G(n,N), P v = v}`**, the range bundle, with continuous projection `tautProj`;
* the frame map **`tautMap : F(n,N) × ℂⁿ → Taut n N`**, `(V, x) ↦ (V Vᴴ, V x)`: continuous
  (`continuous_tautMap`) and lying over `q` (`tautProj_tautMap`);
* over the chart of a frame `V₀`, the map `tSec`, `(P, v) ↦ (sec P, sec(P)ᴴ v)`, is a continuous section
  of `tautMap` (`continuous_tSec`, `tautMap_tSec`).
-/

noncomputable section

open Matrix Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-- **The tautological range bundle** `{(P, v) | P ∈ G(n,N), P v = v}`. -/
def Taut (n N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ × (Fin N → ℂ)) := {p | p.1 ∈ Grass n N ∧ p.1 *ᵥ p.2 = p.2}

/-- The bundle projection. -/
def tautProj (p : Taut n N) : Grass n N := ⟨p.1.1, p.2.1⟩

theorem continuous_tautProj : Continuous (tautProj : Taut n N → Grass n N) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem frame_cancel (V : Frame n N) (x : Fin n → ℂ) : V.1ᴴ *ᵥ (V.1 *ᵥ x) = x := by
  rw [mulVec_mulVec, show V.1ᴴ * V.1 = 1 from V.2, one_mulVec]

theorem qMat_mulVec (V : Frame n N) (x : Fin n → ℂ) : qMat V.1 *ᵥ (V.1 *ᵥ x) = V.1 *ᵥ x := by
  rw [qMat, ← mulVec_mulVec, frame_cancel]

/-- **The frame map** `(V, x) ↦ (V Vᴴ, V x)`. -/
def tautMap (p : Frame n N × (Fin n → ℂ)) : Taut n N :=
  ⟨(qMat p.1.1, p.1.1 *ᵥ p.2), qMat_mem p.1.2, qMat_mulVec p.1 p.2⟩

theorem tautProj_tautMap (p : Frame n N × (Fin n → ℂ)) : tautProj (tautMap p) = q p.1 := rfl

theorem continuous_tautMap : Continuous (tautMap : Frame n N × (Fin n → ℂ) → Taut n N) :=
  ((continuous_qMat.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd)).subtype_mk _

/-! ### Local sections of the frame map -/

section Triv

variable (V₀ : Frame n N)

/-- The part of the range bundle over the chart. -/
abbrev TOver : Type := ↥(tautProj ⁻¹' chart V₀ : Set (Taut n N))

theorem isOpen_tOver : IsOpen (tautProj ⁻¹' chart V₀ : Set (Taut n N)) :=
  (isOpen_chart V₀).preimage continuous_tautProj

/-- The base point of a point over the chart. -/
def tBase (p : TOver V₀) : Chart V₀ := ⟨tautProj p.1, p.2⟩

theorem continuous_tBase : Continuous (tBase V₀) :=
  (continuous_tautProj.comp continuous_subtype_val).subtype_mk _

/-- The local section of `tautMap` over the chart: `(P, v) ↦ (sec P, sec(P)ᴴ v)`. -/
def tSec (p : TOver V₀) : Frame n N × (Fin n → ℂ) :=
  (sec V₀ (tBase V₀ p), (sec V₀ (tBase V₀ p)).1ᴴ *ᵥ p.1.1.2)

theorem continuous_tSec : Continuous (tSec V₀) :=
  ((continuous_sec V₀).comp (continuous_tBase V₀)).prodMk
    ((continuous_subtype_val.comp ((continuous_sec V₀).comp (continuous_tBase V₀))).matrix_conjTranspose.matrix_mulVec
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem tautMap_tSec (p : TOver V₀) : tautMap (tSec V₀ p) = p.1 := by
  have hq : qMat (sec V₀ (tBase V₀ p)).1 = p.1.1.1 := congrArg Subtype.val (q_sec V₀ (tBase V₀ p))
  refine Subtype.ext (Prod.ext hq ?_)
  change (sec V₀ (tBase V₀ p)).1 *ᵥ ((sec V₀ (tBase V₀ p)).1ᴴ *ᵥ p.1.1.2) = p.1.1.2
  rw [mulVec_mulVec, show (sec V₀ (tBase V₀ p)).1 * (sec V₀ (tBase V₀ p)).1ᴴ = qMat (sec V₀ (tBase V₀ p)).1 from rfl,
    hq, p.1.2.2]

end Triv

end StableAdams.ConnectiveComplexKTheory.KGeom
