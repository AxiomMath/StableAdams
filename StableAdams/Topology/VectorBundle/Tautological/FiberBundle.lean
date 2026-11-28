module

public import StableAdams.Topology.VectorBundle.Tautological.Basic
public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tautological range bundle as a Mathlib fibre bundle

* **`trivT V₀ : Bundle.Trivialization (Fin n → ℂ) (tautProjC n N)`**: the polar chart trivialization of the range
  bundle `Taut n N → G(n,N)` in Mathlib's sense, with base set the chart (`trivT_baseSet`), fibre coordinate
  `sec(P)ᴴ v` (`trivT_apply_of_mem`), fibrewise linear (`trivT_add`, `trivT_smul`);
* `locallyTrivialT`: every point of `G(n,N)` lies in the base set of such a trivialization.
-/

noncomputable section

open Matrix Topology Set

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-- The range-bundle projection as a bundled continuous map. -/
def tautProjC (n N : ℕ) : C(Taut n N, Grass n N) := ⟨tautProj, continuous_tautProj⟩

variable (V₀ : Frame n N)

open Classical in
/-- The total fibre coordinate of the chart (`0` off the chart). -/
def tFibT (p : Taut n N) : Fin n → ℂ :=
  if h : tautProj p ∈ chart V₀ then (tSec V₀ ⟨p, h⟩).2 else 0

open Classical in
/-- The total inverse of the chart. -/
def tInvT (q : Grass n N × (Fin n → ℂ)) : Taut n N :=
  if h : q.1 ∈ chart V₀ then tautMap (sec V₀ ⟨q.1, h⟩, q.2) else tautMap (V₀, q.2)

theorem tFibT_of_mem (p : Taut n N) (h : tautProj p ∈ chart V₀) : tFibT V₀ p = (tSec V₀ ⟨p, h⟩).2 := by
  simp only [tFibT, h, ↓reduceDIte]

theorem tInvT_of_mem (q : Grass n N × (Fin n → ℂ)) (h : q.1 ∈ chart V₀) :
    tInvT V₀ q = tautMap (sec V₀ ⟨q.1, h⟩, q.2) := by
  simp only [tInvT, h, ↓reduceDIte]

theorem tautProj_tInvT (q : Grass n N × (Fin n → ℂ)) (h : q.1 ∈ chart V₀) : tautProj (tInvT V₀ q) = q.1 := by
  rw [tInvT_of_mem V₀ q h, tautProj_tautMap, q_sec]

theorem tInvT_tFibT (p : Taut n N) (h : tautProj p ∈ chart V₀) : tInvT V₀ (tautProj p, tFibT V₀ p) = p := by
  rw [tInvT_of_mem V₀ (tautProj p, tFibT V₀ p) h, tFibT_of_mem V₀ p h]
  have e : ((sec V₀ ⟨tautProj p, h⟩, (tSec V₀ ⟨p, h⟩).2) : Frame n N × (Fin n → ℂ)) = tSec V₀ ⟨p, h⟩ := rfl
  rw [e]
  exact tautMap_tSec V₀ ⟨p, h⟩

theorem tFibT_tInvT (q : Grass n N × (Fin n → ℂ)) (h : q.1 ∈ chart V₀) : tFibT V₀ (tInvT V₀ q) = q.2 := by
  have hm : tautProj (tInvT V₀ q) ∈ chart V₀ := by rw [tautProj_tInvT V₀ q h]; exact h
  rw [tFibT_of_mem V₀ (tInvT V₀ q) hm]
  have hb : tBase V₀ ⟨tInvT V₀ q, hm⟩ = ⟨q.1, h⟩ := Subtype.ext (tautProj_tInvT V₀ q h)
  change (sec V₀ (tBase V₀ ⟨tInvT V₀ q, hm⟩)).1ᴴ *ᵥ (tInvT V₀ q).1.2 = q.2
  rw [hb, tInvT_of_mem V₀ q h]
  exact frame_cancel _ _

theorem continuous_restrict_toFunT :
    Continuous fun p : TOver V₀ => (tautProj p.1, tFibT V₀ p.1) := by
  have : (fun p : TOver V₀ => (tautProj p.1, tFibT V₀ p.1)) = fun p => (tautProj p.1, (tSec V₀ p).2) := by
    funext p; rw [tFibT_of_mem V₀ p.1 p.2]
  rw [this]
  exact (continuous_tautProj.comp continuous_subtype_val).prodMk (continuous_snd.comp (continuous_tSec V₀))

theorem continuous_restrict_invFunT :
    Continuous fun q : ↥(chart V₀ ×ˢ (univ : Set (Fin n → ℂ))) => tInvT V₀ q.1 := by
  have : (fun q : ↥(chart V₀ ×ˢ (univ : Set (Fin n → ℂ))) => tInvT V₀ q.1) =
      fun q => tautMap (sec V₀ ⟨q.1.1, q.2.1⟩, q.1.2) := by
    funext q; exact tInvT_of_mem V₀ q.1 q.2.1
  rw [this]
  exact continuous_tautMap.comp (((continuous_sec V₀).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk (continuous_snd.comp continuous_subtype_val))

/-- **The polar chart trivialization of the range bundle.** -/
def trivT : Bundle.Trivialization (Fin n → ℂ) (tautProjC n N) where
  toFun p := (tautProj p, tFibT V₀ p)
  invFun := tInvT V₀
  source := tautProj ⁻¹' chart V₀
  target := chart V₀ ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' q hq := by
    show tautProj (tInvT V₀ q) ∈ chart V₀
    rw [tautProj_tInvT V₀ q hq.1]; exact hq.1
  left_inv' p hp := tInvT_tFibT V₀ p hp
  right_inv' q hq := Prod.ext (tautProj_tInvT V₀ q hq.1) (tFibT_tInvT V₀ q hq.1)
  open_source := isOpen_tOver V₀
  open_target := (isOpen_chart V₀).prod isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_restrict_toFunT V₀
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_restrict_invFunT V₀
  baseSet := chart V₀
  open_baseSet := isOpen_chart V₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem trivT_baseSet : (trivT V₀).baseSet = chart V₀ := rfl

/-- The fibre coordinate is `sec(P)ᴴ v`. -/
theorem trivT_apply_of_mem (p : Taut n N) (h : tautProj p ∈ chart V₀) :
    trivT V₀ p = (tautProj p, (sec V₀ ⟨tautProj p, h⟩).1ᴴ *ᵥ p.1.2) := by
  change (tautProj p, tFibT V₀ p) = _
  rw [tFibT_of_mem V₀ p h]
  rfl

/-- **Fibrewise linearity**: additivity of the fibre coordinate. -/
theorem trivT_add (p q : Taut n N) (h : tautProj p ∈ chart V₀) (hpq : tautProj q = tautProj p)
    (r : Taut n N) (hr : tautProj r = tautProj p) (hv : r.1.2 = p.1.2 + q.1.2) :
    (trivT V₀ r).2 = (trivT V₀ p).2 + (trivT V₀ q).2 := by
  have hq : tautProj q ∈ chart V₀ := hpq ▸ h
  have hr' : tautProj r ∈ chart V₀ := hr ▸ h
  rw [trivT_apply_of_mem V₀ r hr', trivT_apply_of_mem V₀ p h, trivT_apply_of_mem V₀ q hq]
  simp only
  rw [sec_congr V₀ (Subtype.ext hr : (⟨tautProj r, hr'⟩ : Chart V₀) = ⟨tautProj p, h⟩),
    sec_congr V₀ (Subtype.ext hpq : (⟨tautProj q, hq⟩ : Chart V₀) = ⟨tautProj p, h⟩), hv, mulVec_add]

/-- **Fibrewise linearity**: homogeneity of the fibre coordinate. -/
theorem trivT_smul (p : Taut n N) (h : tautProj p ∈ chart V₀) (c : ℂ) (r : Taut n N) (hr : tautProj r = tautProj p)
    (hv : r.1.2 = c • p.1.2) : (trivT V₀ r).2 = c • (trivT V₀ p).2 := by
  have hr' : tautProj r ∈ chart V₀ := hr ▸ h
  rw [trivT_apply_of_mem V₀ r hr', trivT_apply_of_mem V₀ p h]
  simp only
  rw [sec_congr V₀ (Subtype.ext hr : (⟨tautProj r, hr'⟩ : Chart V₀) = ⟨tautProj p, h⟩), hv, mulVec_smul]

/-- **Local triviality of the range bundle.** -/
theorem locallyTrivialT (P : Grass n N) : ∃ V₀ : Frame n N, P ∈ (trivT V₀).baseSet := by
  obtain ⟨V₀, hV₀⟩ := q_surjective P
  exact ⟨V₀, hV₀ ▸ mem_chart_self V₀⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
