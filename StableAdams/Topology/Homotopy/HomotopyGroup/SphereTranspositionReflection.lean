module

public import StableAdams.Topology.Homotopy.HomotopyGroup.SmashFactorHomotopy
public import StableAdams.Topology.Homotopy.HomotopyGroup.SphereRotation
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A coordinate transposition of the native sphere is homotopic to a coordinate reflection

On `C_t^{∧ι}` (`powObj C_t ι`, the realized sphere levels):

* `reflC i`: the reflection `t ↦ 1 - t` of the `i`-th circle coordinate (descended along the cube quotient);
* **`reindex_swap_eq`**: the actual coordinate transposition `powReindex (swap i j)` equals
  `reflC i ∘ swapRefl i j` (endpoint of the rotation);
* `reflRotHom`: hence a based homotopy `reflC i ≃ powReindex (swap i j)` rel the base point.
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.ReflSwap

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp
open StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot StableAdams.ConnectiveComplexKTheory.SymStab.SmashRot

variable {ι : Type} [Finite ι] [DecidableEq ι] [Nonempty ι] (i j : ι)

/-- Reflection of the `i`-th cube coordinate. -/
def reflY (y : ι → I) : ι → I := Function.update y i (σ (y i))

omit [Finite ι] [Nonempty ι] in
lemma reflY_mem_boundary {y : ι → I} : reflY i y ∈ Cube.boundary ι ↔ y ∈ Cube.boundary ι := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    by_cases h : k = i
    · subst h
      simp only [reflY, Function.update_self] at hk
      rcases hk with hk | hk
      · right; rw [← symm_symm (y k), hk, symm_zero]
      · left; rw [← symm_symm (y k), hk, symm_one]
    · simpa [reflY, Function.update_of_ne h] using hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    by_cases h : k = i
    · subst h
      simp only [reflY, Function.update_self]
      rcases hk with hk | hk
      · right; rw [hk, symm_zero]
      · left; rw [hk, symm_one]
    · simpa [reflY, Function.update_of_ne h] using hk

lemma cubeQ_reflY_congr {y y' : ι → I} (h : cubeQ y = cubeQ y') :
    cubeQ (reflY i y) = cubeQ (reflY i y') := by
  rcases (cubeQ_eq_iff y y').1 h with h | ⟨hy, hy'⟩
  · rw [h]
  · exact (cubeQ_eq_iff _ _).2
      (Or.inr ⟨(reflY_mem_boundary i).2 hy, (reflY_mem_boundary i).2 hy'⟩)

/-- The descended reflection. -/
def reflQ (z : powObj Cir ι) : powObj Cir ι :=
  cubeQ (reflY i (Function.surjInv (cubeQ_surjective (ι := ι)) z))

lemma reflQ_cubeQ (y : ι → I) : reflQ i (cubeQ y) = cubeQ (reflY i y) :=
  cubeQ_reflY_congr i (Function.surjInv_eq cubeQ_surjective (cubeQ y))

omit [Finite ι] [Nonempty ι] in
lemma continuous_reflY : Continuous (reflY (ι := ι) i) := by
  refine continuous_pi fun k => ?_
  by_cases h : k = i
  · subst h
    have e : (fun y : ι → I => reflY k y k) = fun y => σ (y k) := by
      funext y; simp [reflY]
    rw [e]; exact continuous_symm.comp (continuous_apply k)
  · have e : (fun y : ι → I => reflY i y k) = fun y => y k := by
      funext y; simp [reflY, Function.update_of_ne h]
    rw [e]; exact continuous_apply k

lemma continuous_reflQ : Continuous (reflQ (ι := ι) i) := by
  refine isQuotientMap_cubeQ.continuous_iff.2 ?_
  have e : reflQ i ∘ cubeQ = fun y => cubeQ (reflY (ι := ι) i y) := funext (reflQ_cubeQ i)
  rw [e]
  exact continuous_cubeQ.comp (continuous_reflY i)

/-- **The reflection of the `i`-th circle coordinate.** -/
def reflC : C(powObj Cir ι, powObj Cir ι) := ⟨reflQ i, continuous_reflQ i⟩

lemma reflC_pt : reflC i (powObj Cir ι).pt = (powObj Cir ι).pt := by
  obtain ⟨y, hy⟩ := cubeQ_surjective ((powObj Cir ι).pt)
  have hb := (cubeQ_eq_pt_iff y).1 hy
  have h : reflQ i (cubeQ y) = (powObj Cir ι).pt := by
    rw [reflQ_cubeQ, cubeQ_eq_pt_iff]; exact (reflY_mem_boundary i).2 hb
  rw [hy] at h
  exact h

lemma reindex_cubeQ (e : ι ≃ ι) (y : ι → I) :
    (powReindex Cir e) (cubeQ y) = cubeQ (y ∘ e.symm) := powReindex_mk _ _

variable (hij : i ≠ j)

/-- **The coordinate transposition is the reflection after the rotation endpoint.** -/
theorem reindex_swap_eq (z : powObj Cir ι) :
    (powReindex Cir (Equiv.swap i j)) z = reflC i (swapRefl i j hij z) := by
  obtain ⟨y, rfl⟩ := cubeQ_surjective z
  change _ = reflQ i (swapRefl i j hij (cubeQ y))
  rw [reindex_cubeQ, swapRefl_cubeQ i j hij, reflQ_cubeQ]
  congr 1
  funext k
  simp only [reflY, swapReflY, Function.comp_apply, Equiv.symm_swap]
  by_cases hi : k = i
  · subst hi; simp [Equiv.swap_apply_left]
  · by_cases hj : k = j
    · subst hj; simp [swapReflY, Equiv.swap_apply_right, hi]
    · simp [swapReflY, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

/-- The transposition as a continuous map. -/
def swapC : C(powObj Cir ι, powObj Cir ι) := PtCGWH.Hom.toFun (powReindex Cir (Equiv.swap i j))

lemma swapC_eq : swapC i j = (reflC i).comp (swapRefl i j hij) :=
  ContinuousMap.ext (reindex_swap_eq i j hij)

/-- **A based homotopy from the reflection to the transposition.** -/
def reflRotHom : (reflC i).HomotopyRel (swapC i j) {(powObj Cir ι).pt} where
  toFun p := reflC i (rotHomP i j hij p)
  continuous_toFun := (reflC i).continuous.comp (rotHomP i j hij).continuous
  map_zero_left z := by
    change reflC i (rotHomP i j hij (0, z)) = reflC i z
    rw [ContinuousMap.HomotopyWith.apply_zero]; rfl
  map_one_left z := by
    change reflC i (rotHomP i j hij (1, z)) = swapC i j z
    rw [ContinuousMap.HomotopyWith.apply_one, swapC_eq i j hij]; rfl
  prop' t z hz := by
    obtain rfl := Set.mem_singleton_iff.mp hz
    change reflC i (rotHomP i j hij (t, _)) = reflC i _
    rw [ContinuousMap.HomotopyRel.eq_fst (rotHomP i j hij) t (Set.mem_singleton _)]
    rfl

variable {B₀ : Type} [TopologicalSpace B₀] (c₀ : B₀)

omit [Nonempty ι] in
/-- If reflecting target coordinate `i` agrees with reflecting source coordinate `s`, the reflection
acts as inversion. -/
theorem leftMap_refl_eq_inv {N : Type*} [DecidableEq N] [Nonempty N] [Nonempty ι] (s : N)
    (p : Ω^ N (TopSmash (powObj Cir ι).pt c₀) (smashBase _ c₀))
    (hp : ∀ t, leftMap c₀ (reflC i) (reflC_pt i) (p t) =
      p (fun k => if k = s then σ (t s) else t k)) :
    CubeSwap.cls (basedLoopMap (leftMap c₀ (reflC i) (reflC_pt i)) (leftMap_base c₀ _ _) p) =
      (CubeSwap.cls p)⁻¹ := by
  have h : basedLoopMap (leftMap c₀ (reflC i) (reflC_pt i)) (leftMap_base c₀ _ _) p =
      GenLoop.symmAt s p := by
    apply GenLoop.ext
    intro t
    rw [GenLoop.symmAt, GenLoop.coe_copy]
    exact hp t
  rw [h]
  exact (HomotopyGroup.inv_spec (i := s) (p := p)).symm

end StableAdams.ConnectiveComplexKTheory.SymStab.ReflSwap
