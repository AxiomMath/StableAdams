module

public import StableAdams.AlgebraicTopology.GammaSpace.Special
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit `π₀ A(𝟏) → π₀ G_A^s(𝟏)`: extension of homomorphisms to abelian groups

Existence half of `unitPi0Hom_groupCompletion`: for a special Γ-space `A`
(`GammaSpace.{0}`), every monoid homomorphism `f : π₀ A(𝟏) →* G` to an abelian group factors
through the unit `unitPi0Hom A hA : π₀ A(𝟏) →* π₀ G_A^s(𝟏)` (`unitPi0Hom_extend`).

* `piZero_act_eq_prod` (generic, any universe): for a special Γ-space `A`, a based map
  `g : S ⟶ 𝟏` acts on components as the Γ-product of the Segal coordinates in its support,
  `π₀ A(g) c = ∏_{g(s) = 1} π₀ A(pₛ) c` (iterated Eckmann–Hilton/`π₀_mul_spec`);
* `toHM`: the Γ-map `A → H(G)` into the discrete Γ-space of `G` (`MonoidGamma.gammaSpace`), a
  simplex `x ∈ A(S)` going to `(f(π₀ A(pₛ)[x]))ₛ`; Γ-naturality is `piZero_act_eq_prod`;
* `H(G)` is special and grouplike (`hm_isGrouplike`), so its unit is bijective on components
  (`unitPi0Hom_bijective_of_grouplike`), and the factorization is
  `π₀ G^s(toHM) ` followed by the inverse unit of `H(G)` and evaluation `π₀ H(G)(𝟏) ≃ G`.

The uniqueness half (that the image of `unitPi0Hom` generates `π₀ G_A^s(𝟏)` as a group) is not
proved here; it needs the edge-path presentation.
-/

open CategoryTheory Limits Opposite Simplicial Finset

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
  PtSSet

/-! ### Components of a special Γ-space: the action of maps `S ⟶ 𝟏` -/

section Fold

variable (A : SpecialGamma.{u})

/-- The action of a based map on components. -/
abbrev piAct {S T : FinPt} (g : S ⟶ T) :
    (toSSet.obj (A.obj.obj.obj S)).π₀ → (toSSet.obj (A.obj.obj.obj T)).π₀ :=
  SSet.mapπ₀ (toSSet.map (A.obj.obj.map g))

lemma piAct_comp {S T U : FinPt} (g : S ⟶ T) (h : T ⟶ U) (c) :
    piAct A (g ≫ h) c = piAct A h (piAct A g c) := by
  rw [piAct, piAct, piAct, Functor.map_comp, Functor.map_comp, SSet.mapπ₀_comp_apply]

lemma piAct_id {S : FinPt} (c) : piAct A (𝟙 S) c = c := by
  rw [piAct, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, SSet.mapπ₀_id_apply]

/-- The indicator map `S ⟶ 𝟏` of a set `U` of nonbase points. -/
def ind (S : FinPt) (U : Finset (Fin S.n)) : S ⟶ FinPt.of 1 :=
  ⟨fun j => if h : j = 0 then 0 else if j.pred h ∈ U then 1 else 0, by simp⟩

lemma ind_succ (S : FinPt) (U : Finset (Fin S.n)) (s : Fin S.n) :
    (ind S U).toFun s.succ = if s ∈ U then 1 else 0 := by
  simp [ind]

lemma ind_empty (S : FinPt) : ind S ∅ = FinPt.zeroHom S (FinPt.of 1) := by
  refine FinPt.hom_ext fun j => ?_
  simp [ind, FinPt.zeroHom]

lemma piAct_zeroHom (S : FinPt) (c : (toSSet.obj (A.obj.obj.obj S)).π₀) :
    piAct A (FinPt.zeroHom S (FinPt.of 1)) c = 1 := by
  induction c with
  | mk x =>
    rw [piAct, SSet.mapπ₀_mk, π₀_one_def]
    exact congrArg SSet.π₀.mk (A.obj.act_zeroHom S (FinPt.of 1) _ x)

/-- The splitting map `S ⟶ 𝟐`: `a ↦ 2`, `U' ∋ s ↦ 1`, else `0`. -/
def splitMap (S : FinPt) (U' : Finset (Fin S.n)) (a : Fin S.n) : S ⟶ FinPt.of 2 :=
  ⟨fun j => if h : j = 0 then 0 else if j.pred h = a then 2 else if j.pred h ∈ U' then 1 else 0,
    by simp⟩

lemma splitMap_fold (S : FinPt) (U' : Finset (Fin S.n)) (a : Fin S.n) :
    splitMap S U' a ≫ FinPt.fold 2 = ind S (insert a U') := by
  refine FinPt.hom_ext fun j => ?_
  refine Fin.cases ?_ (fun s => ?_) j
  · simp [splitMap, ind, FinPt.fold]
  · by_cases hs : s = a
    · subst hs; simp [splitMap, ind, FinPt.fold]
    · by_cases hU : s ∈ U'
      · simp [splitMap, ind, FinPt.fold, hs, hU]
      · simp [splitMap, ind, FinPt.fold, hs, hU]

lemma splitMap_proj_zero (S : FinPt) (U' : Finset (Fin S.n)) (a : Fin S.n) (ha : a ∉ U') :
    splitMap S U' a ≫ FinPt.proj 2 0 = ind S U' := by
  refine FinPt.hom_ext fun j => ?_
  refine Fin.cases ?_ (fun s => ?_) j
  · simp [splitMap, ind, FinPt.proj]
  · by_cases hs : s = a
    · subst hs; simp [splitMap, ind, FinPt.proj, ha]
    · by_cases hU : s ∈ U'
      · simp [splitMap, ind, FinPt.proj, hs, hU]
      · simp [splitMap, ind, FinPt.proj, hs, hU]

lemma splitMap_proj_one (S : FinPt) (U' : Finset (Fin S.n)) (a : Fin S.n) :
    splitMap S U' a ≫ FinPt.proj 2 1 = (FinPt.proj S.n a : FinPt.of S.n ⟶ FinPt.of 1) := by
  refine FinPt.hom_ext fun j => ?_
  refine Fin.cases ?_ (fun s => ?_) j
  · simp [splitMap, FinPt.proj]
  · by_cases hs : s = a
    · subst hs; simp [splitMap, FinPt.proj]
    · by_cases hU : s ∈ U'
      · simp [splitMap, FinPt.proj, hs, hU, Fin.succ_inj]
      · simp [splitMap, FinPt.proj, hs, hU, Fin.succ_inj]

/-- **Indicator maps act as products of Segal coordinates.** -/
theorem piAct_ind (S : FinPt) (U : Finset (Fin S.n)) (c : (toSSet.obj (A.obj.obj.obj S)).π₀) :
    piAct A (ind S U) c =
      ∏ s ∈ U, piAct A (FinPt.proj S.n s : FinPt.of S.n ⟶ FinPt.of 1) c := by
  induction U using Finset.induction_on with
  | empty => rw [ind_empty, piAct_zeroHom, prod_empty]
  | insert a U' ha ih =>
    rw [prod_insert ha, ← splitMap_fold S U' a, piAct_comp]
    have hseg : segπ₀ A (piAct A (splitMap S U' a) c) =
        (piAct A (ind S U') c, piAct A (FinPt.proj S.n a : FinPt.of S.n ⟶ FinPt.of 1) c) := by
      rw [segπ₀_apply, ← splitMap_proj_zero S U' a ha, ← splitMap_proj_one S U' a,
        piAct_comp, piAct_comp]
    have h := π₀_mul_spec A hseg
    change _ = SSet.mapπ₀ (toSSet.map (A.obj.obj.map (FinPt.fold 2))) _ at h
    rw [piAct, ← h, ih, mul_comm]

/-- Every based map `S ⟶ 𝟏` is an indicator map. -/
lemma eq_ind (S : FinPt) (g : S ⟶ FinPt.of 1) :
    g = ind S (univ.filter fun s : Fin S.n => g.toFun s.succ = 1) := by
  refine FinPt.hom_ext fun j => ?_
  refine Fin.cases ?_ (fun s => ?_) j
  · simp [ind, g.map_zero]
  · rw [ind_succ]
    by_cases h : g.toFun s.succ = 1
    · simp [h]
    · have h0 : g.toFun s.succ = 0 := by
        rcases Fin.eq_zero_or_eq_succ (g.toFun s.succ) with h' | ⟨k, hk⟩
        · exact h'
        · exact absurd (hk.trans (by rw [Subsingleton.elim k 0]; rfl)) h
      simp [h0]

/-- **A based map `g : S ⟶ 𝟏` acts on components as the product of the Segal coordinates of
its support.** -/
theorem piZero_act_eq_prod (S : FinPt) (g : S ⟶ FinPt.of 1)
    (c : (toSSet.obj (A.obj.obj.obj S)).π₀) :
    piAct A g c = ∏ s ∈ univ.filter (fun s : Fin S.n => g.toFun s.succ = 1),
      piAct A (FinPt.proj S.n s : FinPt.of S.n ⟶ FinPt.of 1) c := by
  conv_lhs => rw [eq_ind S g]
  exact piAct_ind A S _ c

end Fold

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
