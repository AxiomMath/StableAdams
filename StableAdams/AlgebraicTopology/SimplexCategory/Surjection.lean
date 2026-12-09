module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.Continuity
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancy
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Surjections `[m] ↠ [k]` as an index type

`Surj m` is the finite type of monotone surjections `f : [m] ↠ [k]` (all `k`), the index set of
the dual Dold–Kan decomposition of level `m` of a cosimplicial module.

* `Surj.comp σ j`: precomposition of `σ : [n] ↠ [k]` with the codegeneracy `σ_j : [n+1] ↠ [n]`
  (same `k`, definitionally);
* `Dset j`: the surjections `τ : [n+1] ↠ [k]` with `τ j = τ (j+1)`, i.e. those factoring through
  `σ_j` (`Surj.restrict`, `comp_restrict`, `restrict_comp`, `comp_mem_Dset`);
* `eq_idS_of_forall_not_mem`: a surjection factoring through no `σ_j` is the identity;
* `card_jumps_le`, **`le_sum_k_of_cover`**: if every `j` is a jump of some member of `S`, then
  `n + 1 ≤ Σ_{τ ∈ S} k_τ`.
-/

open CategoryTheory Simplicial

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

/-- A monotone surjection `[m] ↠ [k]`. -/
@[ext]
structure Surj (m : ℕ) where
  /-- The target `[k]`. -/
  k : ℕ
  /-- The map. -/
  f : Fin (m + 1) → Fin (k + 1)
  mono : Monotone f
  surj : Function.Surjective f

namespace Surj

variable {m : ℕ}

lemma f_zero (τ : Surj m) : τ.f 0 = 0 := by
  obtain ⟨i, hi⟩ := τ.surj 0
  exact le_antisymm (hi ▸ τ.mono (Fin.zero_le i)) (Fin.zero_le _)

lemma k_le (τ : Surj m) : τ.k ≤ m := by
  have := Fintype.card_le_of_surjective τ.f τ.surj
  simp only [Fintype.card_fin] at this
  omega

lemma f_last (τ : Surj m) : τ.f (Fin.last m) = Fin.last τ.k := by
  obtain ⟨i, hi⟩ := τ.surj (Fin.last τ.k)
  exact le_antisymm (Fin.le_last _) (hi ▸ τ.mono (Fin.le_last i))

lemma k_eq (τ : Surj m) : τ.k = (τ.f (Fin.last m)).val := by
  rw [f_last]; rfl

/-- The values of a surjection, bounded by `m`. -/
def vals (τ : Surj m) : Fin (m + 1) → Fin (m + 1) :=
  fun i => ⟨(τ.f i).val, by have := (τ.f i).isLt; have := τ.k_le; omega⟩

lemma vals_injective : Function.Injective (vals (m := m)) := by
  intro τ τ' h
  have hv : ∀ i, (τ.f i).val = (τ'.f i).val := fun i => congrArg Fin.val (congrFun h i)
  have hk : τ.k = τ'.k := calc
    τ.k = (τ.f (Fin.last m)).val := k_eq τ
    _ = (τ'.f (Fin.last m)).val := hv _
    _ = τ'.k := (k_eq τ').symm
  obtain ⟨k, f, mono, surj⟩ := τ
  obtain ⟨k', f', mono', surj'⟩ := τ'
  simp only at hk hv
  subst hk
  have : f = f' := funext fun i => Fin.ext (hv i)
  subst this
  rfl

instance : Finite (Surj m) := Finite.of_injective _ vals_injective

noncomputable instance : Fintype (Surj m) := Fintype.ofFinite _

noncomputable instance : DecidableEq (Surj m) := Classical.decEq _

/-- The identity surjection. -/
abbrev idS (m : ℕ) : Surj m := ⟨m, id, monotone_id, Function.surjective_id⟩

lemma σ_surjective {n : ℕ} (j : Fin (n + 1)) :
    Function.Surjective (SimplexCategory.σ j).toOrderHom :=
  SimplexCategory.epi_iff_surjective.1 inferInstance

/-- Precomposition with the codegeneracy `σ_j : [n+1] ↠ [n]`. -/
abbrev comp {n : ℕ} (σ : Surj n) (j : Fin (n + 1)) : Surj (n + 1) where
  k := σ.k
  f := σ.f ∘ (SimplexCategory.σ j).toOrderHom
  mono := σ.mono.comp (SimplexCategory.σ j).toOrderHom.monotone
  surj := σ.surj.comp (σ_surjective j)

@[simp] lemma comp_k {n : ℕ} (σ : Surj n) (j : Fin (n + 1)) : (σ.comp j).k = σ.k := rfl

lemma comp_f {n : ℕ} (σ : Surj n) (j : Fin (n + 1)) :
    (σ.comp j).f = σ.f ∘ (SimplexCategory.σ j).toOrderHom := rfl

end Surj

open Surj

/-! ### Factoring through a codegeneracy -/

section Factor

variable {n : ℕ}

/-- The surjections `τ : [n+1] ↠ [k]` with `τ j = τ (j+1)`. -/
noncomputable def Dset (j : Fin (n + 1)) : Finset (Surj (n + 1)) :=
  Finset.univ.filter fun τ => τ.f j.castSucc = τ.f j.succ

lemma mem_Dset {j : Fin (n + 1)} {τ : Surj (n + 1)} :
    τ ∈ Dset j ↔ τ.f j.castSucc = τ.f j.succ := by
  simp [Dset]

lemma σ_castSucc_eq_σ_succ (j : Fin (n + 1)) :
    (SimplexCategory.σ j).toOrderHom j.castSucc = (SimplexCategory.σ j).toOrderHom j.succ := by
  apply Fin.ext
  rw [StableAdams.ArithmeticFractureSquare.Reedy.σ_apply_val, StableAdams.ArithmeticFractureSquare.Reedy.σ_apply_val]
  simp

lemma comp_mem_Dset (σ : Surj n) (j : Fin (n + 1)) : σ.comp j ∈ Dset j := by
  rw [mem_Dset, comp_f, Function.comp_apply, Function.comp_apply, σ_castSucc_eq_σ_succ]

/-- Restriction along the coface `δ_{j+1}` of a surjection with `τ j = τ (j+1)`. -/
abbrev Surj.restrict (τ : Surj (n + 1)) (j : Fin (n + 1)) (h : τ ∈ Dset j) : Surj n where
  k := τ.k
  f := τ.f ∘ (SimplexCategory.δ j.succ).toOrderHom
  mono := τ.mono.comp (SimplexCategory.δ j.succ).toOrderHom.monotone
  surj := by
    intro v
    obtain ⟨i, rfl⟩ := τ.surj v
    by_cases hi : i = j.succ
    · subst hi
      refine ⟨(⟨j.val, j.isLt⟩ : Fin (n + 1)), ?_⟩
      have e : (SimplexCategory.δ j.succ).toOrderHom (⟨j.val, j.isLt⟩ : Fin (n + 1)) =
          j.castSucc := by
        apply Fin.ext; rw [StableAdams.ArithmeticFractureSquare.Reedy.δ_apply_val]; simp
      simp only [Function.comp_apply, e]
      exact mem_Dset.1 h
    · have hne : i.val ≠ j.val + 1 := fun e => hi (Fin.ext e)
      have hlt : (if i.val < j.val + 1 then i.val else i.val - 1) < n + 1 := by
        have := i.isLt; split_ifs <;> omega
      refine ⟨⟨_, hlt⟩, ?_⟩
      have e : (SimplexCategory.δ j.succ).toOrderHom (⟨_, hlt⟩ : Fin (n + 1)) = i := by
        apply Fin.ext
        rw [StableAdams.ArithmeticFractureSquare.Reedy.δ_apply_val]
        simp only [Fin.val_succ]
        split_ifs <;> omega
      simp only [Function.comp_apply, e]

lemma comp_restrict (τ : Surj (n + 1)) (j : Fin (n + 1)) (h : τ ∈ Dset j) :
    (τ.restrict j h).comp j = τ := by
  have hj := mem_Dset.1 h
  ext
  · rfl
  · apply heq_of_eq
    funext i
    change τ.f ((SimplexCategory.δ j.succ).toOrderHom ((SimplexCategory.σ j).toOrderHom i)) =
      τ.f i
    by_cases hi : i = j.succ
    · subst hi
      have e : (SimplexCategory.δ j.succ).toOrderHom ((SimplexCategory.σ j).toOrderHom j.succ) =
          j.castSucc := by
        apply Fin.ext
        rw [StableAdams.ArithmeticFractureSquare.Reedy.δ_apply_val, StableAdams.ArithmeticFractureSquare.Reedy.σ_apply_val]
        simp
      rw [e, hj]
    · congr 1
      apply Fin.ext
      rw [StableAdams.ArithmeticFractureSquare.Reedy.δ_apply_val, StableAdams.ArithmeticFractureSquare.Reedy.σ_apply_val]
      have : i.val ≠ j.val + 1 := fun e => hi (Fin.ext e)
      have := i.isLt
      simp only [Fin.val_succ, SimplexCategory.len_mk] at *
      split_ifs <;> omega

end Factor

/-! ### Jumps -/

section Jumps

variable {n : ℕ}

lemma step_le (τ : Surj (n + 1)) (j : Fin (n + 1)) :
    (τ.f j.succ).val ≤ (τ.f j.castSucc).val + 1 := by
  by_contra hcon
  push Not at hcon
  have hv : (τ.f j.castSucc).val + 1 < τ.k + 1 := by have := (τ.f j.succ).isLt; omega
  obtain ⟨i, hi⟩ := τ.surj ⟨(τ.f j.castSucc).val + 1, hv⟩
  rcases le_or_gt i.val j.val with h | h
  · have : τ.f i ≤ τ.f j.castSucc := τ.mono (Fin.le_def.2 (by simpa using h))
    rw [hi, Fin.le_def] at this
    simp at this
  · have : τ.f j.succ ≤ τ.f i := τ.mono (Fin.le_def.2 (by simp; omega))
    rw [hi, Fin.le_def] at this
    simp at this
    omega

/-- A surjection factoring through no codegeneracy is the identity. -/
lemma eq_idS_of_forall_not_mem (τ : Surj (n + 1)) (h : ∀ j, τ ∉ Dset j) : τ = idS (n + 1) := by
  have hstep : ∀ j : Fin (n + 1), (τ.f j.succ).val = (τ.f j.castSucc).val + 1 := by
    intro j
    have h1 := step_le τ j
    have h2 : τ.f j.castSucc ≤ τ.f j.succ := τ.mono (Fin.castSucc_le_succ j)
    have h3 : τ.f j.castSucc ≠ τ.f j.succ := fun e => h j (mem_Dset.2 e)
    rw [Fin.le_def] at h2
    have : (τ.f j.castSucc).val ≠ (τ.f j.succ).val := fun e => h3 (Fin.ext e)
    omega
  have hval : ∀ i : Fin (n + 2), (τ.f i).val = i.val := by
    intro i
    induction i using Fin.induction with
    | zero => rw [f_zero]; rfl
    | succ j ih => rw [hstep j, ih]; simp
  have hk : τ.k = n + 1 := by rw [k_eq, hval]; rfl
  obtain ⟨k, f, mono, surj⟩ := τ
  simp only at hk hval
  subst hk
  have : f = id := funext fun i => Fin.ext (hval i)
  subst this
  rfl

/-- The jumps of a surjection. -/
noncomputable def jumps (τ : Surj (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j => τ ∉ Dset j

lemma card_jumps_le (τ : Surj (n + 1)) : (jumps τ).card ≤ τ.k := by
  have hinj : Set.InjOn (fun j : Fin (n + 1) => τ.f j.succ) (jumps τ) := by
    intro j hj j' hj' he
    simp only at he
    have hj1 : τ.f j.castSucc ≠ τ.f j.succ := fun e => (Finset.mem_filter.1 hj).2 (mem_Dset.2 e)
    have hj1' : τ.f j'.castSucc ≠ τ.f j'.succ :=
      fun e => (Finset.mem_filter.1 hj').2 (mem_Dset.2 e)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have a1 : τ.f j.succ ≤ τ.f j'.castSucc := τ.mono (by
        rw [Fin.le_def]; simp; exact hlt)
      have a2 : τ.f j'.castSucc ≤ τ.f j'.succ := τ.mono (Fin.castSucc_le_succ j')
      rw [he] at a1
      exact hj1' (le_antisymm a2 a1)
    · have a1 : τ.f j'.succ ≤ τ.f j.castSucc := τ.mono (by
        rw [Fin.le_def]; simp; exact hlt)
      have a2 : τ.f j.castSucc ≤ τ.f j.succ := τ.mono (Fin.castSucc_le_succ j)
      rw [← he] at a1
      exact hj1 (le_antisymm a2 a1)
  have hmaps : Set.MapsTo (fun j : Fin (n + 1) => τ.f j.succ) (jumps τ)
      (Finset.univ.erase (0 : Fin (τ.k + 1))) := by
    intro j hj
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    intro h0
    have hj1 : τ.f j.castSucc ≠ τ.f j.succ := fun e => (Finset.mem_filter.1 hj).2 (mem_Dset.2 e)
    have a2 : τ.f j.castSucc ≤ τ.f j.succ := τ.mono (Fin.castSucc_le_succ j)
    rw [h0] at a2 hj1
    exact hj1 (le_antisymm a2 (Fin.zero_le _))
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **The covering count.** If every position `j` is a jump of some member of `S`, then
`n + 1 ≤ Σ_{τ ∈ S} k_τ`. -/
lemma le_sum_k_of_cover (S : Finset (Surj (n + 1))) (hS : ∀ j, ¬ S ⊆ Dset j) :
    n + 1 ≤ ∑ τ ∈ S, τ.k := by
  have hcov : (Finset.univ : Finset (Fin (n + 1))) ⊆ S.biUnion jumps := by
    intro j _
    obtain ⟨τ, hτS, hτD⟩ := Finset.not_subset.1 (hS j)
    exact Finset.mem_biUnion.2 ⟨τ, hτS, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτD⟩⟩
  calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := by simp
    _ ≤ (S.biUnion jumps).card := Finset.card_le_card hcov
    _ ≤ ∑ τ ∈ S, (jumps τ).card := Finset.card_biUnion_le
    _ ≤ ∑ τ ∈ S, τ.k := Finset.sum_le_sum fun τ _ => card_jumps_le τ

end Jumps

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
