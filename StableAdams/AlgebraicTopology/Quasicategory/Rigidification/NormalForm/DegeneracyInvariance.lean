module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.FlaggedSimplex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Splitting

@[expose] public section

/-!
# Degeneracy invariance of the normal form

* `normB_epi`: for every epi `ψ : ⦋n⦌ ⟶ ⦋n'⦌`, `normB (ψ^* σ, F) = normB (σ, ψ_* F)`;
* `normB_ep`: the same for every endpoint-preserving ordinal map (epi–mono factorization and
  `normB_restrict`).

This is the step using the uniqueness half of the Eilenberg–Zilber lemma.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

universe u

variable {K : SSet.{u}}

lemma top_push {n n' q : ℕ} (F : Fl n q) (ψ : ⦋n⦌ ⟶ ⦋n'⦌) (h0 hl) :
    (F.push ψ h0 hl).top = F.top.image ψ.toOrderHom := Fl.push_S _ _ _ _ _

lemma val_le_of_le {n : ℕ} {a b : Fin (n + 1)} (h : a ≤ b) : a.val ≤ b.val := h

/-- **Degeneracy invariance of the normal form.** -/
theorem normB_epi {q : ℕ} (n : ℕ) {n' : ℕ} (ψ : ⦋n⦌ ⟶ ⦋n'⦌) [Epi ψ] (σ : K _⦋n'⦌) (F : Fl n q) :
    normB n (K.map ψ.op σ) F = normB n' σ (F.push ψ (epi_zero ψ) (epi_last ψ)) := by
  induction n using Nat.strong_induction_on generalizing n' with
  | _ n ih =>
  have hψm : Monotone ψ.toOrderHom := ψ.toOrderHom.monotone
  have hn : (⦋n⦌ : SimplexCategory).len = n := rfl
  have hn' : (⦋n'⦌ : SimplexCategory).len = n' := rfl
  by_cases hU : F.top = Finset.univ
  · by_cases hJ : F.intJ.Nonempty
    · -- split at the first interior joint
      have hspec := F.jn_spec hJ
      set j₀ : Fin (n + 1) := F.jn hJ with hj₀
      set j' : Fin (n' + 1) := ψ.toOrderHom j₀ with hj'
      have hj'n : j'.val ≤ n' := Nat.le_of_lt_succ j'.isLt
      have hj₀v : j₀.val = (F.jn hJ).val := rfl
      have hl1 : (⦋j₀.val⦌ : SimplexCategory).len = j₀.val := rfl
      have hl2 : (⦋j'.val⦌ : SimplexCategory).len = j'.val := rfl
      have hl3 : (⦋n - j₀.val⦌ : SimplexCategory).len = n - j₀.val := rfl
      have hl4 : (⦋n' - j'.val⦌ : SimplexCategory).len = n' - j'.val := rfl
      have hj'mem : j' ∈ (F.push ψ (epi_zero ψ) (epi_last ψ)).bot := by
        change _ ∈ (Fl.push _ _ _ _).S 0
        rw [Fl.push_S]; exact Finset.mem_image_of_mem _ hspec.1
      rw [normB_J _ F hU hJ, normB_split n' σ _ j' (n' - j'.val) (by omega) hj'mem]
      -- the left restriction
      have hf₁ : ∀ t, ∃ s, (ivl 0 j'.val n' (by omega)).toOrderHom s =
          (ivl 0 j₀.val n (by omega) ≫ ψ).toOrderHom t := by
        intro t
        rw [ivl_range]
        refine ⟨Nat.zero_le _, ?_⟩
        rw [comp_apply']
        have : (ivl 0 j₀.val n (by omega)).toOrderHom t ≤ j₀ :=
          Fin.le_iff_val_le_val.2 (by rw [ivl_val]; have := t.isLt; change _ < j₀.val + 1 at this; omega)
        have := val_le_of_le (hψm this)
        omega
      obtain ⟨ψ₁, hψ₁⟩ := exists_factor (ivl 0 j'.val n' (by omega)) (ivl 0 j₀.val n (by omega) ≫ ψ) hf₁
      have hv₁ : ∀ t : Fin (j₀.val + 1),
          (ψ₁.toOrderHom t).val = (ψ.toOrderHom ⟨t.val, by have := t.isLt; omega⟩).val := fun t => by
        have := congrArg Fin.val (SimplexCategory.congr_toOrderHom_apply hψ₁ t)
        rw [comp_apply', ivl_val, comp_apply'] at this
        rw [zero_add] at this
        rw [this]
        congr 2
        exact Fin.ext (by rw [ivl_val]; simp)
      have : Epi ψ₁ := by
        rw [SimplexCategory.epi_iff_surjective]
        intro (s : Fin (j'.val + 1))
        obtain ⟨x, hx⟩ := surj_of_epi ψ (⟨s.val, by have := s.isLt; omega⟩ : Fin (n' + 1))
        by_cases hxj : x ≤ j₀
        · refine ⟨(⟨x.val, by have := val_le_of_le hxj; omega⟩ : Fin (j₀.val + 1)), Fin.ext ?_⟩
          rw [hv₁]; exact congrArg Fin.val hx
        · refine ⟨(Fin.last j₀.val : Fin (j₀.val + 1)), Fin.ext ?_⟩
          rw [hv₁]
          have h1 := val_le_of_le (hψm (le_of_lt (not_le.1 hxj)))
          rw [hx] at h1
          have h2 := s.isLt
          change j'.val ≤ s.val at h1
          change j'.val = s.val
          omega
      -- the right restriction
      have hf₂ : ∀ t, ∃ s, (ivl j'.val (n' - j'.val) n' (by omega)).toOrderHom s =
          (ivl j₀.val (n - j₀.val) n (by omega) ≫ ψ).toOrderHom t := by
        intro t
        rw [ivl_range]
        rw [comp_apply']
        refine ⟨?_, by have := (ψ.toOrderHom ((ivl j₀.val (n - j₀.val) n (by omega)).toOrderHom t)).isLt; omega⟩
        have : j₀ ≤ (ivl j₀.val (n - j₀.val) n (by omega)).toOrderHom t :=
          Fin.le_iff_val_le_val.2 (by rw [ivl_val]; omega)
        exact val_le_of_le (hψm this)
      obtain ⟨ψ₂, hψ₂⟩ := exists_factor (ivl j'.val (n' - j'.val) n' (by omega))
        (ivl j₀.val (n - j₀.val) n (by omega) ≫ ψ) hf₂
      have hv₂ : ∀ t : Fin (n - j₀.val + 1), j'.val + (ψ₂.toOrderHom t).val =
          (ψ.toOrderHom ⟨j₀.val + t.val, by have := t.isLt; omega⟩).val := fun t => by
        have := congrArg Fin.val (SimplexCategory.congr_toOrderHom_apply hψ₂ t)
        rw [comp_apply', ivl_val, comp_apply'] at this
        rw [this]; rfl
      have : Epi ψ₂ := by
        rw [SimplexCategory.epi_iff_surjective]
        intro (s : Fin (n' - j'.val + 1))
        obtain ⟨x, hx⟩ := surj_of_epi ψ (⟨j'.val + s.val, by have := s.isLt; omega⟩ : Fin (n' + 1))
        by_cases hxj : j₀ ≤ x
        · have hxl := val_le_of_le hxj
          have hxn := x.isLt
          refine ⟨(⟨x.val - j₀.val, by omega⟩ : Fin (n - j₀.val + 1)), Fin.ext ?_⟩
          have := hv₂ ⟨x.val - j₀.val, by omega⟩
          have hxv : (⟨j₀.val + (x.val - j₀.val), by omega⟩ : Fin (n + 1)) = x := Fin.ext (by
            change j₀.val + (x.val - j₀.val) = x.val; omega)
          rw [hxv, hx] at this
          change j'.val + _ = j'.val + s.val at this
          omega
        · refine ⟨0, Fin.ext ?_⟩
          have := hv₂ 0
          have h0 : (⟨j₀.val + (0 : Fin (n - j₀.val + 1)).val, by omega⟩ : Fin (n + 1)) = j₀ :=
            Fin.ext (by simp)
          rw [h0] at this
          have h1 := val_le_of_le (hψm (le_of_lt (not_le.1 hxj)))
          rw [hx] at h1
          change j'.val + s.val ≤ j'.val at h1
          change j'.val + _ = j'.val at this
          change _ = s.val
          omega
      have e₁ : K.map (ivl 0 j₀.val n (by omega)).op (K.map ψ.op σ) =
          K.map ψ₁.op (K.map (ivl 0 j'.val n' (by omega)).op σ) := by
        rw [map_map_op, map_map_op, hψ₁]
      have e₂ : K.map (ivl j₀.val (n - j₀.val) n (by omega)).op (K.map ψ.op σ) =
          K.map ψ₂.op (K.map (ivl j'.val (n' - j'.val) n' (by omega)).op σ) := by
        rw [map_map_op, map_map_op, hψ₂]
      rw [e₁, e₂, ih _ (by omega) ψ₁, ih _ (by omega) ψ₂]
      congr 2
      · ext i t
        rw [Fl.push_S, Fl.mem_lp, Fl.push_S, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [Fl.mem_lp] at hx
          exact ⟨_, hx, Fin.ext (hv₁ x).symm⟩
        · rintro ⟨y, hy, hyt⟩
          by_cases hyj : y ≤ j₀
          · refine ⟨⟨y.val, by have := val_le_of_le hyj; omega⟩, ?_, Fin.ext ?_⟩
            · rw [Fl.mem_lp]; exact hy
            · rw [hv₁]; exact congrArg Fin.val hyt
          · refine ⟨Fin.last _, ?_, Fin.ext ?_⟩
            · rw [Fl.mem_lp]; exact memv (by simp) (F.mono (Fin.zero_le i) hspec.1)
            · rw [hv₁]
              have h1 := val_le_of_le (hψm (le_of_lt (not_le.1 hyj)))
              rw [hyt] at h1
              have := t.isLt
              change (ψ.toOrderHom j₀).val = t.val
              change j'.val ≤ t.val at h1
              simp only [Fin.val_last]
              omega
      · ext i t
        rw [Fl.push_S, Fl.mem_rp, Fl.push_S, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [Fl.mem_rp] at hx
          exact ⟨_, hx, Fin.ext (by rw [← hv₂ x])⟩
        · rintro ⟨y, hy, hyt⟩
          by_cases hyj : j₀ ≤ y
          · refine ⟨⟨y.val - j₀.val, by have := val_le_of_le hyj; have := y.isLt; omega⟩, ?_,
              Fin.ext ?_⟩
            · rw [Fl.mem_rp]; exact memv (by simp only; have := val_le_of_le hyj; omega) hy
            · have := hv₂ ⟨y.val - j₀.val, by have := val_le_of_le hyj; have := y.isLt; omega⟩
              have hyv : (⟨j₀.val + (y.val - j₀.val), by omega⟩ : Fin (n + 1)) = y :=
                Fin.ext (by simp only; have := val_le_of_le hyj; omega)
              simp only [hyv, hyt] at this
              simp only at this ⊢
              omega
          · refine ⟨0, ?_, Fin.ext ?_⟩
            · rw [Fl.mem_rp]; exact memv (by simp only [Fin.val_zero, Nat.add_zero]; rfl) (F.mono (Fin.zero_le i) hspec.1)
            · have := hv₂ 0
              have h0 : (⟨j₀.val + (0 : Fin (n - j₀.val + 1)).val, by omega⟩ : Fin (n + 1)) = j₀ :=
                Fin.ext (by simp)
              rw [h0] at this
              have h1 := val_le_of_le (hψm (le_of_lt (not_le.1 hyj)))
              rw [hyt] at h1
              change j'.val + t.val ≤ j'.val at h1
              change j'.val + _ = j'.val at this
              simp only [Fin.val_zero] at this ⊢
              omega
    · -- a flanked single bead: Eilenberg–Zilber
      have hU' : (F.push ψ (epi_zero ψ) (epi_last ψ)).top = Finset.univ := by
        rw [top_push, hU]
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact surj_of_epi ψ s
      have hJ' : ¬ (F.push ψ (epi_zero ψ) (epi_last ψ)).intJ.Nonempty := by
        rintro ⟨t, ht⟩
        obtain ⟨h1, h2, h3⟩ := (Fl.mem_intJ _ t).1 ht
        change t ∈ (F.push ψ _ _).S 0 at h1
        rw [Fl.push_S, Finset.mem_image] at h1
        obtain ⟨y, hy, rfl⟩ := h1
        have hy' : ¬ (0 < y.val ∧ y.val < n) := fun h => hJ ⟨y, (F.mem_intJ y).2 ⟨hy, h⟩⟩
        rcases Nat.eq_zero_or_pos y.val with h | h
        · have : y = 0 := Fin.ext h
          rw [this, epi_zero ψ] at h2
          simp at h2
        · have : y = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := y.isLt; omega)
          rw [this, epi_last ψ] at h3
          simp at h3
      rw [normB_ez _ F hU hJ, normB_ez σ _ hU' hJ']
      obtain ⟨m, s, hs, τ, hτ⟩ := K.exists_nonDegenerate σ
      rw [ezB_eq σ _ s τ hτ, ezB_eq (K.map ψ.op σ) F (ψ ≫ s) τ (by rw [hτ, map_map_op]),
        Fl.push_push]
  · -- restrict to the top set
    rw [normB_ne _ F hU, map_map_op]
    obtain ⟨r', p, i, hp, hi, hfac⟩ := exists_epi_mono (F.eU ≫ ψ)
    have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := F.top_ne.card_pos
    rw [← hfac, ← map_map_op, ih _ (by omega) p]
    have hi0 : i.toOrderHom 0 ∈ (F.push ψ (epi_zero ψ) (epi_last ψ)).S 0 := by
      rw [Fl.push_S, ← epi_zero p, ← comp_apply', hfac, comp_apply', Fl.eU_zero]
      exact Finset.mem_image_of_mem _ F.h0
    have hil : i.toOrderHom (Fin.last _) ∈ (F.push ψ (epi_zero ψ) (epi_last ψ)).S 0 := by
      rw [Fl.push_S, ← epi_last p, ← comp_apply', hfac, comp_apply', Fl.eU_last]
      exact Finset.mem_image_of_mem _ F.hl
    have hflag : F.restr.push p (epi_zero p) (epi_last p) =
        (F.push ψ (epi_zero ψ) (epi_last ψ)).pull i hi0 hil := by
      ext idx t
      rw [Fl.push_S, Finset.mem_image, Fl.mem_pull, Fl.push_S, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [restr_eq, Fl.mem_pull] at hx
        exact ⟨_, hx, by rw [← comp_apply', ← comp_apply', hfac]⟩
      · rintro ⟨y, hy, hyt⟩
        obtain ⟨x, rfl⟩ : ∃ x : Fin (F.top.card - 1 + 1), F.eU.toOrderHom x = y :=
          mem_range_embU F.top F.top_ne (F.S_le_top idx hy)
        refine ⟨x, ?_, inj_of_mono i ?_⟩
        · rw [restr_eq, Fl.mem_pull]; exact hy
        · rw [← comp_apply', hfac, comp_apply', hyt]
    rw [hflag]
    refine normB_restrict σ _ i (fun s hs => ?_) hi0 hil
    rw [top_push, Finset.mem_image] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    obtain ⟨x, rfl⟩ : ∃ x : Fin (F.top.card - 1 + 1), F.eU.toOrderHom x = y :=
      mem_range_embU F.top F.top_ne hy
    exact ⟨p.toOrderHom x, by rw [← comp_apply', hfac, comp_apply']⟩

/-- **Invariance under endpoint-preserving ordinal maps.** -/
theorem normB_ep {n n' q : ℕ} (θ : ⦋n⦌ ⟶ ⦋n'⦌) (h0 : θ.toOrderHom 0 = 0)
    (hl : θ.toOrderHom (Fin.last n) = Fin.last n') (σ : K _⦋n'⦌) (F : Fl n q) :
    normB n (K.map θ.op σ) F = normB n' σ (F.push θ h0 hl) := by
  obtain ⟨r, p, i, hp, hi, hfac⟩ := exists_epi_mono θ
  subst hfac
  rw [← map_map_op, normB_epi n p]
  have hi0 : i.toOrderHom 0 ∈ (F.push (p ≫ i) h0 hl).S 0 := by
    rw [Fl.push_S, ← epi_zero p, ← comp_apply']
    exact Finset.mem_image_of_mem _ F.h0
  have hil : i.toOrderHom (Fin.last _) ∈ (F.push (p ≫ i) h0 hl).S 0 := by
    rw [Fl.push_S, ← epi_last p, ← comp_apply']
    exact Finset.mem_image_of_mem _ F.hl
  have hflag : F.push p (epi_zero p) (epi_last p) = (F.push (p ≫ i) h0 hl).pull i hi0 hil := by
    ext idx t
    rw [Fl.push_S, Finset.mem_image, Fl.mem_pull, Fl.push_S, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyt⟩
      exact ⟨y, hy, inj_of_mono i hyt⟩
  rw [hflag]
  refine normB_restrict σ _ i (fun s hs => ?_) hi0 hil
  rw [top_push, Finset.mem_image] at hs
  obtain ⟨y, -, rfl⟩ := hs
  exact ⟨p.toOrderHom y, rfl⟩

end StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
