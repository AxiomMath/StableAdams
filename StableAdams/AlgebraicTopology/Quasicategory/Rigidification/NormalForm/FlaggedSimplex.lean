module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Flag
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The flanked, totally nondegenerate normal form of a flagged simplex

For a simplicial set `K`, a simplex `σ ∈ K_n` and a degree-`q` flag `F` on `[n]` from `0` to `n`,
`normB n σ F` is the list of normal beads of the flagged necklace `(σ, F)`:

1. restrict `σ` to the top set `U_q` (face along its order embedding `embU`);
2. split at the first interior joint of `U₀` (faces along the interval maps `ivl`);
3. on a flanked single bead, write `σ = s^* τ` with `τ` nondegenerate (Eilenberg–Zilber), delete
   it if `τ` is a vertex, and push the flag forward along `s`.

The invariance lemmas proved here are exactly what the presentation needs:
`normB_restrict` (any mono containing the top set), `normB_split` (any joint),
`normB_epi` (any epi), `normB_ep` (any endpoint-preserving ordinal map), `normB_zero`,
`normB_normal` (normal beads are fixed).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

universe u

variable (K : SSet.{u})

/-- **A bead** of degree `q`: a simplex of positive dimension with a flag. -/
structure NB (q : ℕ) where
  /-- the dimension minus one -/
  m : ℕ
  /-- the simplex -/
  τ : K _⦋m + 1⦌
  /-- the flag -/
  F : Fl (m + 1) q

variable {K}

/-- A bead is **normal** when its simplex is nondegenerate and its flag is flanked. -/
def NB.Normal {q : ℕ} (b : NB K q) : Prop :=
  b.τ ∈ K.nonDegenerate (b.m + 1) ∧ b.F.bot = {0, Fin.last (b.m + 1)} ∧ b.F.top = Finset.univ

/-- The bead list of a simplex with a flag (empty in dimension `0`). -/
def mkB {q : ℕ} : (m : ℕ) → K _⦋m⦌ → Fl m q → List (NB K q)
  | 0, _, _ => []
  | m + 1, τ, F => [⟨m, τ, F⟩]

/-! ### Small helpers -/

lemma memv {n : ℕ} {s : Finset (Fin (n + 1))} {x y : Fin (n + 1)} (h : x.val = y.val) (hy : y ∈ s) :
    x ∈ s := (Fin.ext h : x = y) ▸ hy

lemma strictMono_of_mono {n m : ℕ} (s : ⦋n⦌ ⟶ ⦋m⦌) [Mono s] : StrictMono s.toOrderHom :=
  s.toOrderHom.monotone.strictMono_of_injective (inj_of_mono s)

/-- Factorization of a map through a mono containing its image. -/
lemma exists_factor {a b n : ℕ} (i : ⦋a⦌ ⟶ ⦋n⦌) [Mono i] (g : ⦋b⦌ ⟶ ⦋n⦌)
    (h : ∀ t, ∃ s, i.toOrderHom s = g.toOrderHom t) : ∃ e : ⦋b⦌ ⟶ ⦋a⦌, e ≫ i = g := by
  choose f hf using h
  have hm : Monotone f := fun s t hst => by
    have : i.toOrderHom (f s) ≤ i.toOrderHom (f t) := by
      rw [hf, hf]; exact g.toOrderHom.monotone hst
    exact (strictMono_of_mono i).le_iff_le.1 this
  refine ⟨SimplexCategory.mkHom ⟨f, hm⟩, ?_⟩
  ext t : 3
  exact hf t

/-! ### The Eilenberg–Zilber bead -/

lemma mkB_push_eq {n q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) {m₁ m₂ : ℕ}
    (s₁ : ⦋n⦌ ⟶ ⦋m₁⦌) [Epi s₁] (τ₁ : K.nonDegenerate m₁) (h₁ : σ = K.map s₁.op τ₁)
    (s₂ : ⦋n⦌ ⟶ ⦋m₂⦌) [Epi s₂] (τ₂ : K.nonDegenerate m₂) (h₂ : σ = K.map s₂.op τ₂) :
    mkB m₁ τ₁.1 (F.push s₁ (epi_zero s₁) (epi_last s₁)) =
      mkB m₂ τ₂.1 (F.push s₂ (epi_zero s₂) (epi_last s₂)) := by
  obtain rfl : m₁ = m₂ := K.unique_nonDegenerate_dim σ s₁ τ₁ h₁ s₂ τ₂ h₂
  have hτ : τ₁ = τ₂ := K.unique_nonDegenerate_simplex σ s₁ τ₁ h₁ s₂ τ₂ h₂
  have hs : s₁ = s₂ := K.unique_nonDegenerate_map σ s₁ τ₁ h₁ s₂ τ₂ h₂
  subst hτ hs
  rfl

/-- **The Eilenberg–Zilber bead** of a flanked flagged simplex. -/
noncomputable def ezB {n q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) : List (NB K q) :=
  haveI := (K.exists_nonDegenerate σ).choose_spec.choose_spec.choose
  mkB (K.exists_nonDegenerate σ).choose
    (K.exists_nonDegenerate σ).choose_spec.choose_spec.choose_spec.choose.1
    (F.push (K.exists_nonDegenerate σ).choose_spec.choose (epi_zero _) (epi_last _))

/-- `ezB` computed from any Eilenberg–Zilber decomposition. -/
lemma ezB_eq {n q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) {m : ℕ} (s : ⦋n⦌ ⟶ ⦋m⦌) [Epi s]
    (τ : K.nonDegenerate m) (h : σ = K.map s.op τ) :
    ezB σ F = mkB m τ.1 (F.push s (epi_zero s) (epi_last s)) := by
  have := (K.exists_nonDegenerate σ).choose_spec.choose_spec.choose
  exact mkB_push_eq σ F _ _ (K.exists_nonDegenerate σ).choose_spec.choose_spec.choose_spec.choose_spec
    s τ h

/-! ### Joints, restriction and splitting data -/

namespace Fl

variable {n q : ℕ}

lemma top_ne (F : Fl n q) : F.top.Nonempty := ⟨0, F.zero_mem _⟩

/-- The interior joints. -/
noncomputable def intJ (F : Fl n q) : Finset (Fin (n + 1)) := by
  classical
  exact F.bot.filter fun t => 0 < t.val ∧ t.val < n

lemma mem_intJ (F : Fl n q) (t : Fin (n + 1)) : t ∈ F.intJ ↔ t ∈ F.bot ∧ 0 < t.val ∧ t.val < n := by
  classical
  unfold intJ
  simp

/-- The first interior joint. -/
noncomputable def jn (F : Fl n q) (h : F.intJ.Nonempty) : Fin (n + 1) := F.intJ.min' h

lemma jn_spec (F : Fl n q) (h : F.intJ.Nonempty) :
    F.jn h ∈ F.bot ∧ 0 < (F.jn h).val ∧ (F.jn h).val < n :=
  (F.mem_intJ _).1 (Finset.min'_mem _ h)

lemma jn_le (F : Fl n q) (h : F.intJ.Nonempty) {t : Fin (n + 1)} (ht : t ∈ F.intJ) : F.jn h ≤ t :=
  Finset.min'_le _ _ ht

/-- The order embedding of the top set. -/
noncomputable abbrev eU (F : Fl n q) : ⦋F.top.card - 1⦌ ⟶ ⦋n⦌ := embU F.top F.top_ne

lemma eU_zero (F : Fl n q) : (F.eU).toOrderHom 0 = 0 := by
  rw [embU_apply]
  have hk : F.top.card = F.top.card - 1 + 1 := by have := F.top_ne.card_pos; omega
  have := Finset.orderEmbOfFin_zero (s := F.top) hk (Nat.succ_pos _)
  refine (congrArg _ (Fin.ext rfl)).trans (this.trans ?_)
  exact le_antisymm (Finset.min'_le _ _ (F.zero_mem _)) (Fin.zero_le _)

lemma eU_last (F : Fl n q) : (F.eU).toOrderHom (Fin.last _) = Fin.last n := by
  rw [embU_apply]
  have hk : F.top.card = F.top.card - 1 + 1 := by have := F.top_ne.card_pos; omega
  have := Finset.orderEmbOfFin_last (s := F.top) hk (Nat.succ_pos _)
  refine (congrArg _ (Fin.ext ?_)).trans (this.trans ?_)
  · simp
  · exact le_antisymm (Fin.le_last _) (Finset.le_max' _ _ (F.last_mem _))

/-- The restriction of a flag to its top set. -/
noncomputable def restr (F : Fl n q) : Fl (F.top.card - 1) q :=
  F.pull F.eU (by rw [F.eU_zero]; exact F.h0) (by rw [F.eU_last]; exact F.hl)

/-- The left part `[0, j]` of a flag at a joint `j`. -/
noncomputable def lp (F : Fl n q) (j : Fin (n + 1)) (hj : j ∈ F.bot) : Fl j.val q :=
  F.pull (ivl 0 j.val n (by omega)) (memv (by simp) F.h0) (memv (by simp) hj)

/-- The right part `[j, n]` of a flag at a joint `j`. -/
noncomputable def rp (F : Fl n q) (j : Fin (n + 1)) (k : ℕ) (hjk : j.val + k = n) (hj : j ∈ F.bot) :
    Fl k q :=
  F.pull (ivl j.val k n (by omega)) (memv (by simp) hj) (memv (by simp; omega) F.hl)

lemma mem_lp (F : Fl n q) (j : Fin (n + 1)) (hj : j ∈ F.bot) (i : Fin (q + 1)) (t : Fin (j.val + 1)) :
    t ∈ (F.lp j hj).S i ↔ (⟨t.val, by omega⟩ : Fin (n + 1)) ∈ F.S i := by
  unfold lp
  rw [mem_pull]
  exact ⟨memv (by simp), memv (by simp)⟩

lemma mem_rp (F : Fl n q) (j : Fin (n + 1)) (k : ℕ) (hjk : j.val + k = n) (hj : j ∈ F.bot)
    (i : Fin (q + 1)) (t : Fin (k + 1)) :
    t ∈ (F.rp j k hjk hj).S i ↔ (⟨j.val + t.val, by omega⟩ : Fin (n + 1)) ∈ F.S i := by
  unfold rp
  rw [mem_pull]
  exact ⟨memv (by simp), memv (by simp)⟩

end Fl

/-! ### The normal form -/

/-- **The normal form of a flagged simplex.** -/
noncomputable def normB {q : ℕ} (n : ℕ) (σ : K _⦋n⦌) (F : Fl n q) : List (NB K q) :=
  if hU : F.top = Finset.univ then
    if hJ : F.intJ.Nonempty then
      normB (F.jn hJ).val (K.map (ivl 0 (F.jn hJ).val n (by have := F.jn_spec hJ; omega)).op σ)
          (F.lp _ (F.jn_spec hJ).1) ++
        normB (n - (F.jn hJ).val)
          (K.map (ivl (F.jn hJ).val (n - (F.jn hJ).val) n (by have := F.jn_spec hJ; omega)).op σ)
          (F.rp _ _ (by have := F.jn_spec hJ; omega) (F.jn_spec hJ).1)
    else ezB σ F
  else normB (F.top.card - 1) (K.map F.eU.op σ) F.restr
termination_by n
decreasing_by
  · have := F.jn_spec hJ; omega
  · have := F.jn_spec hJ; omega
  · have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := F.top_ne.card_pos
    omega

section Unfold

variable {n q : ℕ} (σ : K _⦋n⦌) (F : Fl n q)

lemma normB_ne (hU : F.top ≠ Finset.univ) :
    normB n σ F = normB (F.top.card - 1) (K.map F.eU.op σ) F.restr := by
  rw [normB, dite_eq_right hU]

lemma normB_J (hU : F.top = Finset.univ) (hJ : F.intJ.Nonempty) :
    normB n σ F =
      normB (F.jn hJ).val (K.map (ivl 0 (F.jn hJ).val n (by have := F.jn_spec hJ; omega)).op σ)
          (F.lp _ (F.jn_spec hJ).1) ++
        normB (n - (F.jn hJ).val)
          (K.map (ivl (F.jn hJ).val (n - (F.jn hJ).val) n (by have := F.jn_spec hJ; omega)).op σ)
          (F.rp _ _ (by have := F.jn_spec hJ; omega) (F.jn_spec hJ).1) := by
  rw [normB, dite_eq_left hU, dite_eq_left hJ]

lemma normB_ez (hU : F.top = Finset.univ) (hJ : ¬ F.intJ.Nonempty) : normB n σ F = ezB σ F := by
  rw [normB, dite_eq_left hU, dite_eq_right hJ]

end Unfold

/-! ### Congruence helpers -/

lemma normB_congr {n r q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) {e e' : ⦋r⦌ ⟶ ⦋n⦌} (he : e = e')
    (h0 h0' hl hl') :
    normB r (K.map e.op σ) (F.pull e h0 hl) = normB r (K.map e'.op σ) (F.pull e' h0' hl') := by
  subst he; rfl

lemma map_map_op {n r s : ℕ} (σ : K _⦋n⦌) (e : ⦋r⦌ ⟶ ⦋n⦌) (g : ⦋s⦌ ⟶ ⦋r⦌) :
    K.map g.op (K.map e.op σ) = K.map (g ≫ e).op σ := by
  rw [op_comp, Functor.map_comp_apply]

lemma normB_pull_pull {n r s q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) (e : ⦋r⦌ ⟶ ⦋n⦌) (g : ⦋s⦌ ⟶ ⦋r⦌)
    (h0 hl h0' hl' h0'' hl'') :
    normB s (K.map g.op (K.map e.op σ)) ((F.pull e h0 hl).pull g h0' hl') =
      normB s (K.map (g ≫ e).op σ) (F.pull (g ≫ e) h0'' hl'') := by
  rw [map_map_op, Fl.pull_pull]

lemma lp_eq {n q : ℕ} (F : Fl n q) (j : Fin (n + 1)) (hj : j ∈ F.bot) :
    F.lp j hj = F.pull (ivl 0 j.val n (by omega)) (memv (by simp) F.h0) (memv (by simp) hj) := rfl

lemma rp_eq {n q : ℕ} (F : Fl n q) (j : Fin (n + 1)) (k : ℕ) (hjk : j.val + k = n) (hj : j ∈ F.bot) :
    F.rp j k hjk hj =
      F.pull (ivl j.val k n (by omega)) (memv (by simp) hj) (memv (by simp; omega) F.hl) := rfl

lemma restr_eq {n q : ℕ} (F : Fl n q) :
    F.restr = F.pull F.eU (by rw [F.eU_zero]; exact F.h0) (by rw [F.eU_last]; exact F.hl) := rfl

/-! ### Dimension zero and normal beads -/

lemma top_univ_zero {q : ℕ} (F : Fl 0 q) : F.top = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true]
  exact (show t = 0 from Fin.ext (by have := t.isLt; omega)) ▸ F.zero_mem _

lemma intJ_zero {q : ℕ} (F : Fl 0 q) : ¬ F.intJ.Nonempty := by
  rintro ⟨t, ht⟩
  have := ((F.mem_intJ t).1 ht).2
  omega

/-- **Dimension zero has the empty normal form.** -/
lemma normB_zero {q : ℕ} (σ : K _⦋0⦌) (F : Fl 0 q) : normB 0 σ F = [] := by
  rw [normB_ez σ F (top_univ_zero F) (intJ_zero F),
    ezB_eq σ F (𝟙 _) ⟨σ, by rw [SSet.nondegenerate_zero]; trivial⟩ (by simp)]
  rfl

/-- **A normal bead is its own normal form.** -/
lemma normB_normal {q : ℕ} (b : NB K q) (hb : b.Normal) : normB (b.m + 1) b.τ b.F = [b] := by
  obtain ⟨m, τ, F⟩ := b
  obtain ⟨hτ, hbot, htop⟩ := hb
  have hJ : ¬ F.intJ.Nonempty := by
    rintro ⟨t, ht⟩
    obtain ⟨h1, h2, h3⟩ := (F.mem_intJ t).1 ht
    change t ∈ F.bot at h1
    rw [hbot] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl
    · simp at h2
    · simp at h3
  rw [normB_ez τ F htop hJ, ezB_eq τ F (𝟙 _) ⟨τ, hτ⟩ (by simp)]
  change [(⟨m, τ, _⟩ : NB K q)] = [⟨m, τ, F⟩]
  rw [Fl.push_id]

/-! ### Restriction invariance -/

/-- Any mono with image exactly the top set gives the canonical restriction. -/
lemma normB_canon {n r q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) (g : ⦋r⦌ ⟶ ⦋n⦌) [Mono g]
    (hg : ∀ t, g.toOrderHom t ∈ F.top) (hg' : ∀ s ∈ F.top, ∃ t, g.toOrderHom t = s) (h0 hl) :
    normB r (K.map g.op σ) (F.pull g h0 hl) = normB (F.top.card - 1) (K.map F.eU.op σ) F.restr := by
  classical
  have hcard : F.top.card = r + 1 := by
    have : Finset.univ.image g.toOrderHom = F.top := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ hg t, hg' s⟩
    rw [← this, Finset.card_image_of_injective _ (inj_of_mono g), Finset.card_univ,
      Fintype.card_fin]
  have hr : r = F.top.card - 1 := by omega
  subst hr
  have := eq_of_heq (eq_embU F.top F.top_ne rfl g hg)
  subst this
  rfl

/-- **Restriction invariance**: restricting along any mono whose image contains the top set does
not change the normal form. -/
theorem normB_restrict {n r q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) (e : ⦋r⦌ ⟶ ⦋n⦌) [Mono e]
    (he : ∀ s ∈ F.top, ∃ t, e.toOrderHom t = s) (h0 hl) :
    normB r (K.map e.op σ) (F.pull e h0 hl) = normB n σ F := by
  by_cases hU : F.top = Finset.univ
  · obtain ⟨rfl, h⟩ := mono_surj_eq_id e (fun s => he s (hU ▸ Finset.mem_univ s))
    obtain rfl := eq_of_heq h
    rw [Fl.pull_id]
    simp
  · rw [normB_ne σ F hU]
    by_cases hU' : (F.pull e h0 hl).top = Finset.univ
    · refine normB_canon σ F e (fun t => ?_) he h0 hl
      have : t ∈ (F.pull e h0 hl).top := hU' ▸ Finset.mem_univ t
      exact (F.mem_pull e h0 hl _ t).1 this
    · rw [normB_ne _ _ hU', restr_eq, normB_pull_pull σ F e _ h0 hl _ _
        (by rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          Fl.eU_zero]; exact h0)
        (by rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          Fl.eU_last]; exact hl)]
      refine normB_canon σ F _ (fun t => ?_) (fun s hs => ?_) _ _
      · exact (F.mem_pull e h0 hl _ _).1 (embU_mem _ _ t)
      · obtain ⟨t, rfl⟩ := he s hs
        obtain ⟨t', ht'⟩ := mem_range_embU _ (Fl.top_ne _) ((F.mem_pull e h0 hl _ t).2 hs)
        exact ⟨t', by rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          Function.comp_apply, ht']⟩

end StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
