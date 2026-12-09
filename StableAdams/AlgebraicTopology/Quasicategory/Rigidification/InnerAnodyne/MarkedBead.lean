module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.CubeProduct
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Functor
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.NormalWord
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked beads: the normal form of a cube element off the horn

A bead of `B` is **marked** when its simplex is not in the image of `f`. For a cell `i` and a cube
element `c ∉ H i`:

* `flag_of_not_H`: the flag of `c` is flanked (`U₀ = {0, m}`) and contains every vertex but
  possibly `kᵢ` at the top;
* `χ_nondeg`, `χ_not_range`: the image under `χᵢ` of a nondegenerate simplex off the horn is
  nondegenerate and not in the image of `f`;
* **`nf_κ_notH`**: the normal form of `κ i c` is a single marked bead `mb i c` (the top simplex of
  the cell, or its `kᵢ`-th face); **`mb_inj`**: the marked bead determines `(i, c)`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.CoherentHorn

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f) (i : D.I)

/-! ### The flag of a cube element off the horn -/

lemma flag_of_not_H {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _) :
    (toFl c).bot = {0, Fin.last _} ∧ ∀ t, t ≠ D.k i → t ∈ (toFl c).top := by
  have key : (castQ (n := D.N i) (tO _ 0) (tO _ (Fin.last _)) rfl rfl).app _
      ((toCube (tO.{u} (D.N i + 2) 0).as (tO.{u} (D.N i + 2) (Fin.last _)).as).app _ c) ∉
        (hornK (kc (D.hk0 i) (D.hkm i))).obj _ := fun h => hc (fun _ => h)
  rw [mem_hornK] at key
  push_neg at key
  obtain ⟨k1, k0⟩ := key
  have hint : ∀ t : Fin (D.N i + 3), t ≠ 0 → t ≠ Fin.last _ →
      (0 : Fin (D.N i + 3)) < t ∧ t < Fin.last _ := fun t h0 hl =>
    ⟨Fin.pos_iff_ne_zero.2 h0, Fin.lt_last_iff_ne_last.2 hl⟩
  refine ⟨?_, fun t htk => ?_⟩
  · ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_contra hne
      push_neg at hne
      obtain ⟨h0, hl⟩ := hint t hne.1 hne.2
      apply k1 ⟨ULift.up t, h0, hl⟩
      rw [InnerHornRigidification.cv_castQ]
      refine InnerHornRigidification.cv_toCube_one _ _ fun s => ?_
      exact (mem_sv c s t).1 (sv_mono c (Fin.zero_le s) ht)
    · rintro (rfl | rfl)
      · exact (toFl c).h0
      · exact (toFl c).hl
  · by_contra ht
    have h0 : t ≠ 0 := fun e => ht (e ▸ (toFl c).zero_mem _)
    have hl : t ≠ Fin.last _ := fun e => ht (e ▸ (toFl c).last_mem _)
    obtain ⟨h0', hl'⟩ := hint t h0 hl
    apply k0 ⟨ULift.up t, h0', hl'⟩ (fun e => htk (congrArg (fun w : Co _ => w.1.down) e))
    rw [InnerHornRigidification.cv_castQ]
    refine InnerHornRigidification.cv_toCube_zero _ _ fun s hs => ht ?_
    exact sv_mono c (Fin.le_last s) ((mem_sv c s t).2 hs)

/-! ### Nondegenerate simplices of cells -/

lemma χ_not_range {d : ℕ} (z : (Δ[D.N i + 2] : SSet.{u}) _⦋d⦌) (hz : z ∉ (Λ[D.N i + 2, D.k i]).obj _) :
    (D.χ i).app _ z ∉ Set.range (f.app _) := by
  rintro ⟨a, ha⟩
  exact D.disj d i z hz a ha

/-- `HEq` form of the joint injectivity of the cells. -/
lemma injH {d d' : ℕ} (hd : d = d') {i' : D.I} (z : (Δ[D.N i + 2] : SSet.{u}) _⦋d⦌)
    (z' : (Δ[D.N i' + 2] : SSet.{u}) _⦋d'⦌) (h : HEq ((D.χ i).app _ z) ((D.χ i').app _ z'))
    (hn : ∀ a, f.app _ a ≠ (D.χ i).app _ z) : i = i' ∧ HEq z z' := by
  subst hd
  exact D.inj d i i' z z' (eq_of_heq h) hn

lemma χ_nondeg {d : ℕ} (z : (Δ[D.N i + 2] : SSet.{u}) _⦋d⦌) (hz : z ∈ (Δ[D.N i + 2]).nonDegenerate d)
    (hz' : z ∉ (Λ[D.N i + 2, D.k i]).obj _) : (D.χ i).app _ z ∈ B.nonDegenerate d := by
  rw [mem_nonDegenerate_iff_notMem_degenerate]
  rintro ⟨m', hm', g, y, hy⟩
  rcases D.cover m' y with ⟨a, rfl⟩ | ⟨i', z', rfl⟩
  · apply D.disj d i z hz' (A.map g.op a)
    rw [← hy]
    exact NatTrans.naturality_apply f g.op a
  · have e : (D.χ i').app _ ((Δ[D.N i' + 2] : SSet.{u}).map g.op z') = (D.χ i).app _ z :=
      (NatTrans.naturality_apply (D.χ i') g.op z').trans hy
    obtain ⟨rfl, h2⟩ := D.inj d i' i _ z e (fun a ha => D.disj d i z hz' a (ha.trans e))
    apply (mem_nonDegenerate_iff_notMem_degenerate _ _).1 hz
    exact ⟨m', hm', g, z', eq_of_heq h2⟩

/-- The top simplex of `Δ[m]`. -/
lemma topS_eq (n : ℕ) : (RigidificationAdjunction.topS n : (Δ[n] : SSet.{u}) _⦋n⦌) =
    stdSimplex.objEquiv.symm (𝟙 _) := rfl

lemma topS_nondeg (n : ℕ) : (RigidificationAdjunction.topS n : (Δ[n] : SSet.{u}) _⦋n⦌) ∈ (Δ[n]).nonDegenerate n := by
  rw [topS_eq, stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
  infer_instance

lemma topS_not_horn (n : ℕ) (k : Fin (n + 1)) :
    (RigidificationAdjunction.topS n : (Δ[n] : SSet.{u}) _⦋n⦌) ∉ (Λ[n, k]).obj _ := by
  rw [mem_horn_iff_notMem_range]
  rintro ⟨j, -, hj⟩
  exact hj ⟨j, rfl⟩

/-- The `k`-th face of the top simplex. -/
abbrev faceS (n : ℕ) (k : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) _⦋n⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.δ k)

lemma faceS_eq (n : ℕ) (k : Fin (n + 2)) :
    (Δ[n + 1] : SSet.{u}).map (SimplexCategory.δ k).op (RigidificationAdjunction.topS (n + 1)) = faceS n k := by
  apply stdSimplex.objEquiv.injective
  rfl

lemma faceS_nondeg (n : ℕ) (k : Fin (n + 2)) : faceS.{u} n k ∈ (Δ[n + 1]).nonDegenerate n := by
  rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
  infer_instance

lemma faceS_not_horn (n : ℕ) (k : Fin (n + 2)) : faceS.{u} n k ∉ (Λ[n + 1, k]).obj _ := by
  rw [mem_horn_iff_notMem_range]
  rintro ⟨j, hjk, hj⟩
  apply hj
  have : j ∈ Set.range k.succAbove := by rw [Fin.range_succAbove]; exact hjk
  obtain ⟨t, ht⟩ := this
  exact ⟨t, ht⟩

lemma τ_nondeg : D.τ i ∈ B.nonDegenerate (D.N i + 2) :=
  D.χ_nondeg i _ (topS_nondeg _) (topS_not_horn _ _)

lemma τ_not_range : D.τ i ∉ Set.range (f.app _) := D.χ_not_range i _ (topS_not_horn _ _)

/-- The `k`-th face of the top simplex of a cell. -/
noncomputable abbrev τk : B _⦋D.N i + 1⦌ := B.map (SimplexCategory.δ (D.k i)).op (D.τ i)

lemma τk_eq : D.τk i = (D.χ i).app _ (faceS (D.N i + 1) (D.k i)) := by
  unfold τk τ
  rw [← NatTrans.naturality_apply (D.χ i)]
  exact congrArg _ (faceS_eq _ _)

lemma τk_nondeg : D.τk i ∈ B.nonDegenerate (D.N i + 1) := by
  rw [τk_eq]
  exact D.χ_nondeg i _ (faceS_nondeg _ _) (faceS_not_horn _ _)

lemma τk_not_range : D.τk i ∉ Set.range (f.app _) := by
  rw [τk_eq]
  exact D.χ_not_range i _ (faceS_not_horn _ _)

/-! ### The face map `δ_k` on vertices -/

lemma δk_val (t : Fin (D.N i + 2)) :
    ((SimplexCategory.δ (D.k i)).toOrderHom t).val = if t.val < (D.k i).val then t.val else t.val + 1 := by
  change ((D.k i).succAbove t).val = _
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 (by rw [Fin.lt_def]; simpa using h2)
  · exact absurd (by rw [Fin.lt_def]; simpa using h2) h1
  · rfl

lemma δk_zero : (SimplexCategory.δ (D.k i)).toOrderHom 0 = 0 :=
  Fin.succAbove_ne_zero_zero (Fin.pos_iff_ne_zero.1 (D.hk0 i))

lemma δk_last : (SimplexCategory.δ (D.k i)).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.succAbove_ne_last_last (Fin.lt_last_iff_ne_last.1 (D.hkm i))

lemma δk_ne (t : Fin (D.N i + 2)) : (SimplexCategory.δ (D.k i)).toOrderHom t ≠ D.k i :=
  Fin.succAbove_ne _ _

lemma δk_eq_zero_iff (t : Fin (D.N i + 2)) :
    (SimplexCategory.δ (D.k i)).toOrderHom t = 0 ↔ t = 0 := by
  have := D.hk0 i
  rw [Fin.lt_def] at this
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [δk_val] at h'
    apply Fin.ext
    simp only [Fin.val_zero] at h' this ⊢
    split_ifs at h' <;> omega
  · rintro rfl
    exact D.δk_zero i

lemma δk_eq_last_iff (t : Fin (D.N i + 2)) :
    (SimplexCategory.δ (D.k i)).toOrderHom t = Fin.last _ ↔ t = Fin.last _ := by
  have := D.hkm i
  rw [Fin.lt_def] at this
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [δk_val] at h'
    apply Fin.ext
    simp only [Fin.val_last] at h' this ⊢
    have := t.isLt
    split_ifs at h' <;> omega
  · rintro rfl
    exact D.δk_last i

/-! ### The marked bead of a cube element -/

lemma δk_range (t : Fin (D.N i + 3)) (ht : t ≠ D.k i) :
    ∃ s, (SimplexCategory.δ (D.k i)).toOrderHom s = t := by
  have : t ∈ Set.range (D.k i).succAbove := by rw [Fin.range_succAbove]; exact ht
  obtain ⟨s, hs⟩ := this
  exact ⟨s, hs⟩

/-- The restriction of a flag to the face `δ_k`. -/
noncomputable def pk {q : ℕ} (F : Fl (D.N i + 2) q) : Fl (D.N i + 1) q :=
  F.pull (SimplexCategory.δ (D.k i)) (by rw [δk_zero]; exact F.h0) (by rw [δk_last]; exact F.hl)

lemma mem_pk {q : ℕ} (F : Fl (D.N i + 2) q) (j : Fin (q + 1)) (t : Fin (D.N i + 2)) :
    t ∈ (D.pk i F).S j ↔ (SimplexCategory.δ (D.k i)).toOrderHom t ∈ F.S j :=
  Fl.mem_pull _ _ _ _ _ _

lemma pk_inj {q : ℕ} {F F' : Fl (D.N i + 2) q} (hF : D.k i ∉ F.top) (hF' : D.k i ∉ F'.top)
    (h : D.pk i F = D.pk i F') : F = F' := by
  refine Fl.ext' (funext fun j => Finset.ext fun t => ?_)
  by_cases htk : t = D.k i
  · subst htk
    exact ⟨fun ht => absurd (F.S_le_top j ht) hF, fun ht => absurd (F'.S_le_top j ht) hF'⟩
  · obtain ⟨s, rfl⟩ := D.δk_range i t htk
    rw [← mem_pk, ← mem_pk, h]

/-- **The marked bead of a cube element.** -/
noncomputable def mb {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) : NB B q :=
  if D.k i ∈ (toFl c).top then ⟨D.N i + 1, D.τ i, toFl c⟩ else ⟨D.N i, D.τk i, D.pk i (toFl c)⟩

lemma mb_marked {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) : (D.mb i c).τ ∉ Set.range (f.app _) := by
  have : D.mb i c = ⟨_, D.τ i, toFl c⟩ ∨ D.mb i c = ⟨_, D.τk i, D.pk i (toFl c)⟩ := by
    unfold mb
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases this with h | h <;> rw [h]
  · exact D.τ_not_range i
  · exact D.τk_not_range i

lemma top_univ_of {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _)
    (hk : D.k i ∈ (toFl c).top) : (toFl c).top = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true]
  by_cases htk : t = D.k i
  · exact htk ▸ hk
  · exact (D.flag_of_not_H i c hc).2 t htk

lemma pk_bot {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _) :
    (D.pk i (toFl c)).bot = {0, Fin.last _} := by
  ext t
  have hb := (D.flag_of_not_H i c hc).1
  rw [mem_pk]
  change _ ∈ (toFl c).bot ↔ _
  rw [hb]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [δk_eq_zero_iff, δk_eq_last_iff]

lemma pk_top {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _) :
    (D.pk i (toFl c)).top = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true]
  rw [mem_pk]
  exact (D.flag_of_not_H i c hc).2 _ (D.δk_ne i t)

/-- **The normal form of `κ i c` off the horn is the single marked bead `mb i c`.** -/
theorem nf_κ_notH {q : ℕ} (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _) :
    (nfF q).map (X := mkO B q (f.app _ (D.s0 i))) (Y := mkO B q (f.app _ (D.s1 i)))
      ((D.κ i).app _ c) = [D.mb i c] := by
  rw [κ_app, nfF_gen']
  change normL (⟨D.N i + 2, D.τ i, tO _ 0, tO _ (Fin.last _), c⟩ : Letter B q) = _
  rw [normL_full]
  obtain ⟨hbot, htop⟩ := D.flag_of_not_H i c hc
  unfold mb
  split_ifs with hk
  · exact normB_normal (⟨D.N i + 1, D.τ i, toFl c⟩ : NB B q)
      ⟨D.τ_nondeg i, hbot, D.top_univ_of i c hc hk⟩
  · rw [← normB_restrict (D.τ i) (toFl c) (SimplexCategory.δ (D.k i))
      (fun s hs => D.δk_range i s (fun e => hk (e ▸ hs)))
      (by rw [δk_zero]; exact (toFl c).h0) (by rw [δk_last]; exact (toFl c).hl)]
    exact normB_normal (⟨D.N i, D.τk i, D.pk i (toFl c)⟩ : NB B q)
      ⟨D.τk_nondeg i, D.pk_bot i c hc, D.pk_top i c hc⟩

/-- **The marked bead determines the cell and the cube element.** -/
theorem mb_inj {q : ℕ} {i' : D.I} (c : (D.Cub i).obj (op ⦋q⦌)) (c' : (D.Cub i').obj (op ⦋q⦌))
    (hc : c ∉ (D.H i).obj _) (hc' : c' ∉ (D.H i').obj _) (h : D.mb i c = D.mb i' c') :
    i = i' ∧ HEq c c' := by
  unfold mb at h
  split_ifs at h with h1 h2 h2
  · rw [NB.mk.injEq] at h
    obtain ⟨hm, hτ, hF⟩ := h
    obtain ⟨rfl, -⟩ := D.injH i (d := D.N i + 2) (d' := D.N i' + 2) (by omega) _ _ hτ
      (fun a ha => D.τ_not_range i ⟨a, ha⟩)
    refine ⟨rfl, heq_of_eq ?_⟩
    rw [← ofFl_toFl c, ← ofFl_toFl c', eq_of_heq hF]
  · rw [NB.mk.injEq] at h
    obtain ⟨hm, hτ, -⟩ := h
    rw [D.τk_eq i'] at hτ
    obtain ⟨rfl, -⟩ := D.injH i (d := D.N i + 2) (d' := D.N i' + 1) (by omega) _ _ hτ
      (fun a ha => D.τ_not_range i ⟨a, ha⟩)
    omega
  · rw [NB.mk.injEq] at h
    obtain ⟨hm, hτ, -⟩ := h
    rw [D.τk_eq i] at hτ
    obtain ⟨rfl, -⟩ := D.injH i (d := D.N i + 1) (d' := D.N i' + 2) (by omega) _ _ hτ
      (fun a ha => D.τk_not_range i ⟨a, (ha.trans (D.τk_eq i).symm)⟩)
    omega
  · rw [NB.mk.injEq] at h
    obtain ⟨hm, hτ, hF⟩ := h
    rw [D.τk_eq i, D.τk_eq i'] at hτ
    obtain ⟨rfl, -⟩ := D.injH i (d := D.N i + 1) (d' := D.N i' + 1) (by omega) _ _ hτ
      (fun a ha => D.τk_not_range i ⟨a, (ha.trans (D.τk_eq i).symm)⟩)
    refine ⟨rfl, heq_of_eq ?_⟩
    rw [← ofFl_toFl c, ← ofFl_toFl c', D.pk_inj i h1 h2 (eq_of_heq hF)]

end CellData

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
