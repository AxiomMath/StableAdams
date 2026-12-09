module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Degree
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Picard
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.IsoOfHomotopy
import StableAdams.Topology.Homotopy.WindingNumber.LoopExtension
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank `n ≥ 2` lines-of-planes on `ℂP¹` have nowhere-zero sections

* **`loop_ext_gen`**: a nowhere-zero loop in a finite-dimensional real normed space of dimension
  `> 2` extends to a nowhere-zero map on the disk (`exists_avoid_gen`);
* `sum_fin_restrict`, **`isoRaise`**: an isomorphism of families at a good stage raises to any larger stage;
* **`glue_secs`**: chart sections agreeing on the circle (`s₁ z = s₀ z̄`) glue to a global section;
* **`exists_section_rank`**: every classifying map `f : C(ℂP¹, MS)` of constant rank `n ≥ 2` has, at some good stage, a
  continuous nowhere-zero fixed vector field (frames over both disks from `iso_const_of_contractible`, a fixed
  vector on one disk, transported along the circle into the constant range on the other disk and extended there by
  `loop_ext_gen`).
-/

noncomputable section

open Matrix Function Topology StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open Wind ProjectionFamilyClassifyingMap

/-! ### The general extension -/

theorem span_two_ne_top_gen {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 < Module.finrank ℝ E) (a b : E) : Submodule.span ℝ ({a, b} : Set E) ≠ ⊤ := by
  classical
  intro h
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
    have := finrank_span_le_card (R := ℝ) ({a, b} : Set E)
    refine this.trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  rw [h, finrank_top] at h1
  omega

theorem exists_avoid_gen {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 < Module.finrank ℝ E) (m : ℕ) (a b : ℕ → E) :
    ∃ u : E, ∀ j ∈ Finset.range (m + 1), u ∉ Submodule.span ℝ ({a j, b j} : Set E) := by
  classical
  let s : Finset (Submodule ℝ E) := (Finset.range (m + 1)).image fun j => Submodule.span ℝ ({a j, b j} : Set E)
  have hs : (⊤ : Submodule ℝ E) ∉ s := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact span_two_ne_top_gen hE _ _ hj
  have := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
  refine ⟨u, fun j hj hmem => hu ?_⟩
  exact Set.mem_biUnion (Finset.mem_image.2 ⟨j, hj, rfl⟩) hmem

/-- **A nowhere-zero loop in a real normed space of dimension `> 2` extends nowhere-zero over the disk.** -/
theorem loop_ext_gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 < Module.finrank ℝ E) (γ : C(I, E)) (hloop : γ 0 = γ 1) (hne : ∀ t, γ t ≠ 0) :
    ∃ F : C(Dk, E), (∀ z, F z ≠ 0) ∧ ∀ t, F (wN t) = γ t := by
  classical
  -- the minimal norm and a fine mesh
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp γ.continuous).continuousOn
  set δ := ‖γ t₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (hne t₀)
  have hδle : ∀ t, δ ≤ ‖γ t‖ := fun t => ht₀ (Set.mem_univ t)
  obtain ⟨η, hη, hγη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  set m := k + 1
  have hm : 0 < m := Nat.succ_pos k
  have hmη : 1 / (m : ℝ) < η := by simpa [m] using hk
  set γ' := plL γ m
  have hclose : ∀ t, ‖γ' t - γ t‖ < δ := plL_close γ hη (fun a b h => hγη h) hm hmη
  have hne' : ∀ t, γ' t ≠ 0 := fun t h0 => by
    have := hclose t; rw [h0, zero_sub, norm_neg] at this; linarith [hδle t]
  -- a vector off all the cell planes
  obtain ⟨u, hu⟩ := exists_avoid_gen hE m (fun j => γ (node m j)) (fun j => γ (node m (j + 1)))
  have hu' : ∀ t : I, u ∉ Submodule.span ℝ ({γ (node m (cell m t)), γ (node m (cell m t + 1))} :
      Set E) := fun t =>
    hu _ (Finset.mem_range.2 (Nat.lt_succ_of_le (cell_le m t)))
  -- the map on `I × I`
  let Ψ : I × I → E := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then (1 - 2 * (p.1 : ℝ)) • (-u) + (2 * (p.1 : ℝ)) • γ' p.2
    else (2 - 2 * (p.1 : ℝ)) • γ' p.2 + (2 * (p.1 : ℝ) - 1) • γ p.2
  have hr : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hΨ : Continuous Ψ := by
    refine Continuous.if_le ?_ ?_ hr continuous_const ?_
    · exact ((continuous_const.sub (continuous_const.mul hr)).smul continuous_const).add
        ((continuous_const.mul hr).smul (γ'.continuous.comp continuous_snd))
    · exact ((continuous_const.sub (continuous_const.mul hr)).smul (γ'.continuous.comp continuous_snd)).add
        (((continuous_const.mul hr).sub continuous_const).smul (γ.continuous.comp continuous_snd))
    · intro p hp
      rw [hp]; norm_num
  have hΨne : ∀ p, Ψ p ≠ 0 := by
    rintro ⟨r, t⟩
    simp only [Ψ]
    split_ifs with h
    · intro h0
      by_cases hc : (1 - 2 * (r : ℝ)) = 0
      · rw [hc, zero_smul, zero_add] at h0
        have h2 : (2 * (r : ℝ)) ≠ 0 := by linarith
        exact hne' t (by simpa [h2] using h0)
      · apply hu' t
        have e : u = ((2 * (r : ℝ)) / (1 - 2 * (r : ℝ))) • γ' t := by
          rw [smul_neg, neg_add_eq_zero] at h0
          rw [div_eq_inv_mul, mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [e]
        exact Submodule.smul_mem _ _ (plL_mem_span γ m t)
    · intro h0
      have e : (2 - 2 * (r : ℝ)) • γ' t + (2 * (r : ℝ) - 1) • γ t = γ t + (2 - 2 * (r : ℝ)) • (γ' t - γ t) := by
        rw [smul_sub]; module
      rw [e] at h0
      have h1 : ‖(2 - 2 * (r : ℝ)) • (γ' t - γ t)‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [r.2.2])]
        calc (2 - 2 * (r : ℝ)) * ‖γ' t - γ t‖ ≤ 1 * ‖γ' t - γ t‖ := by
              gcongr; push Not at h; linarith
          _ < δ := by rw [one_mul]; exact hclose t
      rw [add_eq_zero_iff_eq_neg] at h0
      have := hδle t
      rw [h0, norm_neg] at this
      linarith
  have hfac : FactorsThrough Ψ qD := by
    intro p p' h
    obtain ⟨h1, h2⟩ := qD_eq h
    obtain ⟨r, t⟩ := p
    obtain ⟨r', t'⟩ := p'
    simp only at h1 h2
    subst h1
    rcases h2 with h0 | hw
    · simp only [Ψ, h0, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      norm_num
    · rcases wN_eq_wN hw with e | ⟨e0, e1⟩ | ⟨e1, e0⟩
      · rw [e]
      · have ht : t = 0 := Subtype.ext e0
        have ht' : t' = 1 := Subtype.ext e1
        subst ht; subst ht'
        simp only [Ψ, plL_zero γ hm, plL_one γ hm, γ', hloop]
      · have ht : t = 1 := Subtype.ext e1
        have ht' : t' = 0 := Subtype.ext e0
        subst ht; subst ht'
        simp only [Ψ, plL_zero γ hm, plL_one γ hm, γ', hloop]
  let F : C(Dk, E) := isQuotientMap_qD.lift ⟨Ψ, hΨ⟩ hfac
  have hF : ∀ p, F (qD p) = Ψ p := fun p => DFunLike.congr_fun (isQuotientMap_qD.lift_comp ⟨Ψ, hΨ⟩ hfac) p
  refine ⟨F, fun z => ?_, fun t => ?_⟩
  · obtain ⟨p, rfl⟩ := qD_surjective z
    rw [hF]; exact hΨne p
  · have e : qD (1, t) = wN t := Subtype.ext (by
      change (((1 : I) : ℝ) : ℂ) * ((wN t : Dk) : ℂ) = _
      simp)
    rw [← e, hF]
    simp only [Ψ, Set.Icc.coe_one]
    norm_num

/-! ### Raising isomorphisms of families -/

theorem sum_fin_restrict {M N : ℕ} (hMN : M ≤ N) (G : ℕ → ℂ) (hG : ∀ k, M ≤ k → G k = 0) :
    ∑ k : Fin N, G k = ∑ k : Fin M, G k := by
  rw [Fin.sum_univ_eq_sum_range G N, Fin.sum_univ_eq_sum_range G M]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hMN) fun k _ hk => hG k ?_
  rw [Finset.mem_range] at hk; omega

/-- Entries of a padded matrix. -/
def padE {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (i j : ℕ) : ℂ :=
  if h : i < M ∧ j < M then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Zero padding to a larger stage. -/
def padM {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => padE A i j

theorem padE_left {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {i : ℕ} (hi : M ≤ i) (j : ℕ) : padE A i j = 0 := by
  unfold padE; rw [dite_eq_right (by omega)]

theorem padE_right {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (i : ℕ) {j : ℕ} (hj : M ≤ j) : padE A i j = 0 := by
  unfold padE; rw [dite_eq_right (by omega)]

theorem padM_conj_mul {M N : ℕ} (hMN : M ≤ N) (A : Matrix (Fin M) (Fin M) ℂ) :
    (padM A N)ᴴ * padM A N = padM (Aᴴ * A) N := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, padM, Matrix.of_apply]
  rw [sum_fin_restrict hMN (fun k => star (padE A k i) * padE A k j)
    (fun k hk => by rw [padE_left A hk, star_zero, zero_mul])]
  unfold padE
  by_cases h : (i : ℕ) < M ∧ (j : ℕ) < M
  · rw [dite_eq_left h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dite_eq_left (And.intro k.2 h.1), dite_eq_left (And.intro k.2 h.2), conjTranspose_apply]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases not_and_or.1 h with h' | h'
    · rw [dite_eq_right (fun hh => h' hh.2), star_zero, zero_mul]
    · rw [dite_eq_right (fun hh => h' hh.2 : ¬ ((k : ℕ) < M ∧ (j : ℕ) < M)), mul_zero]

theorem padM_mul_conj {M N : ℕ} (hMN : M ≤ N) (A : Matrix (Fin M) (Fin M) ℂ) :
    padM A N * (padM A N)ᴴ = padM (A * Aᴴ) N := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, padM, Matrix.of_apply]
  rw [sum_fin_restrict hMN (fun k => padE A i k * star (padE A j k))
    (fun k hk => by rw [padE_right A i hk, zero_mul])]
  unfold padE
  by_cases h : (i : ℕ) < M ∧ (j : ℕ) < M
  · rw [dite_eq_left h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dite_eq_left (And.intro h.1 k.2), dite_eq_left (And.intro h.2 k.2), conjTranspose_apply]
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases not_and_or.1 h with h' | h'
    · rw [dite_eq_right (fun hh => h' hh.1 : ¬ ((i : ℕ) < M ∧ (k : ℕ) < M)), zero_mul]
    · rw [dite_eq_right (fun hh => h' hh.1 : ¬ ((j : ℕ) < M ∧ (k : ℕ) < M)), star_zero, mul_zero]

theorem matF_pad {X : Type} [TopologicalSpace X] {f : C(X, MS)} {M N : ℕ} (hf : Good f M) (x : X) :
    matF f N x = padM (matF f M x) N := by
  ext i j
  simp only [padM, Matrix.of_apply, padE, matF]
  split_ifs with h
  · rfl
  · rcases not_and_or.1 h with h' | h'
    · exact good_entry_zero hf x (Or.inl (by omega))
    · exact good_entry_zero hf x (Or.inr (by omega))

/-- **Raising an isomorphism of families to a larger stage.** -/
def isoRaise {X : Type} [TopologicalSpace X] {f g : C(X, MS)} {M N : ℕ} (hMN : M ≤ N) (hf : Good f M)
    (hg : Good g M) (e : ProjectionIso (famOf f M hf) (famOf g M hg)) :
    ProjectionIso (famOf f N (good_mono hf hMN)) (famOf g N (good_mono hg hMN)) where
  hom x := padM (e.hom x) N
  continuous_hom := continuous_matrix fun i j => by
    simp only [padM, Matrix.of_apply, padE]
    split_ifs
    · exact e.continuous_hom.matrix_elem _ _
    · exact continuous_const
  adjoint_mul x := by
    rw [padM_conj_mul hMN, e.adjoint_mul x]
    exact (matF_pad hf x).symm
  mul_adjoint x := by
    rw [padM_mul_conj hMN, e.mul_adjoint x]
    exact (matF_pad hg x).symm

/-! ### Gluing chart sections -/

/-- **Chart sections agreeing on the circle glue to a global section.** -/
theorem glue_secs {f : C(Grass 1 2, MS)} {N : ℕ} (s0 : Sec (f.comp c0) N) (s1 : Sec (f.comp c1) N)
    (hglue : ∀ z : Dk, ‖(z : ℂ)‖ = 1 → ∀ hz' : starRingEnd ℂ (z : ℂ) ∈ Dk, s1.s z = s0.s ⟨_, hz'⟩) :
    Good f N ∧ ∃ s : Grass 1 2 → Fin N → ℂ, Continuous s ∧ ∀ P, matF f N P *ᵥ s P = s P ∧ s P ≠ 0 := by
  classical
  let a : Grass 1 2 → ℝ := fun P => (P.1 1 1).re
  let b : Grass 1 2 → ℝ := fun P => (P.1 0 0).re
  let f0 : Grass 1 2 → Fin N → ℂ := fun P =>
    if hP : P.1 1 0 / P.1 0 0 ∈ Dk then s0.s ⟨_, hP⟩ else 0
  let f1 : Grass 1 2 → Fin N → ℂ := fun P =>
    if hP : P.1 0 1 / P.1 1 1 ∈ Dk then s1.s ⟨_, hP⟩ else 0
  let s : Grass 1 2 → Fin N → ℂ := fun P => if a P ≤ b P then f0 P else f1 P
  have hent : ∀ (Y : Set (Grass 1 2)) (i j : Fin 2), Continuous fun P : Y => ((P : Grass 1 2) : Matrix _ _ ℂ) i j :=
    fun Y i j => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j
  have ha : Continuous a := Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 1 1)
  have hb : Continuous b := Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
  have hc0 : ContinuousOn f0 {P | a P ≤ b P} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (s0.cont.comp (Continuous.subtype_mk ((hent {P | a P ≤ b P} 1 0).div (hent _ 0 0)
      fun P => (region0 P.1 P.2).1) fun P => (region0 P.1 P.2).2)).congr fun P => ?_
    show _ = f0 P.1
    simp only [f0]; rw [dite_eq_left (region0 P.1 P.2).2]; rfl
  have hc1 : ContinuousOn f1 {P | b P ≤ a P} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (s1.cont.comp (Continuous.subtype_mk ((hent {P | b P ≤ a P} 0 1).div (hent _ 1 1)
      fun P => (region1 P.1 P.2).1) fun P => (region1 P.1 P.2).2)).congr fun P => ?_
    show _ = f1 P.1
    simp only [f1]; rw [dite_eq_left (region1 P.1 P.2).2]; rfl
  have hfg : ∀ P, a P = b P → f0 P = f1 P := by
    intro P hab
    obtain ⟨h0, hw⟩ := region0 P hab.le
    obtain ⟨h1, hz⟩ := region1 P hab.ge
    simp only [f0, f1, dite_eq_left hw, dite_eq_left hz]
    have hr : P.1 0 0 = P.1 1 1 := by
      rw [proj_diag_real P 0, proj_diag_real P 1]; exact congrArg _ hab.symm
    have hc11 : starRingEnd ℂ (P.1 1 1) = P.1 1 1 := by rw [proj_diag_real P 1, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (P.1 0 1 / P.1 1 1) = P.1 1 0 / P.1 0 0 := by
      rw [map_div₀, hc11, ← Complex.star_def, ← proj_herm P 0 1, hr]
    have hn : ‖P.1 0 1 / P.1 1 1‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, proj_normSq']
      have e1 : Complex.normSq (P.1 1 1) = (P.1 1 1).re * (P.1 1 1).re := by
        conv_lhs => rw [proj_diag_real P 1]
        exact Complex.normSq_ofReal _
      rw [e1]
      change b P * a P = a P * a P
      rw [hab]
    have hz' : starRingEnd ℂ (P.1 0 1 / P.1 1 1) ∈ Dk := hconj ▸ hw
    rw [hglue ⟨_, hz⟩ hn hz']
    congr 1
    exact Subtype.ext hconj.symm
  have hs : Continuous s := continuous_if_le ha hb hc0 hc1 hfg
  have cov0 : ∀ P, a P ≤ b P → ∃ y, c0 y = P ∧ s P = s0.s y := fun P hP =>
    ⟨_, c0_inv P (region0 P hP).1 (region0 P hP).2, by
      simp only [s, ite_eq_left hP, f0, dite_eq_left (region0 P hP).2]⟩
  have cov1 : ∀ P, ¬ a P ≤ b P → ∃ y, c1 y = P ∧ s P = s1.s y := fun P hP =>
    ⟨_, c1_inv P (region1 P (le_of_not_ge hP)).1 (region1 P (le_of_not_ge hP)).2, by
      simp only [s, ite_eq_right hP, f1, dite_eq_left (region1 P (le_of_not_ge hP)).2]⟩
  refine ⟨fun P n hn => ?_, s, hs, fun P => ⟨?_, ?_⟩⟩
  · by_cases hP : a P ≤ b P
    · obtain ⟨y, rfl, -⟩ := cov0 P hP
      exact s0.good y n hn
    · obtain ⟨y, rfl, -⟩ := cov1 P hP
      exact s1.good y n hn
  · by_cases hP : a P ≤ b P
    · obtain ⟨y, rfl, hsy⟩ := cov0 P hP
      rw [hsy]; exact s0.fix y
    · obtain ⟨y, rfl, hsy⟩ := cov1 P hP
      rw [hsy]; exact s1.fix y
  · by_cases hP : a P ≤ b P
    · obtain ⟨y, -, hsy⟩ := cov0 P hP
      rw [hsy]; exact s0.ne y
    · obtain ⟨y, -, hsy⟩ := cov1 P hP
      rw [hsy]; exact s1.ne y

/-! ### Sections in rank `≥ 2` -/

theorem col_fix {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsIdempotentElem P) (j : Fin N) :
    P *ᵥ (fun i => P i j) = fun i => P i j := by
  funext i
  have := congrFun (congrFun hP.eq i) j
  rw [Matrix.mul_apply] at this
  simpa [mulVec, dotProduct] using this

/-- Complex conjugation on the disk. -/
theorem conj_mem (z : Dk) : starRingEnd ℂ (z : ℂ) ∈ Dk := by
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
  have := z.2; rwa [Metric.mem_closedBall, dist_zero_right] at this

def conjD : C(Dk, Dk) := ⟨fun z => ⟨_, conj_mem z⟩,
  Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) conj_mem⟩

theorem conjD_wP (t : I) : conjD (wP t) = wN t := Subtype.ext (by
  change starRingEnd ℂ (Complex.exp (tpi * (t : ℝ))) = Complex.exp (-(tpi * (t : ℝ)))
  rw [← Complex.exp_conj]; congr 1
  simp only [tpi, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring)

/-- **Every rank-`n ≥ 2` classifying map on `ℂP¹` has a nowhere-zero section.** -/
theorem exists_section_rank {n : ℕ} (hn : 2 ≤ n) {f : C(Grass 1 2, MS)} (hf : ∀ x, (f x).1 = n) :
    ∃ N, Good f N ∧ ∃ s : Grass 1 2 → Fin N → ℂ, Continuous s ∧ ∀ P, matF f N P *ᵥ s P = s P ∧ s P ≠ 0 := by
  classical
  obtain ⟨p0, M0, hg0, hc0, ⟨e0⟩⟩ := iso_const_of_contractible (f.comp c0)
  obtain ⟨p1, M1, hg1, hc1, ⟨e1⟩⟩ := iso_const_of_contractible (f.comp c1)
  set K := max M0 M1
  let E0 := isoRaise (le_max_left M0 M1) hg0 hc0 e0
  let E1 := isoRaise (le_max_right M0 M1) hg1 hc1 e1
  have hg0K : Good (f.comp c0) K := good_mono hg0 (le_max_left _ _)
  have hg1K : Good (f.comp c1) K := good_mono hg1 (le_max_right _ _)
  set Q0 := matF f K (c0 p0)
  set Q1 := matF f K (c1 p1)
  have hA0 : ∀ z, (E0.hom z)ᴴ * E0.hom z = matF f K (c0 z) := E0.adjoint_mul
  have hA0' : ∀ z, E0.hom z * (E0.hom z)ᴴ = Q0 := E0.mul_adjoint
  have hA1 : ∀ z, (E1.hom z)ᴴ * E1.hom z = matF f K (c1 z) := E1.adjoint_mul
  have hA1' : ∀ z, E1.hom z * (E1.hom z)ᴴ = Q1 := E1.mul_adjoint
  have hQ0 : Q0 ∈ Grass n K := by
    obtain ⟨Q, hQ⟩ := hg0K p0 n (hf _)
    rw [show Q0 = Q.1 from matF_eq hQ]; exact Q.2
  have hQ1 : Q1 ∈ Grass n K := by
    obtain ⟨Q, hQ⟩ := hg1K p1 n (hf _)
    rw [show Q1 = Q.1 from matF_eq hQ]; exact Q.2
  have hcirc : ∀ t, matF f K (c0 (wP t)) = matF f K (c1 (wN t)) := fun t => by rw [chart_circle]
  -- a fixed vector of `Q₁`
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, Q1 i j ≠ 0 := by
    by_contra h
    push Not at h
    have hz : Q1 = 0 := by ext i j; exact h i j
    have := hQ1.2
    rw [hz, Matrix.rank_zero] at this
    omega
  set bv : Fin K → ℂ := fun i => Q1 i j₀
  have hb : Q1 *ᵥ bv = bv := col_fix hQ1.1.isIdempotentElem j₀
  have hb0 : bv ≠ 0 := fun h => hij (congrFun h i₀)
  -- the section over the second disk
  let σ1 : Dk → Fin K → ℂ := fun z => (E1.hom z)ᴴ *ᵥ bv
  have hσ1c : Continuous σ1 := (E1.continuous_hom.matrix_conjTranspose).matrix_mulVec continuous_const
  have hσ1fix : ∀ z, matF f K (c1 z) *ᵥ σ1 z = σ1 z := fun z => by
    simp only [σ1]
    rw [← hA1 z, mulVec_mulVec, Matrix.mul_assoc, hA1' z, ← mulVec_mulVec, hb]
  have hσ1ne : ∀ z, σ1 z ≠ 0 := fun z h0 => by
    have h : E1.hom z *ᵥ σ1 z = bv := by simp only [σ1]; rw [mulVec_mulVec, hA1' z, hb]
    rw [h0, mulVec_zero] at h
    exact hb0 h.symm
  -- the constant range on the first disk
  let W0 : Submodule ℂ (Fin K → ℂ) := LinearMap.ker (Matrix.mulVecLin Q0 - LinearMap.id)
  have hmem : ∀ v, v ∈ W0 ↔ Q0 *ᵥ v = v := fun v => by
    simp [W0, sub_eq_zero]
  have hW0 : W0 = LinearMap.range (Matrix.mulVecLin Q0) := by
    ext v
    rw [hmem, LinearMap.mem_range]
    constructor
    · intro h; exact ⟨v, h⟩
    · rintro ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [mulVec_mulVec, hQ0.1.isIdempotentElem.eq]
  have hfinC : Module.finrank ℂ W0 = n := by
    rw [hW0]; exact (Matrix.finrank_range_mulVecLin Q0).trans hQ0.2
  have hfinR : Module.finrank ℝ W0 = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ W0, Complex.finrank_real_complex, hfinC]
  have hE : 2 < Module.finrank ℝ W0 := by rw [hfinR]; omega
  -- the transported loop
  have hγmem : ∀ t : I, E0.hom (wP t) *ᵥ σ1 (wN t) ∈ W0 := fun t => by
    rw [hmem, mulVec_mulVec, ← hA0' (wP t), Matrix.mul_assoc, ← mulVec_mulVec, hA0 (wP t), hcirc, hσ1fix]
  let γ : C(I, W0) := ⟨fun t => ⟨_, hγmem t⟩, Continuous.subtype_mk
    ((E0.continuous_hom.comp continuous_wP).matrix_mulVec (hσ1c.comp continuous_wN)) _⟩
  have hγne : ∀ t, γ t ≠ 0 := fun t h0 => by
    have hv : E0.hom (wP t) *ᵥ σ1 (wN t) = 0 := congrArg Subtype.val h0
    have h := congrArg (fun v => (E0.hom (wP t))ᴴ *ᵥ v) hv
    simp only [mulVec_zero] at h
    rw [mulVec_mulVec, hA0, hcirc, hσ1fix] at h
    exact hσ1ne _ h
  have hγloop : γ 0 = γ 1 := Subtype.ext (by
    change E0.hom (wP 0) *ᵥ σ1 (wN 0) = E0.hom (wP 1) *ᵥ σ1 (wN 1)
    rw [wP_zero_one, wN_zero_one])
  obtain ⟨F, hF0, hFb⟩ := loop_ext_gen hE γ hγloop hγne
  -- the section over the first disk
  let av : Dk → Fin K → ℂ := fun z => (F (conjD z) : Fin K → ℂ)
  have hav : ∀ z, Q0 *ᵥ av z = av z := fun z => (hmem _).1 (F (conjD z)).2
  have hav0 : ∀ z, av z ≠ 0 := fun z h => hF0 _ ((Submodule.coe_eq_zero).1 h)
  let σ0 : Dk → Fin K → ℂ := fun z => (E0.hom z)ᴴ *ᵥ av z
  let S0 : Sec (f.comp c0) K :=
    { good := hg0K
      s := σ0
      cont := (E0.continuous_hom.matrix_conjTranspose).matrix_mulVec
        (continuous_subtype_val.comp (F.continuous.comp conjD.continuous))
      fix := fun z => by
        change matF f K (c0 z) *ᵥ σ0 z = σ0 z
        simp only [σ0]
        rw [← hA0 z, mulVec_mulVec, Matrix.mul_assoc, hA0' z, ← mulVec_mulVec, hav]
      ne := fun z h0 => by
        have h : E0.hom z *ᵥ σ0 z = av z := by simp only [σ0]; rw [mulVec_mulVec, hA0' z, hav]
        rw [h0, mulVec_zero] at h
        exact hav0 z h.symm }
  let S1 : Sec (f.comp c1) K :=
    { good := hg1K, s := σ1, cont := hσ1c, fix := hσ1fix, ne := hσ1ne }
  have hglue : ∀ z : Dk, ‖(z : ℂ)‖ = 1 → ∀ hz' : starRingEnd ℂ (z : ℂ) ∈ Dk, S1.s z = S0.s ⟨_, hz'⟩ := by
    intro z hz hz'
    obtain ⟨t, ht⟩ := qN_surjective ⟨z, hz⟩
    have hzt : wN t = z := congrArg Subtype.val ht
    subst hzt
    have hw : (⟨_, hz'⟩ : Dk) = wP t := Subtype.ext (by
      change starRingEnd ℂ (Complex.exp (-(tpi * (t : ℝ)))) = Complex.exp (tpi * (t : ℝ))
      rw [← Complex.exp_conj]; congr 1
      simp only [tpi, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring)
    rw [hw]
    change σ1 (wN t) = (E0.hom (wP t))ᴴ *ᵥ (F (conjD (wP t)) : Fin K → ℂ)
    rw [conjD_wP, hFb]
    change σ1 (wN t) = (E0.hom (wP t))ᴴ *ᵥ (E0.hom (wP t) *ᵥ σ1 (wN t))
    rw [mulVec_mulVec, hA0, hcirc, hσ1fix]
  obtain ⟨hG, s, hs, hfix⟩ := glue_secs S0 S1 hglue
  exact ⟨K, hG, s, hs, hfix⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
