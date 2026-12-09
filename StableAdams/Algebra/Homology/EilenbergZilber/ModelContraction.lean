module

public import StableAdams.Algebra.Homology.EilenbergZilber.TotalChains
public import Mathlib.Algebra.Group.End
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Module
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The total complex of the models is contractible

For the model `M P Q = Δ[P] ⊠ Δ[Q]`, the total complex is `C(Δ[P]) ⊗ C(Δ[Q])`. With the cone
contraction `s` (prepend `0`) of `C(Δ[P])` and `C(Δ[Q])`, the map
`hT = s ⊗ 1 + ιε ⊗ s` satisfies `dT hT + hT dT = id` in positive degrees and
`dT hT = id - augT · (v₀ ⊗ v₀)` in degree `0` (`totModel_contraction`, `totModel_contraction_zero`).

* **`exists_dT_eq`**, **`exists_dT_eq_of_aug`**: positive-degree total cycles of the models are
  boundaries, and so are `0`-chains of augmentation `0`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

variable {S : Bis}

variable (S) in
/-- The augmentation of total `0`-chains. -/
def augT : CT S 0 →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

lemma augT_mkT (h : 0 + 0 = 0) (s : cell S 0 0) (z : ℤ) : augT S (single (mkT 0 0 h s) z) = z := by
  simp [augT]

/-- **The augmentation kills boundaries.** -/
lemma augT_dT (c : CT S 1) : augT S (dT S 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change augT S (dT S 0 (single (mkT p q h s) z)) = 0
    rw [dT_mkT, map_zsmul]
    convert smul_zero z
    have hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by simp at h; omega
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [dTgen, hpart, vpart, vS, Fin.sum_univ_two, map_add, map_neg, augT_mkT]
    · simp [dTgen, hpart, vpart, hS, Fin.sum_univ_two, map_add, map_neg, augT_mkT]

variable {P Q : ℕ}

/-- The vertex `0` of `Δ[P]`. -/
abbrev c0 (P : ℕ) : ⦋0⦌ ⟶ ⦋P⦌ := SimplexCategory.const ⦋0⦌ ⦋P⦌ 0

/-- The contraction on generators. -/
def hTgen (n : ℕ) : (p q : ℕ) → p + q = n → Mc P Q p q → CT (M P Q) (n + 1)
  | 0, q, _, x => single (mkT (0 + 1) q (by omega) ((pre x.1, x.2) : Mc P Q (0 + 1) q)) 1 +
      single (mkT 0 (q + 1) (by omega) ((c0 P, pre x.2) : Mc P Q 0 (q + 1))) 1
  | p + 1, q, _, x =>
      single (mkT (p + 1 + 1) q (by omega) ((pre x.1, x.2) : Mc P Q (p + 1 + 1) q)) 1

/-- **The contraction of the total chains of `M P Q`.** -/
def hT (n : ℕ) : CT (M P Q) n →+ CT (M P Q) (n + 1) :=
  Finsupp.liftAddHom fun g => zmultiplesHom _ (hTgen n g.1.1.1 g.1.1.2 g.1.2 g.2)

lemma hT_mkT (n p q : ℕ) (h : p + q = n) (x : Mc P Q p q) (z : ℤ) :
    hT n (single (mkT p q h x) z) = z • hTgen n p q h x := by
  simp [hT]

lemma hT_sum_smul {ι : Type*} (t : Finset ι) (n : ℕ) (c : ι → ℤ) (p q : ℕ) (h : p + q = n)
    (x : ι → Mc P Q p q) :
    hT n (∑ i ∈ t, c i • single (mkT p q h (x i)) 1) = ∑ i ∈ t, c i • hTgen n p q h (x i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hT_mkT, one_smul]

/-- Horizontal faces of a prepended cell. -/
lemma hS_pre {n p q : ℕ} (h : p + 1 + q = n) (a : ⦋p + 1⦌ ⟶ ⦋P⦌) (b : ⦋q⦌ ⟶ ⦋Q⦌) :
    hS (S := M P Q) (p + 1) q h ((pre a, b) : Mc P Q (p + 1 + 1) q) =
      single (mkT (p + 1) q h ((a, b) : Mc P Q (p + 1) q)) 1 -
        ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          single (mkT (p + 1) q h ((pre (δ k ≫ a), b) : Mc P Q (p + 1) q)) 1 := by
  rw [hS, Fin.sum_univ_succ]
  simp only [act_M, Category.id_comp, δ_zero_pre, δ_succ_pre, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Horizontal faces of a prepended vertex. -/
lemma hS_pre_zero {n q : ℕ} (h : 0 + q = n) (a : ⦋0⦌ ⟶ ⦋P⦌) (b : ⦋q⦌ ⟶ ⦋Q⦌) :
    hS (S := M P Q) 0 q h ((pre a, b) : Mc P Q (0 + 1) q) =
      single (mkT 0 q h ((a, b) : Mc P Q 0 q)) 1 -
        single (mkT 0 q h ((SimplexCategory.const ⦋0⦌ ⦋P⦌ 0, b) : Mc P Q 0 q)) 1 := by
  rw [hS, Fin.sum_univ_two]
  simp only [act_M, Category.id_comp, δ_zero_pre, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_smul, sub_eq_add_neg]
  rw [show (1 : Fin 2) = 1 from rfl, δ_one_pre]

/-- Vertical faces of `(v₀, pre b)`. -/
lemma vS_c0_pre {n q : ℕ} (h : 0 + (q + 1) = n) (b : ⦋q + 1⦌ ⟶ ⦋Q⦌) :
    vS (S := M P Q) 0 (q + 1) h ((c0 P, pre b) : Mc P Q 0 (q + 1 + 1)) =
      single (mkT 0 (q + 1) h ((c0 P, b) : Mc P Q 0 (q + 1))) 1 -
        ∑ k : Fin (q + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          single (mkT 0 (q + 1) h ((c0 P, pre (δ k ≫ b)) : Mc P Q 0 (q + 1))) 1 := by
  rw [vS, Fin.sum_univ_succ]
  simp only [act_M, Category.id_comp, δ_zero_pre, δ_succ_pre, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Vertical faces of `(v₀, pre b)` for a vertex `b`. -/
lemma vS_c0_pre_zero {n : ℕ} (h : 0 + 0 = n) (b : ⦋0⦌ ⟶ ⦋Q⦌) :
    vS (S := M P Q) 0 0 h ((c0 P, pre b) : Mc P Q 0 (0 + 1)) =
      single (mkT 0 0 h ((c0 P, b) : Mc P Q 0 0)) 1 -
        single (mkT 0 0 h ((c0 P, SimplexCategory.const ⦋0⦌ ⦋Q⦌ 0) : Mc P Q 0 0)) 1 := by
  rw [vS, Fin.sum_univ_two]
  simp only [act_M, Category.id_comp, δ_zero_pre, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_smul, sub_eq_add_neg]
  rw [show (1 : Fin 2) = 1 from rfl, δ_one_pre]

lemma alt_two_const {A : Type*} [AddCommGroup A] (c : A) :
    ∑ x : Fin (0 + 2), ((-1 : ℤ) ^ (x : ℕ)) • c = 0 := by
  simp [Fin.sum_univ_two]

/-- **The cone identity for the total model complex** in positive degrees. -/
theorem totModel_contraction (n : ℕ) (c : CT (M P Q) (n + 1)) :
    dT _ (n + 1) (hT (n + 1) c) + hT n (dT _ n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hc, hc']
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, x⟩ := g
    change dT _ (n + 1) (hT (n + 1) (single (mkT p q h x) z)) +
      hT n (dT _ n (single (mkT p q h x) z)) = single (mkT p q h x) z
    rw [hT_mkT, dT_mkT, map_zsmul, map_zsmul, ← smul_add]
    rw [show single (mkT p q h x) z = z • single (mkT p q h x) 1 from
      (smul_single_one _ _).symm]
    congr 1
    obtain ⟨a, b⟩ := x
    cases p with
    | zero =>
      cases q with
      | zero => simp at h
      | succ q =>
        simp only [hTgen, map_add, dT_mkT, one_smul, dTgen, hpart, vpart, pow_zero, pow_one,
          hS_pre_zero, vS_c0_pre, zero_add]
        simp only [hS, vS, hT_sum_smul, map_sub, map_add, map_neg, map_zsmul, map_sum, hTgen,
          act_M, Category.id_comp, Category.comp_id, one_smul, neg_smul, map_zero, zero_add, c0, hT_mkT,
            smul_add, Finset.sum_add_distrib, alt_two_const]
        module
    | succ p =>
      cases p with
      | zero =>
        cases q with
        | zero =>
          simp only [hTgen, dT_mkT, one_smul, dTgen, hpart, vpart, hS_pre, map_add, map_zsmul,
            smul_zero, add_zero, map_zero]
          simp only [hS, vS, hT_sum_smul, map_sub, map_add, map_neg, map_zsmul, map_sum, hTgen,
            act_M, Category.id_comp, Category.comp_id, one_smul, neg_smul, map_zero, zero_add, c0, hT_mkT,
            smul_add, Finset.sum_add_distrib, alt_two_const,
            Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
          module
        | succ q =>
          simp only [hTgen, dT_mkT, one_smul, dTgen, hpart, vpart, hS_pre, map_add, map_zsmul]
          simp only [hS, vS, hT_sum_smul, map_sub, map_add, map_neg, map_zsmul, map_sum, hTgen,
            act_M, Category.id_comp, Category.comp_id, one_smul, neg_smul, map_zero, zero_add, c0, hT_mkT,
            smul_add, Finset.sum_add_distrib, alt_two_const,
            Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, pow_succ]
          module
      | succ p =>
        cases q with
        | zero =>
          simp only [hTgen, dT_mkT, one_smul, dTgen, hpart, vpart, hS_pre, map_add, map_zsmul,
            smul_zero, add_zero, map_zero]
          simp only [hS, vS, hT_sum_smul, map_sub, map_add, map_neg, map_zsmul, map_sum, hTgen,
            act_M, Category.id_comp, Category.comp_id, one_smul, neg_smul, map_zero, zero_add, c0, hT_mkT,
            smul_add, Finset.sum_add_distrib, alt_two_const]
          module
        | succ q =>
          simp only [hTgen, dT_mkT, one_smul, dTgen, hpart, vpart, hS_pre, map_add, map_zsmul]
          simp only [hS, vS, hT_sum_smul, map_sub, map_add, map_neg, map_zsmul, map_sum, hTgen,
            act_M, Category.id_comp, Category.comp_id, one_smul, neg_smul, map_zero, zero_add, c0, hT_mkT,
            smul_add, Finset.sum_add_distrib, alt_two_const,
            pow_succ]
          module

/-- The vertex `v₀ ⊗ v₀` of the total model complex. -/
abbrev vtxT (P Q : ℕ) : TG (M P Q) 0 :=
  mkT 0 0 rfl ((SimplexCategory.const ⦋0⦌ ⦋P⦌ 0, SimplexCategory.const ⦋0⦌ ⦋Q⦌ 0) : Mc P Q 0 0)

/-- **The cone identity for the total model complex in degree `0`.** -/
theorem totModel_contraction_zero (c : CT (M P Q) 0) :
    dT _ 0 (hT 0 c) = c - single (vtxT P Q) (augT _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, map_add, hc, hc', map_add, single_add]
    abel
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, x⟩ := g
    have hp : p = 0 := by simp at h; omega
    have hq : q = 0 := by simp at h; omega
    subst hp hq
    change dT _ 0 (hT 0 (single (mkT 0 0 h x) z)) =
      single (mkT 0 0 h x) z - single (vtxT P Q) (augT _ (single (mkT 0 0 h x) z))
    rw [hT_mkT, map_zsmul, augT_mkT]
    rw [show single (mkT 0 0 h x) z = z • single (mkT 0 0 h x) 1 from
      (smul_single_one _ _).symm, show single (vtxT P Q) z = z • single (vtxT P Q) 1 from
      (smul_single_one _ _).symm, ← smul_sub]
    congr 1
    obtain ⟨a, b⟩ := x
    simp only [hTgen, map_add, dT_mkT, one_smul, dTgen, hpart, vpart, pow_zero, hS_pre_zero,
      vS_c0_pre_zero, zero_add, smul_zero, add_zero]
    simp only [c0, vtxT]
    abel

/-- **Positive-degree total cycles of the models are boundaries.** -/
theorem exists_dT_eq {n : ℕ} (w : CT (M P Q) (n + 1)) (hw : dT _ n w = 0) :
    ∃ y : CT (M P Q) (n + 2), dT _ (n + 1) y = w := by
  refine ⟨hT (n + 1) w, ?_⟩
  have h := totModel_contraction n w
  rwa [hw, map_zero, add_zero] at h

/-- **Total `0`-chains of the models of augmentation `0` are boundaries.** -/
theorem exists_dT_eq_of_aug (w : CT (M P Q) 0) (hw : augT _ w = 0) :
    ∃ y : CT (M P Q) 1, dT _ 0 y = w := by
  refine ⟨hT 0 w, ?_⟩
  rw [totModel_contraction_zero, hw, single_zero, sub_zero]

end Diag

end StableAdams.EtaleHomotopyType
