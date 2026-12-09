module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LoopModule
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.CircleRow
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prism map from the loop module to the shifted level

For `φ ∈ (Ωₛ ∇(HM)(N))_j` (a natural family on `C ∧ Δ[j]₊`), the prism map is
`Ψ_j φ = ∑_{i ≤ j} (-1)^i φ(σ_i)(c_{i+1}) ∈ ∇(HM)(N)_{j+1}`: the sum, with signs, of the values of `φ` on the
nondegenerate `(j+1)`-simplices `τ_i = (σ_i, c_{i+1})` of the prism `Δ[j] × Δ[1]`.

* `prism_cancel`: the index bookkeeping of the prism identity, over `ℕ`;
* `face_pVal`: the face formula `d_l (φ(σ_i)(c_{i+1})) = φ(δ_l σ_i)(d_l c_{i+1})` (naturality of `φ`);
* **`prism_identity`**: `d (Ψ_{m+1} φ) = -Ψ_m (d φ)` for the alternating differentials.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Finset AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel PtSSet

theorem prism_cancel {V : Type*} [AddCommGroup V] (m : ℕ) (T S : ℕ → ℕ → V) (D : ℕ → V)
    (h1 : ∀ i l, l < i → i ≤ m + 1 → T l i = -S (i - 1) l)
    (h2 : ∀ i l, i + 1 < l → l ≤ m + 2 → i ≤ m + 1 → T l i = -S i (l - 1))
    (h3 : ∀ i, i ≤ m + 1 → T i i = D i)
    (h4 : ∀ i, i ≤ m + 1 → T (i + 1) i = -D (i + 1))
    (hD0 : D 0 = 0) (hDm : D (m + 2) = 0) :
    ∑ l ∈ range (m + 3), ∑ i ∈ range (m + 2), T l i = -∑ i ∈ range (m + 1), ∑ l ∈ range (m + 2), S i l := by
  rw [Finset.sum_comm]
  have split : ∀ i ∈ range (m + 2), ∑ l ∈ range (m + 3), T l i =
      ∑ l ∈ range i, T l i + (D i - D (i + 1)) + ∑ l ∈ Ico (i + 2) (m + 3), T l i := by
    intro i hi
    rw [mem_range] at hi
    rw [← Finset.sum_range_add_sum_Ico _ (show i ≤ m + 3 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show i < m + 3 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show i + 1 < m + 3 by omega), h3 i (by omega), h4 i (by omega)]
    abel
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' D, hD0, hDm, sub_zero, add_zero]
  have hA : ∑ i ∈ range (m + 2), ∑ l ∈ range i, T l i =
      ∑ i ∈ range (m + 1), ∑ l ∈ range (i + 1), -S i l := by
    rw [Finset.sum_range_succ' _ (m + 1), Finset.range_zero, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l hl => ?_
    rw [mem_range] at hi hl
    rw [h1 (i + 1) l (by omega) (by omega)]
    rfl
  have hB : ∑ i ∈ range (m + 2), ∑ l ∈ Ico (i + 2) (m + 3), T l i =
      ∑ i ∈ range (m + 1), ∑ l ∈ Ico (i + 1) (m + 2), -S i l := by
    rw [Finset.sum_range_succ, show Ico (m + 1 + 2) (m + 3) = (∅ : Finset ℕ) by
      ext x; simp only [mem_Ico, Finset.notMem_empty, iff_false]; omega, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show Ico (i + 2) (m + 3) = (Ico (i + 1) (m + 2)).map (addRightEmbedding 1) by
      ext x; simp only [mem_map, mem_Ico, addRightEmbedding_apply]; constructor
      · intro h; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega, Finset.sum_map]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [mem_Ico] at hl
    simp only [addRightEmbedding_apply]
    rw [h2 i (l + 1) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
  rw [hA, hB, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← neg_add,
    Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ m + 2 by omega)]

variable {M : Type} [AddCommGroup M] {N : ℕ}

/-- The circle point `c_{i+1} ∈ C_{j+1}`. -/
def cpt (j : ℕ) (i : Fin (j + 1)) : ptCircle.obj (op ⦋j + 1⦌) := ULift.up (i.succ : Fin (j + 2))

/-- The value of `φ` on the prism simplex `τ_i`. -/
def pVal {j : ℕ} (φ : MapFam ptCircle (LK M N) ⦋j⦌) (i : Fin (j + 1)) : Vec M ((sphere N).obj (op ⦋j + 1⦌)) :=
  asVec ((φ.app (op ⦋j + 1⦌) (SimplexCategory.σ i)).toFun (cpt j i))

/-- **The prism map.** -/
def psiFun {j : ℕ} (φ : MapFam ptCircle (LK M N) ⦋j⦌) : Vec M ((sphere N).obj (op ⦋j + 1⦌)) :=
  ∑ i : Fin (j + 1), ((-1 : ℤ) ^ (i : ℕ)) • pVal φ i

theorem app_congr {j : ℕ} (φ : MapFam ptCircle (LK M N) ⦋j⦌) {k : SimplexCategoryᵒᵖ} {α β : k.unop ⟶ ⦋j⦌}
    (h : α = β) {a b : ptCircle.obj k} (h' : a = b) : (φ.app k α).toFun a = (φ.app k β).toFun b := by
  subst h; subst h'; rfl

/-- The face formula. -/
theorem face_pVal {m : ℕ} (φ : MapFam ptCircle (LK M N) ⦋m + 1⦌) (l : Fin (m + 3)) (i : Fin (m + 2)) :
    push ((sphere N).map (SimplexCategory.δ l).op) (pVal φ i) =
      asVec ((φ.app (op ⦋m + 1⦌) (SimplexCategory.δ l ≫ SimplexCategory.σ i)).toFun
        (ULift.up ((circle.map (SimplexCategory.δ l).op).toFun (i.succ : Fin (m + 3))))) :=
  (φ.nat (SimplexCategory.δ l).op (SimplexCategory.σ i) (cpt (m + 1) i)).symm

theorem neg_one_pow_succ_add (a b : ℕ) : ((-1 : ℤ)) ^ (a + (b + 1)) = -((-1 : ℤ) ^ (b + a)) := by
  rw [show a + (b + 1) = (b + a) + 1 by omega, pow_succ]; ring

theorem circle_face_elt' {m : ℕ} (l : Fin (m + 3)) (j : Fin (m + 3)) :
    ((circle.map (SimplexCategory.δ l).op).toFun j : ℕ) =
      if (j : ℕ) ≤ l then (if (j : ℕ) < m + 2 then (j : ℕ) else 0) else (j : ℕ) - 1 :=
  circle_face_val (m := m + 1) l j

section FaceCases

variable {m : ℕ} (φ : MapFam ptCircle (LK M N) ⦋m + 1⦌)

theorem circle_elt_eq {l : Fin (m + 3)} {x : Fin (m + 3)} {y : Fin (m + 2)}
    (h : (if (x : ℕ) ≤ l then (if (x : ℕ) < m + 2 then (x : ℕ) else 0) else (x : ℕ) - 1) = y) :
    (ULift.up ((circle.map (SimplexCategory.δ l).op).toFun x) : ptCircle.obj (op ⦋m + 1⦌)) = ULift.up y :=
  congrArg ULift.up (Fin.ext ((circle_face_elt' l x).trans h))

/-- Faces below the prism step. -/
theorem face_lt (l : Fin (m + 2)) (i : Fin (m + 1)) (H : l ≤ i.castSucc) :
    push ((sphere N).map (SimplexCategory.δ l.castSucc).op) (pVal φ i.succ) =
      asVec ((φ.app (op ⦋m + 1⦌) (SimplexCategory.σ i ≫ SimplexCategory.δ l)).toFun (cpt m i)) := by
  rw [face_pVal]
  refine congrArg asVec (app_congr φ (SimplexCategory.δ_comp_σ_of_le H) (circle_elt_eq ?_))
  rw [Fin.le_def] at H
  simp only [Fin.val_castSucc, Fin.val_succ] at H ⊢
  split_ifs <;> omega

/-- Faces above the prism step. -/
theorem face_gt (l : Fin (m + 2)) (i : Fin (m + 1)) (H : i.castSucc < l) :
    push ((sphere N).map (SimplexCategory.δ l.succ).op) (pVal φ i.castSucc) =
      asVec ((φ.app (op ⦋m + 1⦌) (SimplexCategory.σ i ≫ SimplexCategory.δ l)).toFun (cpt m i)) := by
  rw [face_pVal]
  refine congrArg asVec (app_congr φ (SimplexCategory.δ_comp_σ_of_gt H) (circle_elt_eq ?_))
  rw [Fin.lt_def] at H
  simp only [Fin.val_castSucc, Fin.val_succ] at H ⊢
  split_ifs <;> omega

/-- The diagonal face `l = i`. -/
theorem face_self (i : Fin (m + 2)) :
    push ((sphere N).map (SimplexCategory.δ i.castSucc).op) (pVal φ i) =
      asVec ((φ.app (op ⦋m + 1⦌) (𝟙 _)).toFun (ULift.up (⟨i, by omega⟩ : Fin (m + 2)))) := by
  rw [face_pVal]
  refine congrArg asVec (app_congr φ SimplexCategory.δ_comp_σ_self (circle_elt_eq ?_))
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- The diagonal face `l = i + 1`, interior case. -/
theorem face_succ (i : Fin (m + 2)) (hi : (i : ℕ) + 1 < m + 2) :
    push ((sphere N).map (SimplexCategory.δ i.succ).op) (pVal φ i) =
      asVec ((φ.app (op ⦋m + 1⦌) (𝟙 _)).toFun (ULift.up (⟨i + 1, hi⟩ : Fin (m + 2)))) := by
  rw [face_pVal]
  refine congrArg asVec (app_congr φ SimplexCategory.δ_comp_σ_succ (circle_elt_eq ?_))
  simp only [Fin.val_succ]
  split_ifs <;> omega

/-- The diagonal face `l = i + 1`, last case: the base point. -/
theorem face_succ_last :
    push ((sphere N).map (SimplexCategory.δ (Fin.last (m + 1)).succ).op) (pVal φ (Fin.last (m + 1))) = 0 := by
  rw [face_pVal]
  rw [app_congr φ SimplexCategory.δ_comp_σ_succ (circle_elt_eq (y := 0) (by simp))]
  exact (φ.app (op ⦋m + 1⦌) (𝟙 _)).map_point

end FaceCases

/-- **The prism identity** `d Ψ_{m+1} φ = -Ψ_m (d φ)`. -/
theorem prism_identity {m : ℕ} (φ : MapFam ptCircle (LK M N) ⦋m + 1⦌) :
    ∑ l : Fin (m + 3), ((-1 : ℤ) ^ (l : ℕ)) • push ((sphere N).map (SimplexCategory.δ l).op) (psiFun φ) =
      -∑ l : Fin (m + 2), ((-1 : ℤ) ^ (l : ℕ)) • psiFun (MapFam.restrict (SimplexCategory.δ l) φ) := by
  classical
  let V := Vec M ((sphere N).obj (op ⦋m + 1⦌))
  let T : ℕ → ℕ → V := fun l i => if h : l < m + 3 ∧ i < m + 2 then
    ((-1 : ℤ) ^ (l + i)) • push ((sphere N).map (SimplexCategory.δ ⟨l, h.1⟩).op) (pVal φ ⟨i, h.2⟩) else 0
  let S : ℕ → ℕ → V := fun i l => if h : i < m + 1 ∧ l < m + 2 then
    ((-1 : ℤ) ^ (i + l)) • asVec ((φ.app (op ⦋m + 1⦌) (SimplexCategory.σ ⟨i, h.1⟩ ≫ SimplexCategory.δ ⟨l, h.2⟩)).toFun
      (cpt m ⟨i, h.1⟩)) else 0
  let D : ℕ → V := fun i => if h : i < m + 2 then
    asVec ((φ.app (op ⦋m + 1⦌) (𝟙 _)).toFun (ULift.up (⟨i, h⟩ : Fin (m + 2)))) else 0
  have hpush : ∀ (l : Fin (m + 3)) (x : Fin (m + 2) → Vec M ((sphere N).obj (op ⦋m + 1 + 1⦌))),
      push ((sphere N).map (SimplexCategory.δ l).op) (∑ i, x i) = ∑ i, push ((sphere N).map (SimplexCategory.δ l).op) (x i) :=
    fun l x => map_sum (pushHom (M := M) ((sphere N).map (SimplexCategory.δ l).op)) x univ
  have hsmul : ∀ (l : Fin (m + 3)) (z : ℤ) (x : Vec M _),
      push ((sphere N).map (SimplexCategory.δ l).op) (z • x) = z • push ((sphere N).map (SimplexCategory.δ l).op) x :=
    fun l z x => map_zsmul (pushHom (M := M) ((sphere N).map (SimplexCategory.δ l).op)) z x
  have hLHS : ∑ l : Fin (m + 3), ((-1 : ℤ) ^ (l : ℕ)) • push ((sphere N).map (SimplexCategory.δ l).op) (psiFun φ) =
      ∑ l ∈ range (m + 3), ∑ i ∈ range (m + 2), T l i := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ∑ i ∈ range (m + 2), T l i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (T l), psiFun, hpush, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T, dite_eq_left (And.intro l.isLt i.isLt), Fin.eta, hsmul, smul_smul, pow_add]
  have hRHS : ∑ l : Fin (m + 2), ((-1 : ℤ) ^ (l : ℕ)) • psiFun (MapFam.restrict (SimplexCategory.δ l) φ) =
      ∑ i ∈ range (m + 1), ∑ l ∈ range (m + 2), S i l := by
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun l => ∑ i ∈ range (m + 1), S i l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => S i l), psiFun, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S, dite_eq_left (And.intro i.isLt l.isLt), Fin.eta, smul_smul, pow_add, mul_comm]
    rfl
  rw [hLHS, hRHS]
  refine prism_cancel m T S D ?_ ?_ ?_ ?_ ?_ ?_
  · intro i l hl hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have key := face_lt φ ⟨l, by omega⟩ ⟨i', by omega⟩ (by rw [Fin.le_def]; simp; omega)
    simp only [T, S]
    rw [dite_eq_left (show l < m + 3 ∧ i' + 1 < m + 2 by omega), dite_eq_left (show i' + 1 - 1 < m + 1 ∧ l < m + 2 by omega)]
    rw [neg_one_pow_succ_add, neg_smul]
    exact congrArg (fun x => -((-1 : ℤ) ^ (i' + l) • x)) key
  · intro i l hl hl2 hi
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have key := face_gt φ ⟨l', by omega⟩ ⟨i, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    simp only [T, S]
    rw [dite_eq_left (show l' + 1 < m + 3 ∧ i < m + 2 by omega), dite_eq_left (show i < m + 1 ∧ l' + 1 - 1 < m + 2 by omega)]
    rw [show l' + 1 + i = l' + (i + 1) by omega, neg_one_pow_succ_add, neg_smul]
    convert congrArg (fun x => -((-1 : ℤ) ^ (i + l') • x)) key using 3
    all_goals (try rfl)
    all_goals (congr 2 <;> simp)
  · intro i hi
    have key := face_self φ ⟨i, by omega⟩
    simp only [T, D]
    rw [dite_eq_left (show i < m + 3 ∧ i < m + 2 by omega), dite_eq_left (show i < m + 2 by omega)]
    rw [show i + i = 2 * i by ring, pow_mul, neg_one_sq, one_pow, one_smul]
    exact key
  · intro i hi
    simp only [T, D]
    rw [dite_eq_left (show i + 1 < m + 3 ∧ i < m + 2 by omega)]
    rw [show i + 1 + i = i + (i + 1) by omega, neg_one_pow_succ_add, show i + i = 2 * i by ring, pow_mul,
      neg_one_sq, one_pow, neg_smul, one_smul]
    congr 1
    rcases Nat.lt_or_ge (i + 1) (m + 2) with h | h
    · rw [dite_eq_left h]
      exact face_succ φ ⟨i, by omega⟩ h
    · rw [dite_eq_right (by omega)]
      obtain rfl : i = m + 1 := by omega
      exact face_succ_last φ
  · simp only [D]
    rw [dite_eq_left (show 0 < m + 2 by omega)]
    exact (φ.app (op ⦋m + 1⦌) (𝟙 _)).map_point
  · simp only [D]
    rw [dite_eq_right (show ¬ (m + 2 < m + 2) by omega)]

/-- `Ψ_j` is additive. -/
def psiHom (j : ℕ) : MapFam ptCircle (LK M N) ⦋j⦌ →+ Vec M ((sphere N).obj (op ⦋j + 1⦌)) where
  toFun φ := ((-1 : ℤ) ^ j) • psiFun φ
  map_zero' := by
    rw [show psiFun (0 : MapFam ptCircle (LK M N) ⦋j⦌) = 0 from
      Finset.sum_eq_zero fun i _ => by
        rw [show pVal (0 : MapFam ptCircle (LK M N) ⦋j⦌) i = 0 from rfl, smul_zero], smul_zero]
  map_add' φ ψ := by
    rw [← smul_add]
    congr 1
    rw [psiFun, psiFun, psiFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_add]
    rfl

theorem psiFun_zsmul {j : ℕ} (z : ℤ) (φ : MapFam ptCircle (LK M N) ⦋j⦌) : psiFun (z • φ) = z • psiFun φ := by
  have h := map_zsmul (psiHom (M := M) (N := N) j) z φ
  change ((-1 : ℤ) ^ j) • psiFun (z • φ) = z • (((-1 : ℤ) ^ j) • psiFun φ) at h
  have h2 := congrArg (((-1 : ℤ) ^ j) • ·) h
  simp only [smul_smul, smul_comm z, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
  rw [h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem psiFun_sum {j : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → MapFam ptCircle (LK M N) ⦋j⦌) :
    psiFun (∑ i ∈ s, φ i) = ∑ i ∈ s, psiFun (φ i) := by
  have h := map_sum (psiHom (M := M) (N := N) j) φ s
  change ((-1 : ℤ) ^ j) • psiFun (∑ i ∈ s, φ i) = ∑ i ∈ s, ((-1 : ℤ) ^ j) • psiFun (φ i) at h
  rw [← Finset.smul_sum] at h
  have h2 := congrArg (((-1 : ℤ) ^ j) • ·) h
  simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] using h2

theorem psi_comm (j : ℕ) (φ : MapFam ptCircle (LK M N) ⦋j + 1⦌) :
    ∑ l : Fin (j + 3), ((-1 : ℤ) ^ (l : ℕ)) • push ((sphere N).map (SimplexCategory.δ l).op)
        (((-1 : ℤ) ^ (j + 1)) • psiFun φ) =
      ((-1 : ℤ) ^ j) • psiFun (∑ l : Fin (j + 2), ((-1 : ℤ) ^ (l : ℕ)) • MapFam.restrict (SimplexCategory.δ l) φ) := by
  have hs : ∀ l : Fin (j + 3), push ((sphere N).map (SimplexCategory.δ l).op) (((-1 : ℤ) ^ (j + 1)) • psiFun φ) =
      ((-1 : ℤ) ^ (j + 1)) • push ((sphere N).map (SimplexCategory.δ l).op) (psiFun φ) :=
    fun l => map_zsmul (pushHom (M := M) ((sphere N).map (SimplexCategory.δ l).op)) _ _
  simp only [hs, smul_comm _ ((-1 : ℤ) ^ (j + 1)), ← Finset.smul_sum]
  rw [prism_identity φ, psiFun_sum]
  simp only [psiFun_zsmul]
  rw [pow_succ, mul_smul, smul_neg, neg_smul, one_smul, neg_neg]

theorem alt_d_apply (X : SimplicialObject (ModuleCat.{0} ℤ)) (n : ℕ) (x : X _⦋n + 1⦌) :
    (((alternatingFaceMapComplex _).obj X).d (n + 1) n).hom x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • (X.δ i).hom x := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply]
  simp

variable (M N)

theorem psi_comm_hom (j : ℕ) :
    ModuleCat.ofHom (psiHom (M := M) (N := N) (j + 1)).toIntLinearMap ≫
        ((alternatingFaceMapComplex _).obj (levelModule M N)).d (j + 1 + 1) (j + 1) =
      ((alternatingFaceMapComplex _).obj (loopModule M N)).d (j + 1) j ≫
        ModuleCat.ofHom (psiHom (M := M) (N := N) j).toIntLinearMap := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (φ : MapFam ptCircle (LK M N) ⦋j + 1⦌) => ?_)
  change (((alternatingFaceMapComplex _).obj (levelModule M N)).d (j + 1 + 1) (j + 1)).hom
      (psiHom (M := M) (N := N) (j + 1) φ) =
    psiHom (M := M) (N := N) j ((((alternatingFaceMapComplex _).obj (loopModule M N)).d (j + 1) j).hom φ)
  exact (alt_d_apply (levelModule M N) (j + 1) _).trans ((psi_comm (M := M) (N := N) j φ).trans
    (congrArg (psiHom (M := M) (N := N) j) (alt_d_apply (loopModule M N) j φ).symm))

/-- **The prism chain map** `alt(Ωₛ ∇(HM)(N)) ⟶ truncate (alt ∇(HM)(N))` (shift by one). -/
def psiChain : (alternatingFaceMapComplex _).obj (loopModule M N) ⟶
    ChainComplex.truncate.obj ((alternatingFaceMapComplex _).obj (levelModule M N)) where
  f j := ModuleCat.ofHom (psiHom (M := M) (N := N) j).toIntLinearMap
  comm' i j h := by
    obtain rfl : i = j + 1 := h.symm
    exact psi_comm_hom M N j

end StableAdams.ConnectiveComplexKTheory.HZ
