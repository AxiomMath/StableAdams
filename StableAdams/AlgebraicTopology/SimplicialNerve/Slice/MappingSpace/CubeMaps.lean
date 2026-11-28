module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.GlobalCoordinates
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.Simplex
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.IntervalMaps
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube maps of a simplex of `Map^R_{Q_d}(u, v)` and the positive relations

`ΓF σ : Qⁿ → C(A, P)` and `ΓG σ t B : (I × Qⁿ) × I^B → C(A, d_t)` are the interval maps of `σ` from the
first vertex to `n + 1` and to the suffix vertex `t`. On the face `t_j = 1` of `Qⁿ` the interval factors
through the initial vertex `j`, where it is an identity, so it forgets the earlier coordinates: both
maps are constant on the positive relations (`ΓF_rel`, `ΓG_rel`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- **Composition with a transported identity.** -/
lemma eComp_eqId {A X Y Z : O} (e₁ : A = X) (e₂ : A = Y) {U : SimplexCategoryᵒᵖ}
    (g : (EnrichedCategory.Hom (V := SSet.{v}) Y Z).obj U) :
    (eComp SSet.{v} X Y Z).app U ((eqToHom (homEq e₁ e₂)).app U ((eId SSet.{v} A).app U PUnit.unit), g) =
      (eqToHom (homEq (e₂.symm.trans e₁) rfl)).app U g := by
  subst e₁ e₂
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{v} A Z) U) g

variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

lemma zero_lt_succ' : (0 : Fin (n + 1 + 1)).val < n + 1 := Nat.succ_pos n

lemma succ_castSucc_ne_zero (j : Fin n) : (j.succ.castSucc : Fin (n + 1 + 1)) ≠ 0 := by
  rw [Ne, Fin.ext_iff]; simp

lemma succ_castSucc_ne_last (j : Fin n) : (j.succ.castSucc : Fin (n + 1 + 1)) ≠ Fin.last _ :=
  (Fin.castSucc_lt_last _).ne

lemma zero_ne_last'' : (0 : Fin (n + 1 + 1)) ≠ Fin.last _ := by
  rw [Ne, Fin.ext_iff]; simp

lemma Xc_zero : Xc K d A P n (pv m (0 : Fin (n + 1 + 1))) = A := Xc_pv' zero_lt_succ'

lemma Sσ_X (σ : (RM uA vP).obj (op ⦋n⦌)) (a : Fin (n + 1 + 1 + m + 1)) (ha) :
    (Sσ σ).X a ha = Xc K d A P n a := rfl

/-- **The interval map `[0, t]` of `σ`**, `(I × Qⁿ) × I^B → C(A, d_t)`. -/
noncomputable def ΓG (σ : (RM uA vP).obj (op ⦋n⦌)) (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B) :
    ((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B ⟶ EnrichedCategory.Hom (V := SSet.{v}) A (ob K d t hB.vert) :=
  asmG B ≫ (Sσ σ).Φ (pv m 0) (sv (n + 1) t) (Mg n B) (iadm_Mg hB) ≫
    eqToHom (homEq ((Sσ_X σ _ _).trans (Xc_pv' zero_lt_succ')) ((Sσ_X σ _ _).trans (Xc_sv t hB.vert)))

/-- **The interval map `[0, n + 1]` of `σ`**, `Qⁿ → C(A, P)`. -/
noncomputable def ΓF (σ : (RM uA vP).obj (op ⦋n⦌)) : cube.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P :=
  asmF ≫ (Sσ σ).Φ (pv m 0) (pv m (Fin.last (n + 1))) (Mp n m) iadm_Mp ≫
    eqToHom (homEq ((Sσ_X σ _ _).trans (Xc_pv' zero_lt_succ')) ((Sσ_X σ _ _).trans Xc_P))

lemma ΓG_app (σ : (RM uA vP).obj (op ⦋n⦌)) (t B hB) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U)
    (z : (cube.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (ΓG σ t B hB).app U (((a, z), c) : (((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eqToHom (homEq ((Sσ_X σ _ _).trans (Xc_pv' zero_lt_succ')) ((Sσ_X σ _ _).trans (Xc_sv t hB.vert)))).app U
        (((Sσ σ).Φ (pv m 0) (sv (n + 1) t) (Mg n B) (iadm_Mg hB)).app U (gc (glo (zp z a) (wext c)) (Mg n B))) := rfl

lemma ΓF_app (σ : (RM uA vP).obj (op ⦋n⦌)) {U : SimplexCategoryᵒᵖ} (z : (cube.{v} n).obj U) :
    (ΓF σ).app U z = (eqToHom (homEq ((Sσ_X σ _ _).trans (Xc_pv' zero_lt_succ')) ((Sσ_X σ _ _).trans Xc_P))).app U
      (((Sσ σ).Φ (pv m 0) (pv m (Fin.last (n + 1))) (Mp n m) iadm_Mp).app U
        (gc (glo (zp z (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U)) (Mp n m))) := rfl

/-! ### The positive face of the initial block -/

/-- **On `t_j = 1` an interval from `0` forgets the coordinates below `j`.** -/
theorem Sσ_drop (σ : (RM uA vP).obj (op ⦋n⦌)) (j : Fin n) (b : Fin (n + 1 + 1 + m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) (pv m 0) b M) (hj : pv m (j.succ.castSucc) ∈ M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U)
    (hc : cv c (crd _ hj) = CubeNerve.cst 1 U) :
    ((Sσ σ).Φ _ _ M h).app U c = (eqToHom (homEq ((Xc_pv (succ_castSucc_ne_last j)).trans (Xc_zero (K := K) (d := d) (P := P) (n := n)).symm)
      rfl)).app U (((Sσ σ).Φ _ b _ (h.suf hj)).app U ((resC (Finset.filter_subset _ M)).app U c)) := by
  rw [(Sσ σ).pos _ _ M h _ hj U c hc, Sσ_init σ 0 _ zero_ne_last'' (succ_castSucc_ne_last j) _ (h.pre hj)]
  exact eComp_eqId (Xc_zero (K := K) (d := d) (P := P) (n := n)).symm (Xc_pv (succ_castSucc_ne_last j)).symm _

/-- **`ΓG σ` is constant on the positive relations.** -/
theorem ΓG_rel (σ : (RM uA vP).obj (op ⦋n⦌)) (t B hB) {U : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{v}).obj U)
    (z z' : (cube.{v} n).obj U) (c : (Cb.{v} B).obj U) (hr : Rel (lab.{v} (n := n)) z z') :
    (ΓG σ t B hB).app U (((a, z), c) : (((Δ[1] : SSet.{v}) ⊗ cube.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (ΓG σ t B hB).app U ((a, z'), c) := by
  obtain ⟨j, hz, hz', hag⟩ := hr
  have hk : pv m (j.succ.castSucc) ∈ Mg n B := pv_mem_Mg (succ_castSucc_ne_zero j)
  rw [ΓG_app, ΓG_app, Sσ_drop σ j _ _ _ hk _ (by change glo _ _ _ = _; rw [glo_pv, zp_pos]; exact isOne_eq_cst hz),
    Sσ_drop σ j _ _ _ hk _ (by change glo _ _ _ = _; rw [glo_pv, zp_pos]; exact isOne_eq_cst hz')]
  congr 3
  funext k
  obtain ⟨⟨k⟩, hk'⟩ := k
  have hk1 := (Finset.mem_filter.1 hk').2
  change glo (zp z a) (wext c) k = glo (zp z' a) (wext c) k
  rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j', rfl⟩
  · rw [glo_pv, glo_pv]
    induction i using Fin.lastCases with
    | last => rw [zp_last, zp_last]
    | cast i =>
      induction i using Fin.cases with
      | zero => exact absurd (pv_lt_pv.1 hk1) (not_lt.2 (Fin.zero_le _))
      | succ i =>
        rw [zp_pos, zp_pos]
        apply hag
        rw [lab_le_lab]
        have := pv_lt_pv.1 hk1
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff] at this
        exact this.le
  · rw [glo_sv, glo_sv]

/-- **`ΓF σ` is constant on the positive relations.** -/
theorem ΓF_rel (σ : (RM uA vP).obj (op ⦋n⦌)) {U : SimplexCategoryᵒᵖ} (z z' : (cube.{v} n).obj U)
    (hr : Rel (lab.{v} (n := n)) z z') : (ΓF σ).app U z = (ΓF σ).app U z' := by
  obtain ⟨j, hz, hz', hag⟩ := hr
  have hk : pv m (j.succ.castSucc) ∈ Mp n m :=
    mem_Mp.2 ⟨pv_lt_pv.2 (Fin.pos_iff_ne_zero.2 (succ_castSucc_ne_zero j)), pv_lt_pv.2 (Fin.castSucc_lt_last _)⟩
  rw [ΓF_app, ΓF_app, Sσ_drop σ j _ _ _ hk _ (by change glo _ _ _ = _; rw [glo_pv, zp_pos]; exact isOne_eq_cst hz),
    Sσ_drop σ j _ _ _ hk _ (by change glo _ _ _ = _; rw [glo_pv, zp_pos]; exact isOne_eq_cst hz')]
  congr 3
  funext k
  obtain ⟨⟨k⟩, hk'⟩ := k
  have hk1 := (Finset.mem_filter.1 hk').2
  change glo (zp z (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U) k =
    glo (zp z' (CubeNerve.cst 0 U)) (fun _ => CubeNerve.cst 0 U) k
  rcases vcases (m := m) k with ⟨i, rfl⟩ | ⟨j', rfl⟩
  · rw [glo_pv, glo_pv]
    induction i using Fin.lastCases with
    | last => rw [zp_last, zp_last]
    | cast i =>
      induction i using Fin.cases with
      | zero => exact absurd (pv_lt_pv.1 hk1) (not_lt.2 (Fin.zero_le _))
      | succ i =>
        rw [zp_pos, zp_pos]
        apply hag
        rw [lab_le_lab]
        have := pv_lt_pv.1 hk1
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff] at this
        exact this.le
  · rw [glo_sv, glo_sv]

end SufComma

end StableAdams.SectionedFibrationClassification
