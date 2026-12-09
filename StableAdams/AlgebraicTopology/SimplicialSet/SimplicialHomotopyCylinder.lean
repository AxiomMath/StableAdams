module

public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.AlgebraicTopology.BarConstruction.Monad.SimplicialObject
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Combinatorial simplicial homotopies as cylinders

The
combinatorial homotopy operators `h_i : X_n → Y_{n+1}` of a simplicial homotopy (Mathlib's
`SimplicialObject.Homotopy f g`) are converted to the cylinder `X × Δ[1] → Y` required by simplicial
weak invariance: on a flag `α : [n] → [1]` with `c ≥ 1` zeros (last zero at `c - 1`) use
`d_c h_{c-1}`; on the constant flag `1` use `g` (and the constant flag `0` gives `f`). The
compatibility of these formulas with every face and degeneracy is exactly the list of homotopy
identities; naturality for all simplicial operators follows since faces and degeneracies generate
`Δ` (`SimplexCategory.morphismProperty_eq_top`).

* `cyl H : X ⊗ Δ[1] ⟶ Y` with `ι₀ ≫ cyl H = f`, `ι₁ ≫ cyl H = g`;
* `weak_iff_of_combHomotopy`: `f` is weak iff `g` is.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar

/-! ### Counting the zeros of a flag -/

/-- The number of zeros of `α : [n] → [1]`. -/
def cnt {n : ℕ} (z : Δ[1] _⦋n⦌) : ℕ := (Finset.univ.filter fun i : Fin (n + 1) => z i = 0).card

lemma cnt_le {n : ℕ} (z : Δ[1] _⦋n⦌) : cnt z ≤ n + 1 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

lemma zero_iff {n : ℕ} (z : Δ[1] _⦋n⦌) (k : Fin (n + 1)) : z k = 0 ↔ k.val < cnt z :=
  downset_iff (fun i : Fin (n + 1) => z i = 0)
    (fun a b hab hb => Fin.le_zero_iff.1 (hb ▸ SSet.stdSimplex.monotone_apply z hab)) k

lemma card_of_iff {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (v : ℕ)
    (h : ∀ k, P k ↔ k.val < v) (hv : v ≤ N) : (Finset.univ.filter P).card = v := by
  rw [Finset.filter_congr (fun k _ => h k), Fin.card_filter_val_lt]
  exact min_eq_right hv

lemma δ_apply {n : ℕ} (j : Fin (n + 2)) (z : Δ[1] _⦋n + 1⦌) (k : Fin (n + 1)) :
    ((Δ[1] : SSet.{u}).δ j z) k = z (j.succAbove k) := rfl

lemma σ_apply {n : ℕ} (j : Fin (n + 1)) (z : Δ[1] _⦋n⦌) (k : Fin (n + 2)) :
    ((Δ[1] : SSet.{u}).σ j z) k = z (j.predAbove k) := rfl

lemma succAbove_val {n : ℕ} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    (j.succAbove k).val = if k.val < j.val then k.val else k.val + 1 := by
  by_cases hk : k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j k hk]
    rw [Fin.lt_def, Fin.val_castSucc] at hk
    simp [hk]
  · rw [Fin.succAbove_of_le_castSucc j k (not_lt.1 hk)]
    rw [Fin.lt_def, Fin.val_castSucc] at hk
    simp [hk]

lemma predAbove_val {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (j.predAbove k).val = if k.val ≤ j.val then k.val else k.val - 1 := by
  by_cases hk : k ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc j k hk, Fin.coe_castPred]
    rw [Fin.le_def, Fin.val_castSucc] at hk
    simp [hk]
  · rw [Fin.predAbove_of_castSucc_lt j k (not_le.1 hk), Fin.val_pred]
    rw [Fin.le_def, Fin.val_castSucc] at hk
    simp [hk]

lemma cnt_δ {n : ℕ} (j : Fin (n + 2)) (z : Δ[1] _⦋n + 1⦌) :
    cnt ((Δ[1] : SSet.{u}).δ j z) = if j.val < cnt z then cnt z - 1 else cnt z := by
  have hc := cnt_le z
  refine card_of_iff _ _ (fun k => ?_) (by split_ifs <;> omega)
  rw [δ_apply, zero_iff, succAbove_val]
  split_ifs <;> omega

lemma cnt_σ {n : ℕ} (j : Fin (n + 1)) (z : Δ[1] _⦋n⦌) :
    cnt ((Δ[1] : SSet.{u}).σ j z) = if j.val < cnt z then cnt z + 1 else cnt z := by
  have hc := cnt_le z
  refine card_of_iff _ _ (fun k => ?_) (by split_ifs <;> omega)
  rw [σ_apply, zero_iff, predAbove_val]
  split_ifs <;> omega

/-! ### The cylinder -/

variable {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g)

/-- The cylinder value on a flag with `c` zeros. -/
def cylN (m : ℕ) (x : X _⦋m⦌) (c : ℕ) (hc : c ≤ m + 1) : Y _⦋m⦌ :=
  if h : c = 0 then g.app _ x else Y.δ ⟨c, by omega⟩ (H.h ⟨c - 1, by omega⟩ x)

/-- The cylinder value. -/
def cylApp (m : ℕ) (x : X _⦋m⦌) (z : Δ[1] _⦋m⦌) : Y _⦋m⦌ := cylN H m x (cnt z) (cnt_le z)

lemma cylApp_eq (m : ℕ) (x : X _⦋m⦌) (z : Δ[1] _⦋m⦌) (c : ℕ) (hc : cnt z = c) :
    cylApp H m x z = cylN H m x c (hc ▸ cnt_le z) := by
  subst hc; rfl

lemma cylN_zero (m : ℕ) (x : X _⦋m⦌) (hc : 0 ≤ m + 1) : cylN H m x 0 hc = g.app _ x := dite_eq_left rfl

lemma cylN_succ (m : ℕ) (x : X _⦋m⦌) (c : ℕ) (hc : c + 1 ≤ m + 1) :
    cylN H m x (c + 1) hc = Y.δ ⟨c + 1, by omega⟩ (H.h ⟨c, by omega⟩ x) := by
  rw [cylN, dite_eq_right (by omega)]; rfl

/-! #### Element-level identities -/

lemma δ_nat {n : ℕ} (j : Fin (n + 2)) (x : X _⦋n + 1⦌) : g.app _ (X.δ j x) = Y.δ j (g.app _ x) :=
  types_congr_hom (g.naturality (SimplexCategory.δ j).op) x

lemma σ_nat {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) : g.app _ (X.σ j x) = Y.σ j (g.app _ x) :=
  types_congr_hom (g.naturality (SimplexCategory.σ j).op) x

/-- Naturality for faces, on counts. -/
theorem cyl_δ_core {n : ℕ} (j : Fin (n + 2)) (x : X _⦋n + 1⦌) (c c' : ℕ) (hc : c ≤ n + 2)
    (hc' : c' ≤ n + 1) (e : c' = if j.val < c then c - 1 else c) :
    cylN H n (X.δ j x) c' hc' = Y.δ j (cylN H (n + 1) x c hc) := by
  rcases c with _ | c
  · simp only [Nat.not_lt_zero, ite_false] at e
    subst c'
    rw [cylN_zero, cylN_zero]
    exact δ_nat j x
  · rw [cylN_succ]
    by_cases hj : j.val < c + 1
    · simp only [hj, ite_true, Nat.add_sub_cancel] at e
      subst c'
      rcases c with _ | c
      · -- `c = 1`, `j = 0`
        obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        rw [cylN_zero]
        have e1 := types_congr_hom (Y.δ_comp_δ (i := (0 : Fin (n + 2))) (j := 0) le_rfl)
          (H.h ⟨0, by omega⟩ x)
        simp only [types_comp_apply] at e1
        rw [show (⟨0 + 1, by omega⟩ : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl, e1,
          show (0 : Fin (n + 2)).castSucc = 0 from rfl]
        have e2 := types_congr_hom (H.h_zero_comp_δ_zero (n + 1)) x
        simp only [types_comp_apply] at e2
        rw [show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl, e2]
        exact δ_nat 0 x
      · rw [cylN_succ]
        -- `δ_j δ_{c+2} = δ_{c+1} δ_j`
        have e1 := types_congr_hom (Y.δ_comp_δ (i := j) (j := ⟨c + 1, by omega⟩)
          (Fin.le_def.2 (by simp only; omega))) (H.h ⟨c + 1, by omega⟩ x)
        simp only [types_comp_apply] at e1
        rw [show (⟨c + 1 + 1, by omega⟩ : Fin (n + 3)) = (⟨c + 1, by omega⟩ : Fin (n + 2)).succ
          from rfl, e1]
        by_cases hj' : j.val ≤ c
        · have e2 := types_congr_hom (H.h_succ_comp_δ_castSucc_of_lt (n := n) j ⟨c, by omega⟩
            (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega))) x
          simp only [types_comp_apply] at e2
          rw [show (⟨c + 1, by omega⟩ : Fin (n + 2)) = (⟨c, by omega⟩ : Fin (n + 1)).succ
            from rfl, e2]
        · have hjc : j.val = c + 1 := by omega
          rw [show j = (⟨c + 1, by omega⟩ : Fin (n + 2)) from Fin.ext hjc]
          have e2 : Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).castSucc (H.h ⟨c + 1, by omega⟩ x) =
              Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).castSucc
                (H.h (⟨c, by omega⟩ : Fin (n + 1)).castSucc x) :=
            types_congr_hom (H.h_succ_comp_δ_castSucc_succ (n := n) ⟨c, by omega⟩) x
          have e3 : Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2))
                (Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).castSucc
                  (H.h (⟨c, by omega⟩ : Fin (n + 1)).castSucc x)) =
              Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)) (Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).succ
                (H.h (⟨c, by omega⟩ : Fin (n + 1)).castSucc x)) :=
            types_congr_hom (Y.δ_comp_δ_self (i := (⟨c + 1, by omega⟩ : Fin (n + 2)))) _
          have e4 : Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).succ
                (H.h (⟨c, by omega⟩ : Fin (n + 1)).castSucc x) =
              H.h ⟨c, by omega⟩ (X.δ ⟨c + 1, by omega⟩ x) :=
            types_congr_hom (H.h_castSucc_comp_δ_succ_of_lt (n := n)
              (⟨c + 1, by omega⟩ : Fin (n + 2)) ⟨c, by omega⟩
              (Fin.lt_def.2 (by simp only [Fin.val_castSucc]; omega))) x
          rw [e2, e3, e4]
    · simp only [hj, ite_false] at e
      subst c'
      rw [cylN_succ]
      -- `δ_j δ_{c+1} = δ_{c+1} δ_{j+1}`, then `δ_{j+1} h_c = h_c δ_j`
      have hle : (⟨c + 1, by omega⟩ : Fin (n + 2)) ≤ j := Fin.le_def.2 (by simp only; omega)
      have e1 := types_congr_hom (Y.δ_comp_δ (i := (⟨c + 1, by omega⟩ : Fin (n + 2))) (j := j) hle)
        (H.h ⟨c, by omega⟩ x)
      simp only [types_comp_apply] at e1
      rw [show (⟨c + 1, by omega⟩ : Fin (n + 3)) = (⟨c + 1, by omega⟩ : Fin (n + 2)).castSucc
        from rfl, ← e1]
      have e2 := types_congr_hom (H.h_castSucc_comp_δ_succ_of_lt (n := n) j ⟨c, by omega⟩
        (Fin.lt_def.2 (by simp only [Fin.val_castSucc]; omega))) x
      simp only [types_comp_apply] at e2
      rw [show (⟨c, by omega⟩ : Fin (n + 2)) = (⟨c, by omega⟩ : Fin (n + 1)).castSucc from rfl, e2]

/-- **Naturality for faces.** -/
theorem cyl_δ {n : ℕ} (j : Fin (n + 2)) (x : X _⦋n + 1⦌) (z : Δ[1] _⦋n + 1⦌) :
    cylApp H n (X.δ j x) ((Δ[1] : SSet.{u}).δ j z) = Y.δ j (cylApp H (n + 1) x z) := by
  rw [cylApp_eq H n _ _ _ (cnt_δ j z), cylApp_eq H (n + 1) x z (cnt z) rfl]
  exact cyl_δ_core H j x _ _ _ _ rfl

/-- Naturality for degeneracies, on counts. -/
theorem cyl_σ_core {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) (c c' : ℕ) (hc : c ≤ n + 1)
    (hc' : c' ≤ n + 2) (e : c' = if j.val < c then c + 1 else c) :
    cylN H (n + 1) (X.σ j x) c' hc' = Y.σ j (cylN H n x c hc) := by
  rcases c with _ | c
  · simp only [Nat.not_lt_zero, ite_false] at e
    subst c'
    rw [cylN_zero, cylN_zero]
    exact σ_nat j x
  · rw [cylN_succ]
    by_cases hj : j.val < c + 1
    · simp only [hj, ite_true] at e
      subst c'
      rw [cylN_succ]
      have e1 : H.h (⟨c + 1, by omega⟩ : Fin (n + 2)) (X.σ j x) =
          Y.σ j.castSucc (H.h ⟨c, by omega⟩ x) :=
        (types_congr_hom (H.h_comp_σ_castSucc_of_le (n := n) j ⟨c, by omega⟩
          (Fin.le_def.2 (by simp only; omega))) x).symm
      have e2 : Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).succ (Y.σ j.castSucc (H.h ⟨c, by omega⟩ x)) =
          Y.σ j (Y.δ ⟨c + 1, by omega⟩ (H.h ⟨c, by omega⟩ x)) :=
        types_congr_hom (Y.δ_comp_σ_of_gt (i := (⟨c + 1, by omega⟩ : Fin (n + 2))) (j := j)
          (Fin.lt_def.2 (by simp only [Fin.val_castSucc]; omega))) _
      rw [e1]
      exact e2
    · simp only [hj, ite_false] at e
      subst c'
      rw [cylN_succ]
      have e1 : H.h (⟨c, by omega⟩ : Fin (n + 2)) (X.σ j x) =
          Y.σ j.succ (H.h ⟨c, by omega⟩ x) :=
        (types_congr_hom (H.h_comp_σ_succ_of_lt (n := n) j ⟨c, by omega⟩
          (Fin.le_def.2 (by simp only; omega))) x).symm
      have e2 : Y.δ (⟨c + 1, by omega⟩ : Fin (n + 2)).castSucc (Y.σ j.succ (H.h ⟨c, by omega⟩ x)) =
          Y.σ j (Y.δ ⟨c + 1, by omega⟩ (H.h ⟨c, by omega⟩ x)) :=
        types_congr_hom (Y.δ_comp_σ_of_le (i := (⟨c + 1, by omega⟩ : Fin (n + 2))) (j := j)
          (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega))) _
      rw [e1]
      exact e2

/-- **Naturality for degeneracies.** -/
theorem cyl_σ {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) (z : Δ[1] _⦋n⦌) :
    cylApp H (n + 1) (X.σ j x) ((Δ[1] : SSet.{u}).σ j z) = Y.σ j (cylApp H n x z) := by
  rw [cylApp_eq H (n + 1) _ _ _ (cnt_σ j z), cylApp_eq H n x z (cnt z) rfl]
  exact cyl_σ_core H j x _ _ _ _ rfl

/-- The operators for which the cylinder formula is natural. -/
def natProp : MorphismProperty SimplexCategory := fun a b θ =>
  ∀ (x : X.obj (op b)) (z : (Δ[1] : SSet.{u}).obj (op b)),
    cylApp H a.len (X.map θ.op x) ((Δ[1] : SSet.{u}).map θ.op z) = Y.map θ.op (cylApp H b.len x z)

instance : (natProp H).IsMultiplicative where
  id_mem a x z := by
    change cylApp H a.len (X.map (𝟙 _) x) ((Δ[1] : SSet.{u}).map (𝟙 _) z) = Y.map (𝟙 _) _
    simp only [CategoryTheory.Functor.map_id, types_id_apply]
  comp_mem {a b c} θ θ' hθ hθ' x z := by
    change cylApp H a.len (X.map (θ'.op ≫ θ.op) x) ((Δ[1] : SSet.{u}).map (θ'.op ≫ θ.op) z) =
      Y.map (θ'.op ≫ θ.op) _
    simp only [CategoryTheory.Functor.map_comp, types_comp_apply]
    rw [hθ, hθ']

theorem natProp_top : natProp H = ⊤ :=
  SimplexCategory.morphismProperty_eq_top _ (fun i x z => cyl_δ H i x z)
    (fun i x z => cyl_σ H i x z)

/-- **The cylinder of a combinatorial simplicial homotopy.** -/
def cyl : X ⊗ Δ[1] ⟶ Y where
  app k := TypeCat.ofHom fun w => cylApp H k.unop.len w.1 w.2
  naturality k k' φ := by
    ext w
    have hW : natProp H φ.unop := by rw [natProp_top H]; trivial
    exact hW w.1 w.2

lemma cnt_eq_of {n : ℕ} (z : Δ[1] _⦋n⦌) (v : ℕ) (h : ∀ k : Fin (n + 1), z k = 0 ↔ k.val < v)
    (hv : v ≤ n + 1) : cnt z = v := card_of_iff _ v h hv

theorem ι₀_cyl : SSet.ι₀ ≫ cyl H = f := by
  ext k x
  induction k using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ n =>
  change cylApp H n x (SSet.ι₀.app _ x).2 = f.app _ x
  refine (cylApp_eq H n x _ (n + 1) (cnt_eq_of _ _ (fun k =>
    iff_of_true (SSet.ι₀_app_snd_apply x k) k.isLt) le_rfl)).trans ?_
  rw [cylN_succ]
  exact types_congr_hom (H.h_last_comp_δ_last n) x

theorem ι₁_cyl : SSet.ι₁ ≫ cyl H = g := by
  ext k x
  induction k using Opposite.rec with | op k =>
  induction k using SimplexCategory.rec with | _ n =>
  change cylApp H n x (SSet.ι₁.app _ x).2 = g.app _ x
  refine (cylApp_eq H n x _ 0 (cnt_eq_of _ _ (fun k =>
    iff_of_false (fun h => absurd (h.symm.trans (SSet.ι₁_app_snd_apply x k)) (by decide))
      (Nat.not_lt_zero _)) (Nat.zero_le _))).trans ?_
  exact cylN_zero H n x _

include H in
/-- **A combinatorial simplicial homotopy preserves weak equivalences**, in both directions. -/
theorem weak_iff_of_combHomotopy : SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g :=
  ⟨fun hf => SignedWordHammockDiagram.ThmA.weak_of_homotopy (cyl H) (ι₀_cyl H) (ι₁_cyl H) hf,
    fun hg => IsWeakHomotopyEquivalence.of_homotopic
      (KanQuillen.homotopic_of_homotopy (cyl H) (ι₀_cyl H) (ι₁_cyl H)).symm hg⟩

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl
