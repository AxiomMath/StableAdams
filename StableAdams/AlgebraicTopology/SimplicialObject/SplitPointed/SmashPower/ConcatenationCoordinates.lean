module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathAction
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.BlockSum
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashHom
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinates of the smash-power product

On complement points the concatenation
`K^{∧(i+1)} ∧ K^{∧(j+1)} ⟶ K^{∧(i+j+2)}` concatenates coordinate tuples.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K : SplitSimplicial B} {s : SimplexCategory} {T : C}

/-- The concatenated coordinate tuple of a pair of complement points. -/
noncomputable def catCoord (i j : ℕ) (x : T ⟶ (K.smashPow i).obj' s)
    (y : T ⟶ (K.smashPow j).obj' s) (k : Fin (i + j + 1 + 1)) : T ⟶ K.obj' s :=
  if h : k.val < i + 1 then x ≫ K.prj s i ⟨k, h⟩ else y ≫ K.prj s j ⟨k - (i + 1), by omega⟩

lemma catCoord_lt {i j : ℕ} (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (k : Fin (i + j + 1 + 1)) (hk : k.val < i + 1) :
    catCoord i j x y k = x ≫ K.prj s i ⟨k, hk⟩ := dite_eq_left hk

lemma catCoord_ge {i j : ℕ} (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (k : Fin (i + j + 1 + 1)) (hk : ¬ k.val < i + 1) :
    catCoord i j x y k = y ≫ K.prj s j ⟨k - (i + 1), by omega⟩ := dite_eq_right hk

lemma catCoord_p {i j : ℕ} (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (h : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s) (k : Fin (i + j + 1 + 1)) :
    catCoord i j x y k ≫ K.p s = x ≫ (K.smashPow i).p s := by
  by_cases hk : k.val < i + 1
  · rw [catCoord_lt _ _ _ hk, Category.assoc, prj_p]
  · rw [catCoord_ge _ _ _ hk, Category.assoc, prj_p, h]

lemma prj_mk_castSucc (n : ℕ) (r : ℕ) (hr : r < n + 1) :
    K.prj s (n + 1) ⟨r, by omega⟩ = pullback.fst _ _ ≫ K.prj s n ⟨r, hr⟩ := by
  have : (⟨r, by omega⟩ : Fin (n + 1 + 1)) = Fin.castSucc ⟨r, hr⟩ := Fin.ext rfl
  rw [this, prj_castSucc]
  rfl

lemma prj_mk_last (n : ℕ) :
    K.prj s (n + 1) ⟨n + 1, by omega⟩ = pullback.snd _ _ := by
  have : (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) = Fin.last _ := Fin.ext rfl
  rw [this, prj_last]
  rfl

/-- Generic inductive step: the inverse associator followed by `F ∧ 1` on complement points. -/
lemma assocInv_smashMap_pt {X Y Z W : C} {pX : X ⟶ B} {pY : Y ⟶ B} {pZ : Z ⟶ B} {pW : W ⟶ B}
    (F : SplitHom (pullback.fst pX pY ≫ pX) pW) (x : T ⟶ X) (y : T ⟶ pullback pY pZ)
    (h : x ≫ pX = y ≫ pullback.fst pY pZ ≫ pY) (L : T ⟶ W)
    (hL : pullback.lift x (y ≫ pullback.fst pY pZ) (by rw [h, Category.assoc]) ≫ coprod.inr ≫
      F.hom = L ≫ coprod.inr) :
    pullback.lift x y h ≫ coprod.inr ≫ coprod.map (𝟙 B) (assocCInv pX pY pZ) ≫
        smashMap F (SplitHom.id pZ) =
      pullback.lift L (y ≫ pullback.snd pY pZ) (by
        have := hL =≫ splitStr pW
        simp only [Category.assoc, SplitHom.comm, inr_splitStr, pullback.lift_fst_assoc] at this
        rw [← this, h]; exact (congrArg (y ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm) ≫ coprod.inr := by
  have hz : pullback.lift x y h ≫ assocCInv pX pY pZ =
      pullback.lift (pullback.lift x (y ≫ pullback.fst pY pZ) (by rw [h, Category.assoc]))
        (y ≫ pullback.snd pY pZ) (by
          rw [pullback.lift_fst_assoc, h]; exact (congrArg (y ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm) := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp only [Category.assoc, assocCInv, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · simp only [Category.assoc, assocCInv, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  rw [coprod.inr_map_assoc, reassoc_of% hz, inr_smashMap_pt]
  exact lift_smashQ_of_inr _ _ _ L (y ≫ pullback.snd pY pZ)
    ((pullback.lift_fst_assoc _ _ _ _).trans hL)
    ((pullback.lift_snd_assoc _ _ _ _).trans (by
      change (y ≫ pullback.snd pY pZ) ≫ coprod.inr ≫ 𝟙 _ = _
      rw [Category.comp_id]))

/-- The smash-power product on complement points concatenates coordinate tuples. -/
theorem powHom_inr : ∀ (i j : ℕ) (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (h : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s),
    pullback.lift x y h ≫ coprod.inr ≫ ((K.powHom i j).app s).hom =
      liftN (x ≫ (K.smashPow i).p s) (i + j + 1) (catCoord i j x y) (catCoord_p x y h) ≫
        coprod.inr
  | i, 0, x, y, h => by
    change pullback.lift x y h ≫ coprod.inr ≫ 𝟙 _ = _
    rw [Category.comp_id]
    congr 1
    apply prjN_ext (i + 1)
    intro k
    rw [liftN_prj]
    induction k using Fin.lastCases with
    | last =>
      rw [prj_last, catCoord_ge _ _ _ (by simp)]
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
    | cast k =>
      rw [prj_castSucc, catCoord_lt _ _ _ (by simp <;> omega)]
      exact (pullback.lift_fst_assoc _ _ _ _)
  | i, j + 1, x, y, h => by
    have hy : (y ≫ pullback.fst ((K.smashPow j).p s) (K.p s)) ≫ (K.smashPow j).p s =
        y ≫ (K.smashPow (j + 1)).p s := Category.assoc _ _ _
    have ih := powHom_inr i j x (y ≫ pullback.fst _ _) (h.trans hy.symm)
    refine (assocInv_smashMap_pt ((K.powHom i j).app s) x y h _ ih).trans ?_
    congr 1
    apply prjN_ext (i + (j + 1) + 1)
    intro k
    rw [liftN_prj]
    induction k using Fin.lastCases with
    | last =>
      rw [prj_last, catCoord_ge _ _ _ (by simp)]
      refine (pullback.lift_snd _ _ _).trans ?_
      have e : (⟨(Fin.last (i + (j + 1) + 1)).val - (i + 1), by simp <;> omega⟩ : Fin (j + 1 + 1)) =
          ⟨j + 1, by omega⟩ := Fin.ext (by simp <;> omega)
      rw [e, prj_mk_last]
      rfl
    | cast k =>
      rw [prj_castSucc]
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      refine (liftN_prj (b := x ≫ (K.smashPow i).p s) (i + j + 1) _ _ k).trans ?_
      by_cases hk : k.val < i + 1
      · rw [catCoord_lt _ _ _ hk, catCoord_lt _ _ _ (by simpa using hk)]
        rfl
      · rw [catCoord_ge _ _ _ hk, catCoord_ge _ _ _ (by simpa using hk)]
        have e : (⟨(Fin.castSucc k).val - (i + 1), by simp <;> omega⟩ : Fin (j + 1 + 1)) =
            ⟨k.val - (i + 1), by omega⟩ := Fin.ext (by simp)
        rw [e, prj_mk_castSucc j (k.val - (i + 1)) (by omega)]
        exact Category.assoc _ _ _

section block

variable {α : Type*} {i j : ℕ}

/-- Concatenation of two families indexed by `Fin (i+1)` and `Fin (j+1)`. -/
def catFun (a : Fin (i + 1) → α) (b : Fin (j + 1) → α) (k : Fin (i + j + 1 + 1)) : α :=
  if h : k.val < i + 1 then a ⟨k, h⟩ else b ⟨k - (i + 1), by omega⟩

lemma catFun_lt (a : Fin (i + 1) → α) (b : Fin (j + 1) → α) (k : Fin (i + j + 1 + 1))
    (hk : k.val < i + 1) : catFun a b k = a ⟨k, hk⟩ := dite_eq_left hk

lemma catFun_ge (a : Fin (i + 1) → α) (b : Fin (j + 1) → α) (k : Fin (i + j + 1 + 1))
    (hk : ¬ k.val < i + 1) : catFun a b k = b ⟨k - (i + 1), by omega⟩ := dite_eq_right hk

lemma catIdx : i + 1 + (j + 1) = i + j + 1 + 1 := by omega

/-- Block concatenation of permutations, indexed by `Fin (i+j+2)`. -/
def catPerm (σ : Equiv.Perm (Fin (i + 1))) (τ : Equiv.Perm (Fin (j + 1))) :
    Equiv.Perm (Fin (i + j + 1 + 1)) :=
  (finCongr catIdx).permCongr (Equiv.Perm.blockSum₂ σ τ)

lemma catPerm_lt (σ : Equiv.Perm (Fin (i + 1))) (τ : Equiv.Perm (Fin (j + 1)))
    (k : Fin (i + j + 1 + 1)) (hk : k.val < i + 1) :
    (catPerm σ τ k).val = (σ ⟨k, hk⟩).val := by
  have e : (finCongr catIdx).symm k = Fin.castAdd (j + 1) ⟨k, hk⟩ := Fin.ext rfl
  simp only [catPerm, Equiv.permCongr_apply, e, Equiv.Perm.blockSum₂_castAdd, finCongr_apply,
    Fin.val_cast, Fin.val_castAdd]

lemma catPerm_ge (σ : Equiv.Perm (Fin (i + 1))) (τ : Equiv.Perm (Fin (j + 1)))
    (k : Fin (i + j + 1 + 1)) (hk : ¬ k.val < i + 1) :
    (catPerm σ τ k).val = i + 1 + (τ ⟨k - (i + 1), by omega⟩).val := by
  have e : (finCongr catIdx).symm k = Fin.natAdd (i + 1) ⟨k - (i + 1), by omega⟩ :=
    Fin.ext (by simp; omega)
  simp only [catPerm, Equiv.permCongr_apply, e, Equiv.Perm.blockSum₂_natAdd, finCongr_apply,
    Fin.val_cast, Fin.val_natAdd]

end block

section equivariance

variable {G : C} {pG : G ⟶ B} {e : B ⟶ G} {μ : pullback pG pG ⟶ G} {he : e ≫ pG = 𝟙 B}
  {hμ : μ ≫ pG = pullback.fst _ _ ≫ pG} (A : SplitAct K e μ he hμ) {i j : ℕ}

lemma SplitAct.actPt_congr2 {x x' : T ⟶ K.obj' s} {g g' : T ⟶ G} (hx : x = x') (hg : g = g')
    (h : x ≫ K.p s = g ≫ pG) : A.actPt x g h = A.actPt x' g' (by subst hx hg; exact h) := by
  subst hx hg; rfl

/-- Block equivariance of the smash-power product on complement points:
`(x · (σ, g)) (y · (τ, g')) = (x y) · (σ ⊔ τ, g ⧺ g')`. -/
theorem SplitAct.powHom_powActPt (σ : Equiv.Perm (Fin (i + 1))) (τ : Equiv.Perm (Fin (j + 1)))
    (x : T ⟶ (K.smashPow i).obj' s) (y : T ⟶ (K.smashPow j).obj' s)
    (h : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s)
    (g : Fin (i + 1) → (T ⟶ G)) (g' : Fin (j + 1) → (T ⟶ G))
    (hg : ∀ k, x ≫ (K.smashPow i).p s = g k ≫ pG) (hg' : ∀ k, y ≫ (K.smashPow j).p s = g' k ≫ pG) :
    pullback.lift (A.powActPt σ x g hg) (A.powActPt τ y g' hg')
        (by rw [A.powActPt_p, A.powActPt_p, h]) ≫ coprod.inr ≫ ((K.powHom i j).app s).hom =
      A.powActPt (catPerm σ τ) (liftN (x ≫ (K.smashPow i).p s) (i + j + 1) (catCoord i j x y)
          (catCoord_p x y h)) (catFun g g') (fun k => by
          rw [liftN_p]
          by_cases hk : k.val < i + 1
          · rw [catFun_lt _ _ _ hk]; exact hg _
          · rw [catFun_ge _ _ _ hk, h]; exact hg' _) ≫ coprod.inr := by
  rw [powHom_inr]
  congr 1
  apply prjN_ext (i + j + 1)
  intro k
  rw [liftN_prj, A.powActPt_prj]
  by_cases hk : k.val < i + 1
  · have hp : (catPerm σ τ k).val < i + 1 := by rw [catPerm_lt _ _ _ hk]; exact (σ _).isLt
    rw [catCoord_lt _ _ _ hk, A.powActPt_prj]
    refine A.actPt_congr2 ?_ (catFun_lt _ _ _ hk).symm _
    rw [liftN_prj, catCoord_lt _ _ _ hp]
    congr 2
    exact Fin.ext (catPerm_lt _ _ _ hk).symm
  · have hp : ¬ (catPerm σ τ k).val < i + 1 := by rw [catPerm_ge _ _ _ hk]; omega
    rw [catCoord_ge _ _ _ hk, A.powActPt_prj]
    refine A.actPt_congr2 ?_ (catFun_ge _ _ _ hk).symm _
    rw [liftN_prj, catCoord_ge _ _ _ hp]
    congr 2
    exact Fin.ext (by show _ = (catPerm σ τ k).val - (i + 1); rw [catPerm_ge _ _ _ hk]; omega)

lemma catFun_comp {P : C} {W : C} (q : P ⟶ T) (a : Fin (i + 1) → (T ⟶ W)) (b : Fin (j + 1) → (T ⟶ W))
    (k : Fin (i + j + 1 + 1)) :
    q ≫ catFun a b k = catFun (fun a' => q ≫ a a') (fun b' => q ≫ b b') k := by
  unfold catFun; split_ifs <;> rfl

/-- The product `K^{∧(i+1)} ×_B K^{∧(j+1)} ⟶ K^{∧(i+j+2)}` in degree `s`. -/
noncomputable abbrev prodApp (i j : ℕ) (s : SimplexCategory) :
    splitProd ((K.smashPow i).p s) ((K.smashPow j).p s) ⟶ B ⨿ (K.smashPow (i + j + 1)).obj' s :=
  smashQ ((K.smashPow i).p s) ((K.smashPow j).p s) ≫ ((K.powHom i j).app s).hom

lemma prodApp_str (c : T ⟶ B ⨿ (K.smashPow i).obj' s) (d : T ⟶ B ⨿ (K.smashPow j).obj' s)
    (hcd : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s)) :
    (pullback.lift c d hcd ≫ prodApp i j s) ≫ splitStr ((K.smashPow (i + j + 1)).p s) =
      c ≫ splitStr ((K.smashPow i).p s) := by
  exact (Category.assoc _ _ _).trans (congrArg (pullback.lift c d hcd ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (smashQ _ _ ≫ ·) ((K.powHom i j).app s).comm).trans
      (smashQ_str ((K.smashPow i).p s) ((K.smashPow j).p s))))) |>.trans
    (pullback.lift_fst_assoc _ _ _ _)

variable {Γ₁ : Tuple pG i} {Γ₂ : Tuple pG j} {Γ₃ : Tuple pG (i + j + 1)}

/-- The smash-power product is
equivariant for block concatenation, `(c · (σ, t)) (d · (τ, u)) = (c d) · (σ ⊔ τ, t ⧺ u)`. -/
theorem SplitAct.prodApp_equivariant (σ : Equiv.Perm (Fin (i + 1))) (τ : Equiv.Perm (Fin (j + 1)))
    (c : T ⟶ B ⨿ (K.smashPow i).obj' s) (d : T ⟶ B ⨿ (K.smashPow j).obj' s)
    (t : T ⟶ Γ₁.Γ) (u : T ⟶ Γ₂.Γ) (w : T ⟶ Γ₃.Γ)
    (h₁ : c ≫ splitStr ((K.smashPow i).p s) = t ≫ Γ₁.pΓ)
    (h₂ : d ≫ splitStr ((K.smashPow j).p s) = u ≫ Γ₂.pΓ)
    (hcd : c ≫ splitStr ((K.smashPow i).p s) = d ≫ splitStr ((K.smashPow j).p s))
    (hw₀ : w ≫ Γ₃.pΓ = t ≫ Γ₁.pΓ)
    (hw : ∀ k, w ≫ Γ₃.γ k = catFun (fun a => t ≫ Γ₁.γ a) (fun b => u ≫ Γ₂.γ b) k) :
    pullback.lift (pullback.lift c t h₁ ≫ A.powAct s σ Γ₁) (pullback.lift d u h₂ ≫ A.powAct s τ Γ₂)
        (by rw [Category.assoc, Category.assoc, A.powAct_str, A.powAct_str,
          pullback.lift_fst_assoc, pullback.lift_fst_assoc, hcd]) ≫ prodApp i j s =
      pullback.lift (pullback.lift c d hcd ≫ prodApp i j s) w
        (by rw [prodApp_str, h₁, hw₀]) ≫ A.powAct s (catPerm σ τ) Γ₃ := by
  apply split_ext2 c d
  intro P q hc hd
  have L : ∀ (u₁ : T ⟶ B ⨿ (K.smashPow i).obj' s) (u₂ : T ⟶ B ⨿ (K.smashPow j).obj' s) hu,
      q ≫ pullback.lift u₁ u₂ hu ≫ prodApp i j s =
        pullback.lift (q ≫ u₁) (q ≫ u₂) (by rw [Category.assoc, hu, Category.assoc]) ≫
          prodApp i j s := fun _ _ _ => by rw [← Category.assoc, comp_pullbackLift]
  have hct : (q ≫ c) ≫ splitStr ((K.smashPow i).p s) = (q ≫ t) ≫ Γ₁.pΓ := by
    rw [Category.assoc, h₁, Category.assoc]
  have hdu : (q ≫ d) ≫ splitStr ((K.smashPow j).p s) = (q ≫ u) ≫ Γ₂.pΓ := by
    rw [Category.assoc, h₂, Category.assoc]
  conv_lhs => rw [L]
  conv_rhs => rw [A.powAct_pt_comp, liftEqG (L c d hcd) rfl]
  have Ec : ∀ (b : P ⟶ B), q ≫ c = b ≫ coprod.inl →
      q ≫ pullback.lift c t h₁ ≫ A.powAct s σ Γ₁ = b ≫ coprod.inl := fun b hb => by
    rw [A.powAct_pt_comp, liftEqG hb rfl, A.powAct_base _ _ (by
      rw [← hct, hb, Category.assoc, inl_splitStr, Category.comp_id])]
  have Ed : ∀ (b : P ⟶ B), q ≫ d = b ≫ coprod.inl →
      q ≫ pullback.lift d u h₂ ≫ A.powAct s τ Γ₂ = b ≫ coprod.inl := fun b hb => by
    rw [A.powAct_pt_comp, liftEqG hb rfl, A.powAct_base _ _ (by
      rw [← hdu, hb, Category.assoc, inl_splitStr, Category.comp_id])]
  dsimp only [prodApp]
  rcases hc with ⟨b, hb⟩ | ⟨x, hx⟩
  · have hbw : b = (q ≫ w) ≫ Γ₃.pΓ := by
      rw [Category.assoc, hw₀, ← h₁, ← Category.assoc, hb, Category.assoc, inl_splitStr,
        Category.comp_id]
    refine ((lift_smashQ_of_left_assoc _ _ _ b (Ec b hb) _).trans
      (congrArg (b ≫ ·) ((K.powHom i j).app s).base)).trans ?_
    have e2 := (lift_smashQ_of_left_assoc (q ≫ c) (q ≫ d)
        (by rw [Category.assoc, hcd, Category.assoc]) b hb ((K.powHom i j).app s).hom).trans
      (congrArg (b ≫ ·) ((K.powHom i j).app s).base)
    rw [liftEqG e2 rfl]
    exact (A.powAct_base _ _ hbw).symm
  rcases hd with ⟨b, hb⟩ | ⟨y, hy⟩
  · have hbw : b = (q ≫ w) ≫ Γ₃.pΓ := by
      rw [Category.assoc, hw₀, ← h₁, hcd, ← Category.assoc, hb, Category.assoc, inl_splitStr,
        Category.comp_id]
    refine ((lift_smashQ_of_right_assoc _ _ _ b (Ed b hb) _).trans
      (congrArg (b ≫ ·) ((K.powHom i j).app s).base)).trans ?_
    have e2 := (lift_smashQ_of_right_assoc (q ≫ c) (q ≫ d)
        (by rw [Category.assoc, hcd, Category.assoc]) b hb ((K.powHom i j).app s).hom).trans
      (congrArg (b ≫ ·) ((K.powHom i j).app s).base)
    rw [liftEqG e2 rfl]
    exact (A.powAct_base _ _ hbw).symm
  · have hxt : x ≫ (K.smashPow i).p s = (q ≫ t) ≫ Γ₁.pΓ := by
      rw [← hct, hx, Category.assoc, inr_splitStr]
    have hyu : y ≫ (K.smashPow j).p s = (q ≫ u) ≫ Γ₂.pΓ := by
      rw [← hdu, hy, Category.assoc, inr_splitStr]
    have hxy : x ≫ (K.smashPow i).p s = y ≫ (K.smashPow j).p s := by
      have := congrArg (· ≫ splitStr ((K.smashPow i).p s)) hx
      simp only [Category.assoc, inr_splitStr] at this
      rw [← this, hcd, ← Category.assoc, hy, Category.assoc, inr_splitStr]
    have Ec' : q ≫ pullback.lift c t h₁ ≫ A.powAct s σ Γ₁ =
        A.powActPt σ x (fun a => (q ≫ t) ≫ Γ₁.γ a)
          (fun a => by rw [Category.assoc, Γ₁.hγ, hxt]) ≫ coprod.inr := by
      rw [A.powAct_pt_comp, liftEqG hx rfl, A.powAct_inr _ _ hxt]
    have Ed' : q ≫ pullback.lift d u h₂ ≫ A.powAct s τ Γ₂ =
        A.powActPt τ y (fun b => (q ≫ u) ≫ Γ₂.γ b)
          (fun b => by rw [Category.assoc, Γ₂.hγ, hyu]) ≫ coprod.inr := by
      rw [A.powAct_pt_comp, liftEqG hy rfl, A.powAct_inr _ _ hyu]
    refine (lift_smashQ_of_inr_assoc _ _ _ _ _ Ec' Ed' _).trans ?_
    refine (A.powHom_powActPt σ τ x y hxy _ _ _ _).trans ?_
    have e2 := (lift_smashQ_of_inr_assoc (q ≫ c) (q ≫ d)
        (by rw [Category.assoc, hcd, Category.assoc]) x y hx hy ((K.powHom i j).app s).hom).trans
      (powHom_inr i j x y hxy)
    rw [liftEqG e2 rfl, A.powAct_inr _ _ (by rw [liftN_p, hxt, Category.assoc, Category.assoc,
      hw₀])]
    congr 1
    refine A.powActPt_congr rfl (funext fun k => ?_) _
    rw [Category.assoc, hw k, catFun_comp]
    simp only [Category.assoc]

end equivariance

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
