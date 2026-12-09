module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.CircleQuotient
public import StableAdams.AlgebraicTopology.GammaSpace.Special.WedgeSplitting
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The path object `Δ[1] → S¹` in finite pointed sets

This file records the standard
`1`-simplex `Δ[1]`, pointed at the constant map `0`, as a simplicial finite pointed set `P`
(`pathObj`): a monotone map `β : [k] → [1]` is encoded by `0` if `β` is constant `0`, and by
`1 + #zeros(β)` otherwise (`encM`, `decM`). Then:

* `pathProj : P ⟶ circle` is the quotient `Δ[1] → Δ[1]/∂Δ[1] = S¹` (`pathProj_encM`: it is
  `Circle.act β 1`, the number of zeros collapsed at the constant maps), matching
  `CircleQuotient.quot`;
* `pathIncl : 𝟏 ⟶ P` is the inclusion of the fibre `{const 0, const 1}`, `pathRet : P ⟶ 𝟏` its
  retraction, and `(pathRet, pathProj)` is a wedge decomposition `P_k ≅ 𝟏 ∨ S¹_k`
  (`isWedge_path`);
* `pathAug`, `pathExtraDegeneracy`: `P`, augmented to `𝟎`, has the extra degeneracy "prepend a
  `0`" (the extra degeneracy of `Δ[1]`), which is pointed.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

namespace SegalPath

/-! ### Encoding monotone maps `[k] → [1]` -/

/-- The constant monotone map at `0`. -/
def const0M (k : ℕ) : Fin (k + 1) →o Fin 2 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Encoding: `0` for the constant map `0`, `1 + #zeros` otherwise. -/
noncomputable def encM {k : ℕ} (β : Fin (k + 1) →o Fin 2) : Fin (k + 1 + 1) :=
  if β (Fin.last k) = 0 then 0 else (Circle.act β 1).succ

/-- Decoding. -/
def decM {k : ℕ} (j : Fin (k + 1 + 1)) : Fin (k + 1) →o Fin 2 :=
  Fin.cases (const0M k) (fun z => Circle.uncut z) j

@[simp] lemma decM_zero {k : ℕ} : decM (0 : Fin (k + 1 + 1)) = const0M k := rfl

@[simp] lemma decM_succ {k : ℕ} (z : Fin (k + 1)) : decM z.succ = Circle.uncut z := rfl

lemma eq_const0M_of_last {k : ℕ} {β : Fin (k + 1) →o Fin 2} (h : β (Fin.last k) = 0) :
    β = const0M k := by
  ext t
  have := β.monotone (Fin.le_last t)
  rw [h] at this
  exact congrArg Fin.val (le_antisymm this (Fin.zero_le _))

lemma encM_const0M (k : ℕ) : encM (const0M k) = 0 := by
  unfold encM; exact ite_eq_left rfl

@[simp] lemma decM_encM {k : ℕ} (β : Fin (k + 1) →o Fin 2) : decM (encM β) = β := by
  unfold encM
  split_ifs with h
  · exact (eq_const0M_of_last h).symm
  · rw [decM_succ]
    exact Circle.uncut_act β ⟨_, h⟩

lemma uncut_last {k : ℕ} (z : Fin (k + 1)) : Circle.uncut z (Fin.last k) = 1 := by
  show (if (Fin.last k).val < z.val then (0 : Fin 2) else 1) = 1
  exact ite_eq_right (by simp only [Fin.val_last]; omega)

@[simp] lemma encM_decM {k : ℕ} (j : Fin (k + 1 + 1)) : encM (decM j) = j := by
  induction j using Fin.cases with
  | zero => exact encM_const0M k
  | succ z =>
    rw [decM_succ, encM, ite_eq_right (by rw [uncut_last]; decide), Circle.act_uncut]

lemma encM_eq_zero_iff {k : ℕ} (β : Fin (k + 1) →o Fin 2) : encM β = 0 ↔ β = const0M k := by
  constructor
  · intro h
    rw [← decM_encM β, h]
    rfl
  · rintro rfl; exact encM_const0M k

/-! ### The simplicial finite pointed set `P = Δ[1]` -/

/-- `Δ[1]`, pointed at the constant map `0`, as a simplicial finite pointed set. -/
noncomputable def pathObj : SimplicialObject FinPt where
  obj K := FinPt.of (K.unop.len + 1)
  map θ := ⟨fun j => encM ((decM j).comp θ.unop.toOrderHom), by
    show encM ((const0M _).comp _) = 0
    exact encM_const0M _⟩
  map_id K := FinPt.hom_ext fun j => by
    change encM ((decM j).comp (𝟙 K.unop : K.unop ⟶ K.unop).toOrderHom) = j
    rw [SimplexCategory.id_toOrderHom, OrderHom.comp_id, encM_decM]
  map_comp f g := FinPt.hom_ext fun j => by
    change encM ((decM j).comp (g.unop ≫ f.unop).toOrderHom) =
      encM ((decM (encM ((decM j).comp f.unop.toOrderHom))).comp g.unop.toOrderHom)
    rw [decM_encM, SimplexCategory.comp_toOrderHom]
    rfl

lemma pathObj_map_toFun {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (j : Fin (K.unop.len + 1 + 1)) :
    (pathObj.map θ).toFun j = encM ((decM j).comp θ.unop.toOrderHom) := rfl

lemma pathObj_map_encM {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (β : Fin (K.unop.len + 1) →o Fin 2) :
    (pathObj.map θ).toFun (encM β) = encM (β.comp θ.unop.toOrderHom) := by
  rw [pathObj_map_toFun, decM_encM]

/-- The quotient `P = Δ[1] → S¹`. -/
def pathProj : pathObj ⟶ circle where
  app K := ⟨fun j => Circle.act (decM j) 1, by
    show Circle.act (const0M _) 1 = 0
    exact Circle.act_eq_zero_of_forall fun _ => rfl⟩
  naturality K L θ := FinPt.hom_ext fun j => by
    change Circle.act (decM (encM ((decM j).comp θ.unop.toOrderHom))) 1 =
      Circle.act θ.unop.toOrderHom (Circle.act (decM j) 1)
    rw [decM_encM, Circle.act_comp (decM j).monotone]
    rfl

lemma pathProj_toFun (K : SimplexCategoryᵒᵖ) (j : Fin (K.unop.len + 1 + 1)) :
    (pathProj.app K).toFun j = Circle.act (decM j) 1 := rfl

lemma pathProj_encM (K : SimplexCategoryᵒᵖ) (β : Fin (K.unop.len + 1) →o Fin 2) :
    (pathProj.app K).toFun (encM β) = Circle.act β 1 := by
  rw [pathProj_toFun, decM_encM]

lemma pathProj_succ (K : SimplexCategoryᵒᵖ) (z : Fin (K.unop.len + 1)) :
    (pathProj.app K).toFun z.succ = z := by
  rw [pathProj_toFun, decM_succ, Circle.act_uncut]

lemma pathProj_zero (K : SimplexCategoryᵒᵖ) : (pathProj.app K).toFun 0 = 0 :=
  (pathProj.app K).map_zero

lemma decM_one {k : ℕ} : decM (1 : Fin (k + 1 + 1)) = Circle.uncut 0 := by
  rw [← Fin.succ_zero_eq_one, decM_succ]

lemma uncut_zero_comp {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) :
    (Circle.uncut (0 : Fin (k + 1))).comp θ = Circle.uncut 0 := by
  ext t
  rfl

lemma encM_uncut_zero (k : ℕ) : encM (Circle.uncut (0 : Fin (k + 1))) = 1 := by
  rw [← decM_one, encM_decM]

/-- The fibre inclusion `𝟏 → P_k`, `1 ↦ const 1`. -/
def pathIncl : (Functor.const SimplexCategoryᵒᵖ).obj (FinPt.of 1) ⟶ pathObj where
  app K := ⟨fun j => if j = 0 then 0 else 1, by simp⟩
  naturality K L θ := FinPt.hom_ext fun j => by
    change (if j = 0 then 0 else 1) = (pathObj.map θ).toFun (if j = 0 then 0 else 1)
    split_ifs
    · exact (pathObj.map θ).map_zero.symm
    · exact (show encM ((decM (1 : Fin (K.unop.len + 1 + 1))).comp θ.unop.toOrderHom) = 1 by
        rw [decM_one, uncut_zero_comp, encM_uncut_zero]).symm

lemma pathIncl_one (K : SimplexCategoryᵒᵖ) : (pathIncl.app K).toFun 1 = 1 := rfl

/-- The retraction `P_k → 𝟏` onto the fibre point. -/
def pathRet (K : SimplexCategoryᵒᵖ) : pathObj.obj K ⟶ FinPt.of 1 :=
  ⟨fun j => if j = 1 then 1 else 0, by
    show (if (0 : Fin (K.unop.len + 1 + 1)) = 1 then (1 : Fin 2) else 0) = 0
    exact ite_eq_right (by simp)⟩

lemma pathIncl_ret (K : SimplexCategoryᵒᵖ) : pathIncl.app K ≫ pathRet K = 𝟙 _ := by
  refine FinPt.hom_ext fun j => ?_
  change (if (if j = 0 then (0 : Fin (K.unop.len + 1 + 1)) else 1) = 1 then (1 : Fin 2) else 0) = j
  fin_cases j <;> simp

lemma pathIncl_proj (K : SimplexCategoryᵒᵖ) :
    pathIncl.app K ≫ pathProj.app K = FinPt.zeroHom _ _ := by
  refine FinPt.hom_ext fun j => ?_
  change (pathProj.app K).toFun (if j = 0 then 0 else 1) = 0
  split_ifs
  · exact pathProj_zero K
  · exact (show Circle.act (decM (1 : Fin (K.unop.len + 1 + 1))) 1 = 0 by
      rw [decM_one, Circle.act_uncut])

/-- `P_k ≅ 𝟏 ∨ S¹_k` with collapse maps `pathRet`, `pathProj`. -/
theorem isWedge_path (K : SimplexCategoryᵒᵖ) : IsWedge (pathRet K) (pathProj.app K) where
  cover a ha := by
    obtain ⟨z, hz⟩ : ∃ z : Fin (K.unop.len + 1), a = z.succ := Fin.eq_succ_of_ne_zero ha
    subst hz
    change (if z.succ = (1 : Fin (K.unop.len + 1 + 1)) then (1 : Fin 2) else 0) = 0 ↔
      (pathProj.app K).toFun z.succ ≠ 0
    rw [pathProj_succ]
    show _ ↔ z ≠ (0 : Fin (K.unop.len + 1))
    simp only [← Fin.succ_zero_eq_one, Fin.succ_inj]
    by_cases hz : z = 0 <;> simp [hz]
  inj₁ a b ha hab := by
    change (if a = 1 then (1 : Fin 2) else 0) ≠ 0 at ha
    change (if a = 1 then (1 : Fin 2) else 0) = (if b = 1 then (1 : Fin 2) else 0) at hab
    by_cases h1 : a = 1
    · by_cases h2 : b = 1
      · rw [h1, h2]
      · simp [h1, h2] at hab
    · simp [h1] at ha
  inj₂ a b ha hab := by
    have ha0 : a ≠ 0 := fun h => ha (by rw [h]; exact pathProj_zero K)
    obtain ⟨z, hz⟩ : ∃ z : Fin (K.unop.len + 1), a = z.succ := Fin.eq_succ_of_ne_zero ha0
    subst hz
    rw [pathProj_succ] at ha hab
    have hb0 : b ≠ 0 := fun h => ha (by rw [hab, h]; exact pathProj_zero K)
    obtain ⟨z', hz'⟩ : ∃ z : Fin (K.unop.len + 1), b = z.succ := Fin.eq_succ_of_ne_zero hb0
    subst hz'
    rw [pathProj_succ] at hab
    rw [hab]
  surj₁ c := by
    refine ⟨if c = 0 then 0 else 1, ?_⟩
    change (if (if c = 0 then (0 : Fin (K.unop.len + 1 + 1)) else 1) = 1 then (1 : Fin 2) else 0) = c
    fin_cases c <;> simp
  surj₂ c := ⟨c.succ, pathProj_succ K c⟩

/-! ### The extra degeneracy -/

/-- Prepending a `0`. -/
def shiftM {k : ℕ} (β : Fin (k + 1) →o Fin 2) : Fin (k + 1 + 1) →o Fin 2 :=
  ⟨Fin.cons 0 β, fun a b hab => by
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (by simp [Fin.succ_ne_zero])
      | succ b => exact β.monotone (Fin.succ_le_succ_iff.1 hab)⟩

@[simp] lemma shiftM_zero {k : ℕ} (β : Fin (k + 1) →o Fin 2) : shiftM β 0 = 0 := rfl

@[simp] lemma shiftM_succ {k : ℕ} (β : Fin (k + 1) →o Fin 2) (t : Fin (k + 1)) :
    shiftM β t.succ = β t := rfl

/-- The augmentation `P → 𝟎`. -/
def pathAug : SimplicialObject.Augmented FinPt where
  left := pathObj
  right := FinPt.of 0
  hom := { app := fun K => FinPt.toZero _, naturality := fun _ _ _ => FinPt.hom_ext fun _ => rfl }

/-- The extra degeneracy step `P_n → P_{n+1}`. -/
noncomputable def pathS (n : ℕ) : pathObj _⦋n⦌ ⟶ pathObj _⦋n + 1⦌ :=
  ⟨fun j => encM (shiftM (decM j)), by
    show encM (shiftM (const0M n)) = 0
    rw [encM_eq_zero_iff]
    ext t
    induction t using Fin.cases <;> rfl⟩

lemma pathS_toFun (n : ℕ) (j : Fin (n + 1 + 1)) : (pathS n).toFun j = encM (shiftM (decM j)) := rfl

lemma comp_toOrderHom_δ_zero {n : ℕ} (β : Fin (n + 1) →o Fin 2) :
    (shiftM β).comp (SimplexCategory.δ (n := n) 0).toOrderHom = β := by
  refine OrderHom.ext _ _ (funext fun t => ?_)
  change shiftM β (Fin.succAbove 0 t) = β t
  rw [Fin.succAbove_zero, shiftM_succ]

/-- **`P`, augmented to `𝟎`, has a (pointed) extra degeneracy.** -/
noncomputable def pathExtraDegeneracy : pathAug.ExtraDegeneracy where
  s' := FinPt.fromZero _
  s := pathS
  s'_comp_ε := FinPt.hom_zero_ext _ _
  s₀_comp_δ₁ := FinPt.hom_ext fun (j : Fin (0 + 1 + 1)) => by
    change encM ((decM (encM (shiftM (decM j)))).comp (SimplexCategory.δ (n := 0) 1).toOrderHom) = 0
    rw [decM_encM]
    refine (encM_eq_zero_iff _).2 (OrderHom.ext _ _ (funext fun t => ?_))
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    rfl
  s_comp_δ₀ n := FinPt.hom_ext fun (j : Fin (n + 1 + 1)) => by
    change encM ((decM (encM (shiftM (decM j)))).comp (SimplexCategory.δ (n := n) 0).toOrderHom) = j
    rw [decM_encM, comp_toOrderHom_δ_zero]
    exact encM_decM j
  s_comp_δ n i := FinPt.hom_ext fun (j : Fin (n + 1 + 1 + 1)) => by
    change encM ((decM (encM (shiftM (decM j)))).comp
        (SimplexCategory.δ (n := n + 1) i.succ).toOrderHom) =
      encM (shiftM (decM (encM ((decM j).comp (SimplexCategory.δ (n := n) i).toOrderHom))))
    rw [decM_encM, decM_encM]
    congr 1
    refine OrderHom.ext _ _ (funext fun t => ?_)
    induction t using Fin.cases with
    | zero =>
      change shiftM (decM j) (Fin.succAbove i.succ 0) = 0
      rw [Fin.succ_succAbove_zero]; rfl
    | succ t =>
      change shiftM (decM j) (Fin.succAbove i.succ t.succ) = (decM j) (Fin.succAbove i t)
      rw [Fin.succ_succAbove_succ, shiftM_succ]
  s_comp_σ n i := FinPt.hom_ext fun (j : Fin (n + 1 + 1)) => by
    change encM ((decM (encM (shiftM (decM j)))).comp
        (SimplexCategory.σ (n := n + 1) i.succ).toOrderHom) =
      encM (shiftM (decM (encM ((decM j).comp (SimplexCategory.σ (n := n) i).toOrderHom))))
    rw [decM_encM, decM_encM]
    congr 1
    refine OrderHom.ext _ _ (funext fun t => ?_)
    induction t using Fin.cases with
    | zero =>
      change shiftM (decM j) (Fin.predAbove i.succ 0) = 0
      have : Fin.predAbove i.succ (0 : Fin (n + 1 + 1 + 1)) = 0 := by
        simp [Fin.predAbove]
      rw [this]; rfl
    | succ t =>
      change shiftM (decM j) (Fin.predAbove i.succ t.succ) = (decM j) (Fin.predAbove i t)
      rw [Fin.succ_predAbove_succ, shiftM_succ]

/-! ### Comparison with `Δ[1]` and the quotient `Δ[1] → S¹` -/

/-- The encoding of a simplex of `Δ[1]`. -/
noncomputable def enc {K : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{u}).obj K) :
    (pathObj.obj K).Elt :=
  encM (CircleQuotient.toMono α)

lemma enc_map {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (α : (Δ[1] : SSet.{u}).obj K) :
    enc ((Δ[1] : SSet.{u}).map θ α) = (pathObj.map θ).toFun (enc α) := by
  rw [enc, CircleQuotient.toMono_map, enc, pathObj_map_encM]

lemma pathProj_enc {K : SimplexCategoryᵒᵖ} (α : (Δ[1] : SSet.{u}).obj K) :
    (pathProj.app K).toFun (enc α) = (CircleQuotient.quot.app K α).down := by
  rw [enc, pathProj_encM]
  rfl

lemma enc_vertex_one {K : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj K) :
    enc ((CircleQuotient.vertex 1).app K x) = 0 := by
  refine (encM_eq_zero_iff _).2 (OrderHom.ext _ _ (funext fun t => ?_))
  rw [CircleQuotient.vertex_app_toMono]
  rfl

lemma enc_vertex_zero {K : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj K) :
    enc ((CircleQuotient.vertex 0).app K x) = (pathIncl.app K).toFun 1 := by
  rw [pathIncl_one, enc]
  refine Eq.trans ?_ (encM_uncut_zero _)
  congr 1
  refine OrderHom.ext _ _ (funext fun t => ?_)
  rw [CircleQuotient.vertex_app_toMono]
  rfl

end SegalPath

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

end
