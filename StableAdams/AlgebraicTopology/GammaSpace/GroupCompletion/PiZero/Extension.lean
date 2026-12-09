module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.ActionProduct
public import StableAdams.AlgebraicTopology.GammaSpace.DiscretePiZero
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Shift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extension of homomorphisms along the unit `π₀ A(𝟏) → π₀ G_A^s(𝟏)`, universe-general

Existence half of `unitPi0Hom_groupCompletion`: `unitPi0Hom_extend`, for `A : GammaSpace.{u}` and abelian groups
`G : Type u`. The grouplike input is the universe-general `unitPi0Hom_bijective_of_grouplike`.
-/

open CategoryTheory Limits Opposite Simplicial Finset

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
open PtSSet StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

/-! ### The discrete Γ-space `H(G)` of an abelian group -/

section HM

variable (G : Type u) [CommGroup G]

/-- The discrete Γ-space `H(G)`, `𝐧 ↦ Gⁿ`. -/
abbrev HM : GammaSpace.{u} := MonoidGamma.gammaSpace (Additive G)

lemma hm_isSpecial : (HM G).IsSpecial := MonoidGamma.isSpecial _

/-- The special Γ-space `H(G)`. -/
abbrev hmSp : SpecialGamma.{u} := srcSp (HM G) (hm_isSpecial G)

/-- Vertices of `H(G)(𝐧)` as vectors. -/
def ofV {n : ℕ} (v : Vec (Additive G) (FinPt.of n)) : (lev (hmSp G) n) _⦋0⦌ := v

/-- Vectors as vertices of `H(G)(𝐧)`. -/
def toV {n : ℕ} (v : (lev (hmSp G) n) _⦋0⦌) : Vec (Additive G) (FinPt.of n) := v

lemma ofV_toV {n : ℕ} (v : (lev (hmSp G) n) _⦋0⦌) : ofV G (toV G v) = v := rfl

/-- The vector `(v, w) ∈ G²`. -/
def vec2 (v w : Additive G) : Vec (Additive G) (FinPt.of 2) :=
  ⟨fun s => if s = 0 then 0 else if s = 1 then v else w, by simp⟩

/-- The class of `single v`. -/
abbrev hmCls (v : Additive G) : (lev (hmSp G) 1).π₀ := SSet.π₀.mk (ofV G (single v))

lemma hmCls_eq (v : (lev (hmSp G) 1) _⦋0⦌) :
    (SSet.π₀.mk v : (lev (hmSp G) 1).π₀) = hmCls G ((toV G v).1 1) :=
  congrArg SSet.π₀.mk (vec_one_ext _ (single_one _).symm)

lemma hm_one : (1 : (lev (hmSp G) 1).π₀) = hmCls G 0 :=
  congrArg SSet.π₀.mk (vec_one_ext _ (single_one (0 : Additive G)).symm)

/-- The Γ-product on `π₀ H(G)(𝟏)` is the group law of `G`. -/
lemma hm_mul (v w : Additive G) : hmCls G v * hmCls G w = hmCls G (v + w) := by
  have hseg : segπ₀ (hmSp G) (SSet.π₀.mk (ofV G (vec2 G v w))) = (hmCls G v, hmCls G w) := by
    rw [segπ₀_mk (hmSp G) (ofV G (vec2 G v w))]
    refine Prod.ext (congrArg SSet.π₀.mk (vec_one_ext _ ?_))
      (congrArg SSet.π₀.mk (vec_one_ext _ ?_))
    · change (push (FinPt.proj 2 0) (vec2 G v w)).1 1 = _
      rw [push_proj_one]; exact (single_one v).symm
    · change (push (FinPt.proj 2 1) (vec2 G v w)).1 1 = _
      rw [push_proj_one]; exact (single_one w).symm
  rw [π₀_mul_spec _ hseg, SSet.mapπ₀_mk (mulMap (hmSp G)) (ofV G (vec2 G v w))]
  refine congrArg SSet.π₀.mk (vec_one_ext _ ?_)
  change (push (FinPt.fold 2) (vec2 G v w)).1 1 = _
  rw [push_fold_two]
  exact (single_one (v + w)).symm

/-- **`H(G)` is grouplike.** -/
theorem hm_isGrouplike : IsGrouplike (hmSp G) :=
  isGrouplike_of_pi0 (hmSp G) fun c => by
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨hmCls G (-(toV G v).1 1), ?_⟩
    rw [hmCls_eq, hm_mul, add_neg_cancel, hm_one]

/-- Evaluation at the nonbase point, `π₀ H(G)(𝟏) → G` (additively). -/
def evH (a : (lev (hmSp G) 1).π₀) : Additive G := evalOne (Additive G) a

lemma evH_hmCls (v : Additive G) : evH G (hmCls G v) = v := single_one v

/-- Evaluation `π₀ H(G)(𝟏) →* G`. -/
def hmEval : (lev (hmSp G) 1).π₀ →* G where
  toFun a := Additive.toMul (evH G a)
  map_one' := by rw [hm_one, evH_hmCls]; rfl
  map_mul' a b := by
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
    rw [hmCls_eq, hmCls_eq, hm_mul, evH_hmCls, evH_hmCls, evH_hmCls, toMul_add]

end HM

/-! ### The Γ-map `A → H(G)` of a homomorphism `π₀ A(𝟏) →* G` -/

section ToHM

variable {G : Type u} [CommGroup G] (A : SpecialGamma.{u}) (f : (lev A 1).π₀ →* G)

/-- The underlying simplicial set of `A(S)`. -/
abbrev L (S : FinPt) : SSet.{u} := toSSet.obj (A.obj.obj.obj S)

/-- The component of a simplex. -/
def cls {S : FinPt} {K : SimplexCategoryᵒᵖ} (x : (L A S).obj K) : (L A S).π₀ :=
  SSet.π₀.mk ((L A S).map (SimplexCategory.const ⦋0⦌ K.unop 0).op x)

lemma cls_map {S : FinPt} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (x : (L A S).obj K) :
    cls A ((L A S).map θ x) = cls A x := by
  unfold cls
  have h : θ ≫ (SimplexCategory.const ⦋0⦌ K'.unop 0).op =
      (SimplexCategory.const ⦋0⦌ K.unop (θ.unop.toOrderHom 0)).op := rfl
  rw [← Functor.map_comp_apply, h]
  exact RealizationPiZero.mk_map_const K.unop x _

lemma cls_act {S T : FinPt} (g : S ⟶ T) {K : SimplexCategoryᵒᵖ} (x : (L A S).obj K) :
    cls A (A.obj.act g K x) = piAct A g (cls A x) := by
  unfold cls
  rw [piAct, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (A.obj.act_naturality g _ x).symm

lemma cls_point {S : FinPt} {K : SimplexCategoryᵒᵖ} :
    cls A (((A.obj.obj.obj S).obj K).point : (L A S).obj K) =
      SSet.π₀.mk (((A.obj.obj.obj S).obj (op ⦋0⦌)).point) :=
  congrArg SSet.π₀.mk (((A.obj.obj.obj S).map (SimplexCategory.const ⦋0⦌ K.unop 0).op).map_point)

lemma piAct_point {S : FinPt} (g : S ⟶ FinPt.of 1) :
    piAct A g (SSet.π₀.mk (((A.obj.obj.obj S).obj (op ⦋0⦌)).point)) = 1 := by
  exact congrArg SSet.π₀.mk (((A.obj.obj.map g).app _).map_point)

/-- The coordinates `(f(π₀ A(pₛ)[x]))ₛ` of a simplex `x ∈ A(S)`. -/
def phiFun (S : FinPt) (K : SimplexCategoryᵒᵖ) (x : (L A S).obj K) : Vec (Additive G) S :=
  ⟨fun j => if h : j = 0 then 0 else
    Additive.ofMul (f (piAct A (FinPt.proj S.n (j.pred h) : S ⟶ FinPt.of 1) (cls A x))), by simp⟩

lemma phiFun_succ (S : FinPt) (K : SimplexCategoryᵒᵖ) (x : (L A S).obj K) (s : Fin S.n) :
    (phiFun A f S K x).1 s.succ =
      Additive.ofMul (f (piAct A (FinPt.proj S.n s : S ⟶ FinPt.of 1) (cls A x))) := by
  simp [phiFun]

lemma phiFun_point (S : FinPt) (K : SimplexCategoryᵒᵖ) :
    phiFun A f S K ((A.obj.obj.obj S).obj K).point = ((HM G).obj.obj S |>.obj K).point := by
  apply Subtype.ext
  funext j
  by_cases h : j = 0
  · simp [phiFun, h]; rfl
  · simp only [phiFun, h, ↓reduceDIte]
    rw [cls_point, piAct_point, map_one]
    rfl

lemma phiFun_map (S : FinPt) {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (x : (L A S).obj K) :
    phiFun A f S K' ((L A S).map θ x) = phiFun A f S K x := by
  unfold phiFun
  rw [cls_map]

lemma phiFun_act {S T : FinPt} (g : S ⟶ T) (K : SimplexCategoryᵒᵖ) (x : (L A S).obj K) :
    phiFun A f T K (A.obj.act g K x) = push g (phiFun A f S K x) := by
  apply Subtype.ext
  funext t
  refine Fin.cases ?_ (fun tp => ?_) t
  · simp [phiFun, push]
  · rw [push_apply_ne _ _ (Fin.succ_ne_zero tp)]
    refine (phiFun_succ A f T K _ tp).trans ?_
    rw [cls_act, ← piAct_comp,
      piZero_act_eq_prod, map_prod, ofMul_prod, sum_filter, sum_filter, Fin.sum_univ_succ]
    have h0 : (if g.toFun 0 = tp.succ then (phiFun A f S K x).1 0 else 0) = 0 := by
      split_ifs <;> simp [phiFun]
    rw [h0, zero_add]
    refine sum_congr rfl fun s _ => ?_
    rw [phiFun_succ]
    have hc : ((g ≫ (FinPt.proj T.n tp : T ⟶ FinPt.of 1)).toFun s.succ = 1) ↔
        g.toFun s.succ = tp.succ := by
      simp only [FinPt.comp_toFun, Function.comp_apply, FinPt.proj]
      split_ifs with h
      · simp [h]
      · simp [h]
    by_cases h : g.toFun s.succ = tp.succ
    · rw [ite_eq_left (hc.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]

/-- **The Γ-map `A → H(G)`** of a homomorphism `f : π₀ A(𝟏) →* G`. -/
def toHM : A.obj ⟶ HM G :=
  ObjectProperty.homMk
    { app S :=
        { app K := ⟨phiFun A f S K, phiFun_point A f S K⟩
          naturality _ _ θ := Pointed.Hom.ext (funext fun x => phiFun_map A f S θ x) }
      naturality _ _ g := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
        phiFun_act A f g K x)) }

lemma hmEval_toHM (a : (lev A 1).π₀) :
    hmEval G (SSet.mapπ₀ (toSSet.map ((toHM A f).hom.app (FinPt.of 1))) a) = f a := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  change Additive.toMul ((phiFun A f (FinPt.of 1) (op ⦋0⦌) x).1 (0 : Fin 1).succ) = _
  rw [phiFun_succ, toMul_ofMul]
  have hp : (FinPt.proj 1 0 : FinPt.of 1 ⟶ FinPt.of 1) = 𝟙 _ :=
    FinPt.hom_ext fun j => by
      refine Fin.cases ?_ (fun s => ?_) j
      · simp [FinPt.proj]
      · simp [FinPt.proj, Subsingleton.elim s 0]
  rw [hp, piAct_id]
  unfold cls
  rw [show SimplexCategory.const ⦋0⦌ (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop 0 = 𝟙 _ from
    Subsingleton.elim _ _, op_id, Functor.map_id_apply]

end ToHM

/-! ### Existence half of `unitPi0Hom_groupCompletion` -/

/-- **Every homomorphism `π₀ A(𝟏) →* G` to an abelian group extends along the unit
`π₀ A(𝟏) → π₀ G_A^s(𝟏)`.** -/
theorem unitPi0Hom_extend (A : GammaSpace.{u}) (hA : A.IsSpecial) (G : Type u) [CommGroup G]
    (f : (lev (srcSp A hA) 1).π₀ →* G) :
    ∃ h : (lev (gasSp A hA) 1).π₀ →* G, h.comp (unitPi0Hom A hA) = f := by
  let φ : A ⟶ HM G := toHM (srcSp A hA) f
  let gφ : gasSp A hA ⟶ gasSp (HM G) (hm_isSpecial G) := ObjectProperty.homMk (GAsMap φ)
  let P : (lev (gasSp A hA) 1).π₀ →* (lev (gasSp (HM G) (hm_isSpecial G)) 1).π₀ :=
    { toFun := SSet.mapπ₀ (fLev gφ 1)
      map_one' := mapπ₀_fLev_one gφ
      map_mul' := mapπ₀_fLev_mul gφ }
  let U := MulEquiv.ofBijective (unitPi0Hom (HM G) (hm_isSpecial G))
    (unitPi0Hom_bijective_of_grouplike _ _ (hm_isGrouplike G))
  refine ⟨(hmEval G).comp ((U.symm : _ →* _).comp P), MonoidHom.ext fun a => ?_⟩
  have hnat := congrArg (fun m => m.hom.app (FinPt.of 1)) (unitG_naturality φ)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hnat
  have hP : P (unitPi0Hom A hA a) =
      U (SSet.mapπ₀ (toSSet.map (φ.hom.app (FinPt.of 1))) a) := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    have h3 := congrArg (fun m => ((toSSet.map m).app (op ⦋0⦌)) x) hnat
    exact congrArg SSet.π₀.mk h3.symm
  change hmEval G (U.symm (P (unitPi0Hom A hA a))) = f a
  rw [hP, MulEquiv.symm_apply_apply]
  exact hmEval_toHM (srcSp A hA) f a

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
