module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.CircleRestriction
public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.HomotopyCartesian
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The circle bar of a Barratt–Eccles algebra is the strict bar of a simplicial monoid

Universe `0`. For a reduced Barratt–Eccles algebra `C` (`UniverseGeneralFreeAlgebraMonad.FreeEU.Tmonad`-algebra), the
identity-operation products `lp`, `mul` are strictly associative and unital and natural in the simplicial degree.

* `SMon C k`, `sMon C`: the **simplicial monoid** with underlying simplicial set `U C`, product `a * b = mul b a`
  (the reversed order matches composition in action categories), unit the basepoint;
* `prod_reverse_eq_lp`: `(l.reverse).prod = lp l` in `SMon C k`;
* `val_map'_ofData` (any action `A`): in a string with data `a`, the composite of the arrows `i → i'` is
  `(a_i, …, a_{i'-1}).reverse.prod`; `toData_barB_map`: the bar operator of `θ` takes the arrows `θ(j) → θ(j+1)`;
* `act_succ_eq_succ_iff`, **`fibL_circle`**: the fibre of the circle operator `circle.map θ` over `j + 1` is
  `{t + 1 | θ(j) ≤ t < θ(j+1)}`, in increasing order;
* **`phi C : circRes (powerDiagram C) ⟶ barB (pointAct (sMon C))`**, `isIso_phi`: the circle restriction of
  the power diagram (`UniverseGeneralGammaRectification.circRes`, whose diagonal is the source of `bR`) **is** the strict
  two-sided bar `B(*, sMon C, *)`, as bisimplicial sets; `diagPhi` its diagonal isomorphism.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

variable (C : Tmonad.{0}.Algebra)

/-! ### The strict simplicial monoid -/

/-- The degree-`k` monoid of `C`. -/
def SMon (k : SimplexCategoryᵒᵖ) : Type := C.A.obj k

instance instMonoidSMon (k : SimplexCategoryᵒᵖ) : Monoid (SMon C k) where
  mul a b := UniverseGeneralGammaRectification.mul (C := C) (show C.A.obj k from b) a
  one := (C.A.obj k).point
  mul_assoc a b c := (UniverseGeneralGammaRectification.mul_assoc' (C := C) (show C.A.obj k from c) b a).symm
  one_mul a := UniverseGeneralGammaRectification.mul_one' (C := C) (show C.A.obj k from a)
  mul_one a := UniverseGeneralGammaRectification.one_mul' (C := C) (show C.A.obj k from a)

lemma smul_def {k : SimplexCategoryᵒᵖ} (a b : SMon C k) :
    a * b = UniverseGeneralGammaRectification.mul (C := C) (show C.A.obj k from b) a := rfl

lemma sone_def (k : SimplexCategoryᵒᵖ) : (1 : SMon C k) = (C.A.obj k).point := rfl

/-- **The strict simplicial monoid of `C`.** -/
def sMon : SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj k := MonCat.of (SMon C k)
  map θ := MonCat.ofHom
    { toFun := fun a => (C.A.map θ).toFun a
      map_one' := (C.A.map θ).map_point
      map_mul' := fun a b => UniverseGeneralGammaRectification.mul_map (C := C) θ b a }
  map_id k := by
    ext a
    change (C.A.map (𝟙 k)).toFun a = a
    rw [C.A.map_id]; rfl
  map_comp θ ψ := by
    ext a
    change (C.A.map (θ ≫ ψ)).toFun a = (C.A.map ψ).toFun ((C.A.map θ).toFun a)
    rw [C.A.map_comp]; rfl

variable {C}

/-- Reversed products are list products. -/
theorem prod_reverse_eq_lp {k : SimplexCategoryᵒᵖ} (l : List (SMon C k)) :
    l.reverse.prod = lp C k l := by
  induction l with
  | nil => exact (lp_nil k).symm
  | cons a l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ih]
    exact (lp_cons (C := C) a l).symm

/-! ### Composites in the bar -/

lemma filter_interval_succ {p : ℕ} (i i' : ℕ) (h : i ≤ i') (h' : i' < p) :
    (List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i' + 1)) =
      (List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i')) ++ [⟨i', h'⟩] := by
  have hR : List.Pairwise (· < ·) ((List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i')) ++
      [(⟨i', h'⟩ : Fin p)]) := by
    refine List.pairwise_append.2 ⟨(List.pairwise_lt_finRange p).filter _, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
    rw [List.mem_singleton] at hb
    subst hb
    exact Fin.lt_def.2 ha.2
  have hP : List.Perm ((List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i' + 1)))
      ((List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i')) ++ [⟨i', h'⟩]) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange p).filter _) (hR.imp ne_of_lt)]
    intro t
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append,
      List.mem_singleton]
    constructor
    · intro ht
      by_cases e : t.val = i'
      · exact Or.inr (Fin.ext e)
      · exact Or.inl ⟨ht.1, by omega⟩
    · rintro (ht | rfl)
      · exact ⟨ht.1, by omega⟩
      · exact ⟨h, by simp⟩
  exact List.Perm.eq_of_pairwise' (r := fun a b : Fin p => a ≤ b)
    (((List.pairwise_lt_finRange p).filter _).imp le_of_lt) (hR.imp le_of_lt) hP

variable {A : SAct} {n : SimplexCategoryᵒᵖ} {p : ℕ}

/-- **Composites of arrows in a string**: the arrow `i → i'` of the string with data `(a, x)` is
`(a_i, …, a_{i'-1}).reverse.prod`. -/
theorem val_map'_ofData (a : Fin p → A.M.obj n) (x : A.X.obj n) (i : ℕ) :
    ∀ (i' : ℕ) (h : i ≤ i') (hp : i' ≤ p),
      ((ofData A (a, x)).map' i i' h hp).1 =
        (((List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i'))).map a).reverse.prod := by
  intro i' h
  induction i', h using Nat.le_induction with
  | base =>
    intro hp
    have e : (List.finRange p).filter (fun t => decide (i ≤ t.val ∧ t.val < i)) = [] :=
      List.filter_eq_nil_iff.2 fun t _ => by simp
    rw [e]
    rw [(ofData A (a, x)).map'_self i hp]
    rfl
  | succ i' hii' ih =>
    intro hp
    rw [ComposableArrows.map'_comp (ofData A (a, x)) i i' (i' + 1) hii' (Nat.le_succ i') hp, comp_val,
      ih (by omega), filter_interval_succ i i' hii' (by omega), List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons]
    congr 1
    have := congrFun (congrArg Prod.fst (toData_ofData A (a, x))) ⟨i', by omega⟩
    exact this

/-- The bar operator of `θ` takes the arrows `θ(j) → θ(j+1)`. -/
theorem toData_barB_map {p p' : ℕ} (θ : (op ⦋p⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋p'⦌)
    (F : ComposableArrows (ActCat A n) p) (j : Fin p') :
    (toData A (n := n) (p := p') (((barB A).map θ).app n F)).1 j =
      (F.map' (θ.unop.toOrderHom j.castSucc).val (θ.unop.toOrderHom j.succ).val
        (θ.unop.toOrderHom.monotone (Fin.castSucc_le_succ j)) (Nat.le_of_lt_succ (θ.unop.toOrderHom j.succ).isLt)).1 := rfl

/-! ### Fibres of circle operators -/

open StableAdams.GammaSpaceHomotopyTheory.Circle in
lemma act_succ_eq_succ_iff {p p' : ℕ} (ϑ : Fin (p' + 1) → Fin (p + 1)) (hϑ : Monotone ϑ) (t : Fin p)
    (j : Fin p') :
    StableAdams.GammaSpaceHomotopyTheory.Circle.act ϑ t.succ = j.succ ↔ (ϑ j.castSucc).val ≤ t.val ∧ t.val < (ϑ j.succ).val := by
  have h1 := StableAdams.GammaSpaceHomotopyTheory.Circle.lt_iff_lt_cnt hϑ t.succ j.castSucc
  have h2 := StableAdams.GammaSpaceHomotopyTheory.Circle.lt_iff_lt_cnt hϑ t.succ j.succ
  simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h1 h2
  constructor
  · intro h
    unfold StableAdams.GammaSpaceHomotopyTheory.Circle.act at h
    split_ifs at h with hc
    · have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      constructor
      · have := h1.2 (by omega); omega
      · by_contra hn
        have := h2.1 (by omega); omega
    · exact absurd h.symm (Fin.succ_ne_zero j)
  · rintro ⟨ha, hb⟩
    have c1 := h1.1 (by omega)
    have c2 : ¬ (j.val + 1 < StableAdams.GammaSpaceHomotopyTheory.Circle.cnt ϑ t.succ) := fun hc => by have := h2.2 hc; omega
    have hc : StableAdams.GammaSpaceHomotopyTheory.Circle.cnt ϑ t.succ = j.val + 1 := by omega
    unfold StableAdams.GammaSpaceHomotopyTheory.Circle.act
    rw [dite_eq_left (by omega)]
    exact Fin.ext (by simp [hc])

/-- **The fibre of a circle operator.** -/
theorem fibL_circle {p p' : ℕ} (θ : (op ⦋p⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋p'⦌) (j : Fin p') :
    StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp.fibL (circle.map θ) j = ((List.finRange p).filter (fun t => decide
      ((θ.unop.toOrderHom j.castSucc).val ≤ t.val ∧ t.val < (θ.unop.toOrderHom j.succ).val))).map Fin.succ := by
  unfold StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp.fibL
  change (List.finRange (p + 1)).filter (fun i : Fin (p + 1) =>
    decide (StableAdams.GammaSpaceHomotopyTheory.Circle.act θ.unop.toOrderHom i = (Fin.succ j : Fin (p' + 1)))) = _
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  have h0 : decide (StableAdams.GammaSpaceHomotopyTheory.Circle.act θ.unop.toOrderHom 0 = (Fin.succ j : Fin (p' + 1))) = false := by
    rw [decide_eq_false_iff_not]
    intro h
    exact Fin.succ_ne_zero j (h.symm.trans (StableAdams.GammaSpaceHomotopyTheory.Circle.act_zero _))
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  refine List.filter_congr fun t _ => ?_
  simp only [Function.comp_apply]
  exact decide_eq_decide.2 (act_succ_eq_succ_iff _ θ.unop.toOrderHom.monotone t j)

/-! ### The comparison of bars -/

variable (C)

variable {C} in
lemma toData_injective (A : SAct) {n : SimplexCategoryᵒᵖ} {p : ℕ} :
    Function.Injective (toData A (n := n) (p := p)) := fun F G h =>
  (ofData_toData A F).symm.trans ((congrArg (ofData A) h).trans (ofData_toData A G))

variable {C} in
lemma toData_inner (A : SAct) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {p : ℕ}
    (F : ComposableArrows (ActCat A k) p) :
    toData A (n := k') (p := p) (((barB A).obj (op ⦋p⦌)).map θ F) =
      (fun i => A.M.map θ ((toData A F).1 i), A.X.map θ (toData A F).2) := rfl

/-- The row comparison `Cᵖ → B_p(*, sMon C, *)`. -/
def phiRow (p : ℕ) :
    (circRes (powerDiagram.obj C)).obj (op ⦋p⦌) ⟶ (barB (pointAct (sMon C))).obj (op ⦋p⦌) where
  app k := TypeCat.ofHom fun z => ofData (pointAct (sMon C)) (p := p)
    ((fun i => (z : Fin p → C.A.obj k) i : Fin p → SMon C k), (PUnit.unit : PUnit.{1}))
  naturality k k' θ := by
    ext z
    apply toData_injective (pointAct (sMon C)) (n := k') (p := p)
    erw [toData_inner, toData_ofData, toData_ofData]
    rfl

lemma toData_phiRow (p : ℕ) {k : SimplexCategoryᵒᵖ} (z : (circRes (powerDiagram.obj C)).obj (op ⦋p⦌) |>.obj k) :
    toData (pointAct (sMon C)) (n := k) (p := p) ((phiRow C p).app k z) =
      ((fun i => ((z : Fin p → C.A.obj k) i : SMon C k)), (PUnit.unit : PUnit.{1})) :=
  toData_ofData _ _

/-- **The circle bar of `C` is the strict bar of `sMon C`.** -/
def phi : circRes (powerDiagram.obj C) ⟶ barB (pointAct (sMon C)) where
  app P := phiRow C P.unop.len
  naturality P P' θ := by
    obtain ⟨⟨p⟩⟩ := P
    obtain ⟨⟨p'⟩⟩ := P'
    ext ⟨⟨q⟩⟩ z
    change (phiRow C p').app (op ⦋q⦌) ((labAct (powerDiagram.obj C) (circle.map θ)).app (op ⦋q⦌) z) =
      ((barB (pointAct (sMon C))).map θ).app (op ⦋q⦌) ((phiRow C p).app (op ⦋q⦌) z)
    apply toData_injective (pointAct (sMon C)) (n := op ⦋q⦌) (p := p')
    erw [toData_phiRow]
    refine Prod.ext (funext fun j => ?_) (Subsingleton.elim (α := PUnit.{1}) _ _)
    erw [toData_barB_map]
    refine Eq.trans ?_ (val_map'_ofData (A := pointAct (sMon C)) _ _ _ _ _ _).symm
    refine Eq.trans (labAct_powerDiagram C (circle.map θ) q z j) ?_
    refine Eq.trans (congrArg (fun l => lp C (op ⦋q⦌) (l.map (FreeE.zE (z : Fin p → C.A.obj (op ⦋q⦌)))))
      (fibL_circle θ j)) ?_
    refine Eq.trans ?_ (prod_reverse_eq_lp _).symm
    exact congrArg (lp C (op ⦋q⦌)) (List.map_map.trans (List.map_congr_left fun t _ => FreeE.zE_succ _ t))

instance isIso_phi : IsIso (phi C) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun P => ?_
  obtain ⟨⟨p⟩⟩ := P
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun k => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun z z' h => ?_, fun F => ?_⟩
  · have := congrArg Prod.fst (congrArg (toData (pointAct (sMon C)) (n := k) (p := p)) h)
    erw [toData_phiRow, toData_phiRow] at this
    exact funext fun i => congrFun this i
  · let F' : ComposableArrows (ActCat (pointAct (sMon C)) k) p := F
    refine ⟨(fun i => ((toData (pointAct (sMon C)) (n := k) (p := p) F').1 i : C.A.obj k)), ?_⟩
    refine Eq.trans ?_ (ofData_toData (pointAct (sMon C)) F')
    change ofData _ _ = ofData _ _
    congr 1

/-- **The diagonal isomorphism** `diag circRes(powerDiagram C) ≅ B(sMon C)`. -/
def diagPhi : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (circRes (powerDiagram.obj C)) ≅
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (barB (pointAct (sMon C))) :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.mapIso (asIso (phi C))

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar
