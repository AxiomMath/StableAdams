module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.Translation
public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.Rows
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.CircleRestriction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.SimplicialMonoidBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The circle bar of a Barratt–Eccles algebra is the strict bar of a simplicial monoid

Universe `1`. For a reduced Barratt–Eccles algebra `C` (`UniverseGeneralFreeAlgebraMonad.FreeEU.Tmonad`-algebra), the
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

namespace StableAdams.McDuffSegalGroupCompletion.RectifiedBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.McDuffSegalGroupCompletion.ActionBar

variable (C : Tmonad.{1}.Algebra)

/-! ### The strict simplicial monoid -/

/-- The degree-`k` monoid of `C`. -/
def SMon (k : SimplexCategoryᵒᵖ) : Type 1 := C.A.obj k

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
def sMon : SimplexCategoryᵒᵖ ⥤ MonCat.{1} where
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
      ih (by omega), StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar.filter_interval_succ i i' hii' (by omega), List.map_append, List.map_singleton,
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
    ((fun i => (z : Fin p → C.A.obj k) i : Fin p → SMon C k), (PUnit.unit : PUnit.{2}))
  naturality k k' θ := by
    ext z
    apply toData_injective (pointAct (sMon C)) (n := k') (p := p)
    erw [toData_inner, toData_ofData, toData_ofData]
    rfl

lemma toData_phiRow (p : ℕ) {k : SimplexCategoryᵒᵖ} (z : (circRes (powerDiagram.obj C)).obj (op ⦋p⦌) |>.obj k) :
    toData (pointAct (sMon C)) (n := k) (p := p) ((phiRow C p).app k z) =
      ((fun i => ((z : Fin p → C.A.obj k) i : SMon C k)), (PUnit.unit : PUnit.{2})) :=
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
    refine Prod.ext (funext fun j => ?_) (Subsingleton.elim (α := PUnit.{2}) _ _)
    erw [toData_barB_map]
    refine Eq.trans ?_ (val_map'_ofData (A := pointAct (sMon C)) _ _ _ _ _ _).symm
    refine Eq.trans (labAct_powerDiagram C (circle.map θ) q z j) ?_
    refine Eq.trans (congrArg (fun l => lp C (op ⦋q⦌) (l.map (FreeE.zE (z : Fin p → C.A.obj (op ⦋q⦌)))))
      (StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar.fibL_circle θ j)) ?_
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

end StableAdams.McDuffSegalGroupCompletion.RectifiedBar
