module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.LastHorn
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinch
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Opposite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The left pinch of a quasicategory

For a simplicial set `X` and vertices `x, z`, the **left pinch** `M^L_X(x, z) → Map_X(x, z)` is
precomposition with the prism-to-cone map `[n] × [1] → [n + 1]`, `(i, 0) ↦ 0`, `(i, 1) ↦ i + 1`
(the mirror of `MappingSpace.rightPinch`). It is compared with the right pinch of the reversal
`X^op` by actual isomorphisms

* `lmapOpIso : M^L_X(x, z) ≅ (M^R_{X^op}(z, x))^op` (identity on underlying simplices),
* `fmapOpIso : Map_X(x, z) ≅ (Map_{X^op}(z, x))^op` (reverse the simplex and the interval),

under which the left pinch is the reversal of the right pinch (`leftPinch_opIso`). Since reversal
preserves weak equivalences (`isWeakEquivalence_op`) and `X^op` is a quasicategory, the left pinch
of a quasicategory is a weak equivalence of Kan complexes (`leftPinch_weq`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SliceIface

universe u

open SSet MappingSpace StableAdams.SectionedFibrationClassification.Core

lemma rev_ext_rev {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.rev.map (ext (SimplexCategory.rev.map θ)) = ext0 θ := by
  ext i : 3
  induction i using Fin.cases with
  | zero =>
    change (Fin.rev ((ext (SimplexCategory.rev.map θ)).toOrderHom (Fin.rev 0))) = 0
    rw [Fin.rev_zero, ext_apply_last, Fin.rev_last]
  | succ k =>
    change (Fin.rev ((ext (SimplexCategory.rev.map θ)).toOrderHom (Fin.rev k.succ))) = (θ.toOrderHom k).succ
    rw [Fin.rev_succ, ext_apply_castSucc, Fin.rev_castSucc, SimplexCategory.rev_map_apply, Fin.rev_rev, Fin.rev_rev]

lemma rev_ini (n : ℕ) : SimplexCategory.rev.map (ini n) = SimplexCategory.δ 0 := by
  rw [SimplexCategory.rev_map_δ, Fin.rev_last]

lemma rev_const_zero (n : ℕ) :
    SimplexCategory.rev.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 := by
  ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _

lemma rev_fin (n : ℕ) : SimplexCategory.rev.map (fin n) = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 := by
  ext i : 3
  change Fin.rev (Fin.last _) = 0
  exact Fin.rev_last _

variable {X : SSet.{u}} (x z : X _⦋0⦌)

/-- The vertex `x` of `X^op`. -/
abbrev opV (x : X _⦋0⦌) : X.op _⦋0⦌ := SSet.opObjEquiv.symm x

lemma op_map_val {U V : SimplexCategoryᵒᵖ} (f : U ⟶ V) (s : X.op.obj U) :
    SSet.opObjEquiv (X.op.map f s) = X.map (SimplexCategory.rev.map f.unop).op (SSet.opObjEquiv s) := rfl

/-- `M^L_X(x, z) ≅ (M^R_{X^op}(z, x))^op`, the identity on underlying simplices. -/
def lmapOpIso : LMap x z ≅ opFunctor.obj (RMap (N := X.op) (opV z) (opV x)) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun σ => ⟨SSet.opObjEquiv.symm σ.1, by
        refine ⟨?_, ?_⟩
        · apply SSet.opObjEquiv.injective
          change X.map (SimplexCategory.rev.map (ini _)).op σ.1 =
            X.map (SimplexCategory.rev.map (SimplexCategory.const _ ⦋0⦌ 0)).op z
          rw [rev_ini, rev_const_zero]; exact σ.2.2
        · apply SSet.opObjEquiv.injective
          change X.map (SimplexCategory.rev.map (fin _)).op σ.1 = x
          rw [rev_fin]; exact σ.2.1⟩
      invFun := fun τ => ⟨SSet.opObjEquiv τ.1, by
        refine ⟨?_, ?_⟩
        · have h := congrArg SSet.opObjEquiv τ.2.2
          change X.map (SimplexCategory.rev.map (fin _)).op _ = x at h
          rw [rev_fin] at h; exact h
        · have h := congrArg SSet.opObjEquiv τ.2.1
          change X.map (SimplexCategory.rev.map (ini _)).op _ =
            X.map (SimplexCategory.rev.map (SimplexCategory.const _ ⦋0⦌ 0)).op z at h
          rw [rev_ini, rev_const_zero] at h; exact h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    (fun {U V} θ => by
      ext σ
      apply Subtype.ext
      apply SSet.opObjEquiv.injective
      change X.map (ext0 θ.unop).op σ.1 =
        X.map (SimplexCategory.rev.map (ext (SimplexCategory.rev.map θ.unop))).op σ.1
      rw [rev_ext_rev])

/-! ### Reversal of simplices of standard simplices and of prisms -/

/-- The reversal `i ↦ (a i.rev).rev` of a simplex of `Δ[n]`. -/
def rv {n : ℕ} {V : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj V) : (Δ[n] : SSet.{u}).obj V :=
  stdSimplex.objEquiv.symm (SimplexCategory.rev.map (stdSimplex.objEquiv a))

lemma rv_rv {n : ℕ} {V : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj V) : rv (rv a) = a := by
  unfold rv
  rw [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map, Equiv.symm_apply_apply]

lemma rv_map {n : ℕ} {V W : SimplexCategoryᵒᵖ} (θ : V ⟶ W) (a : (Δ[n] : SSet.{u}).obj V) :
    rv ((Δ[n] : SSet.{u}).map θ a) = (Δ[n] : SSet.{u}).map (SimplexCategory.rev.map θ.unop).op (rv a) := by
  unfold rv
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  change SimplexCategory.rev.map (θ.unop ≫ stdSimplex.objEquiv a) =
    SimplexCategory.rev.map θ.unop ≫ SimplexCategory.rev.map (stdSimplex.objEquiv a)
  exact SimplexCategory.rev.map_comp _ _

lemma rv_const {n : ℕ} {V : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj V) (c : Fin 2) :
    rv ((SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ c)).app V a) =
      (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ c.rev)).app V (rv a) := by
  unfold rv
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext i : 3
  rfl

/-- A simplex of the prism `Δ[n] × Δ[1]`. -/
abbrev pr {n : ℕ} {V : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj V) (b : (Δ[1] : SSet.{u}).obj V) :
    ((Δ[n] : SSet.{u}) ⊗ Δ[1]).obj V := (a, b)

/-- **Reversal of a prism map** `f : Δ[n] × Δ[1] → X` to `Δ[n] × Δ[1] → X^op`. -/
def prOp {n : ℕ} (f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X.op where
  app V := ↾fun ab => SSet.opObjEquiv.symm (f.app V (pr (rv ab.1) (rv ab.2)))
  naturality V W θ := by
    ext ab
    apply SSet.opObjEquiv.injective
    change f.app W (pr (rv ((Δ[n] : SSet.{u}).map θ ab.1)) (rv ((Δ[1] : SSet.{u}).map θ ab.2))) =
      X.map (SimplexCategory.rev.map θ.unop).op (f.app V (pr (rv ab.1) (rv ab.2)))
    rw [rv_map, rv_map]
    exact NatTrans.naturality_apply f (SimplexCategory.rev.map θ.unop).op (pr (rv ab.1) (rv ab.2))

lemma prOp_app {n : ℕ} (f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) {V : SimplexCategoryᵒᵖ}
    (ab : ((Δ[n] : SSet.{u}) ⊗ Δ[1]).obj V) :
    SSet.opObjEquiv ((prOp f).app V ab) = f.app V (pr (rv ab.1) (rv ab.2)) := rfl

/-- The reverse construction `Δ[n] × Δ[1] → X^op` to `Δ[n] × Δ[1] → X`. -/
def prUnop {n : ℕ} (g : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X.op) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X where
  app V := ↾fun ab => SSet.opObjEquiv (g.app V (pr (rv ab.1) (rv ab.2)))
  naturality V W θ := by
    ext ab
    change SSet.opObjEquiv (g.app W (pr (rv ((Δ[n] : SSet.{u}).map θ ab.1)) (rv ((Δ[1] : SSet.{u}).map θ ab.2)))) =
      X.map θ (SSet.opObjEquiv (g.app V (pr (rv ab.1) (rv ab.2))))
    rw [rv_map, rv_map]
    have h := NatTrans.naturality_apply g (SimplexCategory.rev.map θ.unop).op (pr (rv ab.1) (rv ab.2))
    refine (congrArg SSet.opObjEquiv h).trans ?_
    change X.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op _ = _
    rw [SimplexCategory.rev_map_rev_map]
    rfl

lemma prUnop_prOp {n : ℕ} (f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) : prUnop (prOp f) = f := by
  ext V ab
  change f.app V (pr (rv (rv ab.1)) (rv (rv ab.2))) = f.app V ab
  rw [rv_rv, rv_rv]; rfl

lemma prOp_prUnop {n : ℕ} (g : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X.op) : prOp (prUnop g) = g := by
  ext V ab
  change SSet.opObjEquiv.symm (SSet.opObjEquiv (g.app V (pr (rv (rv ab.1)) (rv (rv ab.2))))) = g.app V ab
  rw [rv_rv, rv_rv]; rfl

lemma endIncl_prOp {n : ℕ} (f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) (c : Fin 2) (y : X _⦋0⦌)
    (h : endIncl ⦋n⦌ c.rev ≫ f = SSet.const y) : endIncl ⦋n⦌ c ≫ prOp f = SSet.const (opV y) := by
  ext V a
  apply SSet.opObjEquiv.injective
  change f.app V (pr (rv a) (rv ((SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ c)).app V a))) =
    X.map (SimplexCategory.rev.map (V.unop.const ⦋0⦌ 0)).op y
  rw [rv_const]
  have h' := congrArg (fun g => g.app V (rv a)) h
  refine h'.trans ?_
  change X.map (V.unop.const ⦋0⦌ 0).op y = _
  congr 3

lemma endIncl_prUnop {n : ℕ} (g : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X.op) (c : Fin 2) (y : X _⦋0⦌)
    (h : endIncl ⦋n⦌ c.rev ≫ g = SSet.const (opV y)) : endIncl ⦋n⦌ c ≫ prUnop g = SSet.const y := by
  ext V a
  change SSet.opObjEquiv (g.app V (pr (rv a) (rv ((SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ c)).app V a)))) =
    X.map (V.unop.const ⦋0⦌ 0).op y
  rw [rv_const]
  have h' := congrArg (fun g' => SSet.opObjEquiv (g'.app V (rv a))) h
  refine h'.trans ?_
  change X.map (SimplexCategory.rev.map (V.unop.const ⦋0⦌ 0)).op y = _
  congr 3

lemma prOp_whisker {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    prOp ((SSet.stdSimplex.map θ ▷ Δ[1]) ≫ f) = (SSet.stdSimplex.map (SimplexCategory.rev.map θ) ▷ Δ[1]) ≫ prOp f := by
  ext V ab
  apply SSet.opObjEquiv.injective
  change f.app V (pr ((SSet.stdSimplex.map θ).app V (rv ab.1)) (rv ab.2)) =
    f.app V (pr (rv ((SSet.stdSimplex.map (SimplexCategory.rev.map θ)).app V ab.1)) (rv ab.2))
  congr 3
  apply stdSimplex.objEquiv.injective
  change SimplexCategory.rev.map (stdSimplex.objEquiv ab.1) ≫ θ =
    SimplexCategory.rev.map (stdSimplex.objEquiv ab.1 ≫ SimplexCategory.rev.map θ)
  rw [Functor.map_comp, SimplexCategory.rev_map_rev_map]

/-- `Map_X(x, z) ≅ (Map_{X^op}(z, x))^op`: reverse both the simplex and the interval. -/
def fmapOpIso : FMap x z ≅ opFunctor.obj (FMap (N := X.op) (opV z) (opV x)) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun f => ⟨prOp f.1, endIncl_prOp f.1 0 z f.2.2, endIncl_prOp f.1 1 x f.2.1⟩
      invFun := fun g => ⟨prUnop g.1, endIncl_prUnop g.1 0 x g.2.2, endIncl_prUnop g.1 1 z g.2.1⟩
      left_inv := fun f => Subtype.ext (prUnop_prOp f.1)
      right_inv := fun g => Subtype.ext (prOp_prUnop g.1) })
    (fun {U V} θ => by
      ext f
      apply Subtype.ext
      exact prOp_whisker θ.unop f.1)

/-! ### The left pinch -/

/-- The prism-to-cone map `[n] × [1] → [n + 1]`, `(i, 0) ↦ 0`, `(i, 1) ↦ i + 1`. -/
def lpinchFun (n : ℕ) (i : Fin (n + 1)) (a : Fin 2) : Fin (n + 2) := if a = 0 then 0 else i.succ

lemma lpinchFun_mono (n : ℕ) {i i' : Fin (n + 1)} {a a' : Fin 2} (hi : i ≤ i') (ha : a ≤ a') :
    lpinchFun n i a ≤ lpinchFun n i' a' := by
  unfold lpinchFun
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Fin.zero_le _
  · exact absurd (h2 ▸ ha) (by rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl <;> simp_all)
  · exact Fin.succ_le_succ_iff.2 hi

lemma lpinchFun_rev (n : ℕ) (c : Fin (n + 1)) (d : Fin 2) :
    lpinchFun n c.rev d.rev = (pinchFun n c d).rev := by
  unfold lpinchFun pinchFun
  rcases Fin.exists_fin_two.1 ⟨d, rfl⟩ with rfl | rfl
  · simp [Fin.rev_castSucc]
  · simp

/-- **The simplicial prism-to-cone map** `Δ[n] × Δ[1] → Δ[n + 1]`, induced by `lpinchFun`. -/
def lpinch (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app _ := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun t => lpinchFun n ((stdSimplex.objEquiv z.1).toOrderHom t) ((stdSimplex.objEquiv z.2).toOrderHom t),
      fun _ _ h => lpinchFun_mono n ((stdSimplex.objEquiv z.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- **The left pinch** `M^L_X(x, z) → Map_X(x, z)`: precomposition with the prism-to-cone map
`(i, 0) ↦ 0`, `(i, 1) ↦ i + 1`. -/
def leftPinch : LMap x z ⟶ FMap x z where
  app U := ↾fun σ => ⟨lpinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1, by
    refine ⟨?_, ?_⟩
    · have hb : endIncl ⦋U.unop.len⦌ 0 ≫ lpinch U.unop.len =
          SSet.stdSimplex.map (SimplexCategory.const _ ⦋0⦌ 0) ≫
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ 0) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext t : 3
        change lpinchFun _ t 0 = 0
        simp [lpinchFun]
      rw [← Category.assoc, hb, Category.assoc, yonedaEquiv_symm_naturality_left, σ.2.1]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl
    · have ht : endIncl ⦋U.unop.len⦌ 1 ≫ lpinch U.unop.len =
          SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (U.unop.len + 2))) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext t : 3
        change lpinchFun _ t 1 = Fin.succAbove 0 t
        simp [lpinchFun]
      rw [← Category.assoc, ht, yonedaEquiv_symm_naturality_left, σ.2.2]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    change lpinch V.unop.len ≫ SSet.yonedaEquiv.symm (X.map (ext0 θ.unop).op σ.1) =
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ lpinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1
    rw [← yonedaEquiv_symm_naturality_left, ← Category.assoc, ← Category.assoc]
    congr 1
    refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun w => ?_)
    apply stdSimplex.objEquiv.injective
    ext t : 3
    change (ext0 θ.unop).toOrderHom (lpinchFun _ ((stdSimplex.objEquiv w.1).toOrderHom t)
        ((stdSimplex.objEquiv w.2).toOrderHom t)) =
      lpinchFun _ (θ.unop.toOrderHom ((stdSimplex.objEquiv w.1).toOrderHom t)) ((stdSimplex.objEquiv w.2).toOrderHom t)
    unfold lpinchFun
    split_ifs
    · exact ext0_zero _
    · exact ext0_succ _ _)

lemma leftPinch_val {U : SimplexCategoryᵒᵖ} (σ : (LMap x z).obj U) :
    ((leftPinch x z).app U σ).1 = lpinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1 := rfl

/-- **Under reversal the left pinch is the right pinch of `X^op`.** -/
theorem leftPinch_opIso :
    leftPinch x z ≫ (fmapOpIso x z).hom = (lmapOpIso x z).hom ≫ opFunctor.map (rightPinch (opV z) (opV x)) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
  ext V ab
  apply SSet.opObjEquiv.injective
  change X.map (stdSimplex.objEquiv ((lpinch U.unop.len).app V (pr (rv ab.1) (rv ab.2)))).op σ.1 =
    X.map (SimplexCategory.rev.map (stdSimplex.objEquiv ((pinch U.unop.len).app V ab))).op σ.1
  refine congrArg (fun w => X.map (Quiver.Hom.op w) σ.1) ?_
  ext t : 3
  change lpinchFun _ ((stdSimplex.objEquiv ab.1).toOrderHom t.rev).rev
      ((stdSimplex.objEquiv ab.2).toOrderHom t.rev).rev =
    (pinchFun _ ((stdSimplex.objEquiv ab.1).toOrderHom t.rev) ((stdSimplex.objEquiv ab.2).toOrderHom t.rev)).rev
  exact lpinchFun_rev _ _ _

/-- **The left pinch is natural** in maps of simplicial sets. -/
lemma leftPinch_natural {Y : SSet.{u}} (q : X ⟶ Y) :
    leftPinch x z ≫ CoherentMapRes.fmapPost q x z = NLMap.lmapMap q x z ≫ leftPinch (q.app _ x) (q.app _ z) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
  change (lpinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1) ≫ q = lpinch U.unop.len ≫ SSet.yonedaEquiv.symm (q.app _ σ.1)
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- **The left pinch of a quasicategory is a weak equivalence.** -/
theorem leftPinch_weq [X.Quasicategory] : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (leftPinch x z) := by
  have : X.op.Quasicategory := quasicategory_op X
  have h : leftPinch x z = (lmapOpIso x z).hom ≫ opFunctor.map (rightPinch (opV z) (opV x)) ≫ (fmapOpIso x z).inv := by
    rw [← Category.assoc, ← leftPinch_opIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_op (RPinch.rightPinch_weq (D := X.op) (opV z) (opV x))).comp
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

end SliceIface

end StableAdams.SectionedFibrationClassification
