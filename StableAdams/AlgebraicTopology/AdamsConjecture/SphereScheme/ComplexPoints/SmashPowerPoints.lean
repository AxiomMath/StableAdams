module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SimplicialSpace
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.HomOnPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of positive smash powers in flat coordinates

For a split simplicial complex scheme `K = ℂ ⨿ K'` and `m : ℕ`, the existing left-nested power
`K.smashPow m` has `m + 1` factors (`smashPow 0 = K`, `smashPow (m+1) = smashPow m ∧ K`, the new
factor last). Its complement points are, analytically, the `(m+1)`-tuples of complement points of
`K`, through the actual coordinate projections `K.prj s m j` (`flatPow`); so the analytic points of
`(K^{∧(m+1)})_s` are `* ⊔ (Fin (m+1) → P(K'_s))` (`powPtCoord`). In these coordinates

* every simplicial operator fixes the basepoint, sends a tuple to the basepoint as soon as one
  coordinate is sent to the basepoint of `K_r`, and otherwise acts coordinatewise
  (`powPt_op_base`, `powPt_op_collapse`, `powPt_op_survive`);
* the smash power `φ^{∧(m+1)}` of a map of split simplicial schemes fixes the basepoint and acts
  coordinatewise on a tuple all of whose coordinates survive (`powPtHom_base`, `powPtHom_survive`);
  in particular `zPow`.

The positive power is not the ordinary empty smash `B ⨿ B` and not the grade-zero point `B`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace SplitSimplicial

variable (K : SplitSimplicial SpecC) (s : SimplexCategory)

/-- `(X^n) × X ≃ₜ X^{n+1}` by `Fin.snoc`. -/
def snocHomeo (X : Type) [TopologicalSpace X] (n : ℕ) : (Fin (n + 1) → X) × X ≃ₜ (Fin (n + 2) → X) where
  toFun q := Fin.snoc (α := fun _ => X) q.1 q.2
  invFun w := (Fin.init w, w (Fin.last _))
  left_inv q := by simp
  right_inv w := by simp
  continuous_toFun := Continuous.finSnoc (A := fun _ => X) continuous_fst continuous_snd
  continuous_invFun := continuous_id.finInit.prodMk (continuous_apply _)

/-- Flat coordinates of the complement of `K^{∧(m+1)}_s`. -/
def flatPow (m : ℕ) : Pt ((K.smashPow m).p s) ≃ₜ (Fin (m + 1) → Pt (K.p s)) :=
  match m with
  | 0 => (Homeomorph.funUnique (Fin 1) (Pt (K.p s))).symm
  | m + 1 => (powComplHomeo s K m).trans
      (((flatPow m).prodCongr (Homeomorph.refl _)).trans (snocHomeo _ m))

/-- The flat coordinates are the actual coordinate projections. -/
lemma flatPow_succ (m : ℕ) (x : Pt ((K.smashPow (m + 1)).p s)) :
    flatPow K s (m + 1) x = Fin.snoc (α := fun _ => Pt (K.p s))
      (flatPow K s m (prodPt _ _ x).1) (prodPt _ _ x).2 := rfl

theorem flatPow_apply (m : ℕ) (x : Pt ((K.smashPow m).p s)) (j : Fin (m + 1)) :
    flatPow K s m x j = Pt.map _ (K.prj s m j) (K.prj_p s m j) x := by
  induction m with
  | zero =>
    rw [Subsingleton.elim (α := Fin 1) j 0]
    apply Subtype.ext
    exact (Category.comp_id _).symm
  | succ m ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [flatPow_succ, Fin.snoc_last]
      apply Subtype.ext
      show x.1 ≫ pullback.snd _ _ = x.1 ≫ K.prj s (m + 1) (Fin.last _)
      rw [prj_last]
      rfl
    | cast i =>
      rw [flatPow_succ, Fin.snoc_castSucc]
      refine (ih _ i).trans ?_
      apply Subtype.ext
      show (x.1 ≫ pullback.fst _ _) ≫ K.prj s m i = x.1 ≫ K.prj s (m + 1) i.castSucc
      rw [prj_castSucc]
      exact Category.assoc _ _ _

/-- The inverse of the flat coordinates is the `n`-ary lift. -/
theorem flatPow_symm_val (m : ℕ) (y : Fin (m + 1) → Pt (K.p s)) :
    ((flatPow K s m).symm y).1 = liftN (𝟙 SpecC) m (fun j => (y j).1) (fun j => (y j).2) := by
  apply prjN_ext m
  intro j
  rw [liftN_prj]
  have := congrArg Subtype.val (flatPow_apply K s m ((flatPow K s m).symm y) j)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

/-- The analytic points of `K^{∧(m+1)}_s`: `* ⊔ (Fin (m+1) → P(K'_s))`. -/
def powPtCoord (m : ℕ) : Pt (splitStr ((K.smashPow m).p s)) ≃ₜ Unit ⊕ (Fin (m + 1) → Pt (K.p s)) :=
  (splitPtHomeomorph _).symm.trans (Homeomorph.sumCongr (Homeomorph.refl Unit) (flatPow K s m))

lemma powPtCoord_symm_base (m : ℕ) :
    ((powPtCoord K s m).symm (Sum.inl ())).1 = coprod.inl := splitPtHomeomorph_inl _

lemma powPtCoord_symm_tuple (m : ℕ) (y : Fin (m + 1) → Pt (K.p s)) :
    ((powPtCoord K s m).symm (Sum.inr y)).1 =
      liftN (𝟙 SpecC) m (fun j => (y j).1) (fun j => (y j).2) ≫ coprod.inr := by
  show ((flatPow K s m).symm y).1 ≫ coprod.inr = _
  rw [flatPow_symm_val]

/-- The analytic operator of the smash power along `θ : [r] ⟶ [s]`. -/
abbrev powOp (m : ℕ) {r : SimplexCategory} (θ : r ⟶ s) :
    Pt (splitStr ((K.smashPow m).p s)) → Pt (splitStr ((K.smashPow m).p r)) :=
  ((K.smashPow m).toOver).ptSimp.map θ.op

/-- The analytic operator of `K` on a complement point, read in `* ⊔ P(K'_r)`. -/
abbrev compOp {r : SimplexCategory} (θ : r ⟶ s) (y : Pt (K.p s)) : Unit ⊕ Pt (K.p r) :=
  (splitPtHomeomorph (K.p r)).symm (K.toOver.ptSimp.map θ.op (splitPtHomeomorph (K.p s) (Sum.inr y)))

variable {K s} {r : SimplexCategory} (θ : r ⟶ s)

lemma compOp_val_inr {y : Pt (K.p s)} {z : Pt (K.p r)} (h : compOp K s θ y = Sum.inr z) :
    (y.1 ≫ coprod.inr) ≫ (K.map θ).hom = z.1 ≫ coprod.inr :=
  congrArg Subtype.val ((Homeomorph.symm_apply_eq _).1 h)

lemma compOp_val_inl {y : Pt (K.p s)} (h : compOp K s θ y = Sum.inl ()) :
    (y.1 ≫ coprod.inr) ≫ (K.map θ).hom = 𝟙 SpecC ≫ coprod.inl :=
  (congrArg Subtype.val ((Homeomorph.symm_apply_eq _).1 h)).trans
    ((splitPtHomeomorph_inl _).trans (Category.id_comp _).symm)

/-- Operator case: the basepoint of a power is fixed. -/
theorem powPt_op_base (m : ℕ) :
    powPtCoord K r m (powOp K s m θ ((powPtCoord K s m).symm (Sum.inl ()))) = Sum.inl () := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  show ((powPtCoord K s m).symm (Sum.inl ())).1 ≫ ((K.smashPow m).map θ).hom = _
  rw [powPtCoord_symm_base, powPtCoord_symm_base, SplitHom.base]

/-- Operator case: a tuple one of whose coordinates is sent to the basepoint is collapsed. -/
theorem powPt_op_collapse (m : ℕ) (y : Fin (m + 1) → Pt (K.p s)) (j : Fin (m + 1))
    (hj : compOp K s θ (y j) = Sum.inl ()) :
    powPtCoord K r m (powOp K s m θ ((powPtCoord K s m).symm (Sum.inr y))) = Sum.inl () := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  show ((powPtCoord K s m).symm (Sum.inr y)).1 ≫ ((K.smashPow m).map θ).hom = _
  rw [powPtCoord_symm_tuple, powPtCoord_symm_base, Category.assoc]
  refine (powMap_collapse θ m _ j (𝟙 SpecC) ?_).trans (Category.id_comp _)
  rw [← Category.assoc _ (K.prj s m j), liftN_prj, ← Category.assoc]
  exact compOp_val_inl θ hj

/-- Operator case: a tuple all of whose coordinates survive is mapped coordinatewise. -/
theorem powPt_op_survive (m : ℕ) (y : Fin (m + 1) → Pt (K.p s)) (z : Fin (m + 1) → Pt (K.p r))
    (hz : ∀ j, compOp K s θ (y j) = Sum.inr (z j)) :
    powPtCoord K r m (powOp K s m θ ((powPtCoord K s m).symm (Sum.inr y))) = Sum.inr z := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  show ((powPtCoord K s m).symm (Sum.inr y)).1 ≫ ((K.smashPow m).map θ).hom = _
  rw [powPtCoord_symm_tuple, powPtCoord_symm_tuple, Category.assoc]
  refine (powMap_survive θ m _ (fun j => (z j).1) fun j => ?_).trans ?_
  · rw [← Category.assoc _ (K.prj s m j), liftN_prj, ← Category.assoc]
    exact compOp_val_inr θ (hz j)
  · congr 1
    exact liftN_indep _ _ _ _

/-! ### Smash powers of maps -/

variable {L : SplitSimplicial SpecC} (φ : Hom K L) (s)

/-- The analytic point map of `φ^{∧(m+1)}` in degree `s`. -/
abbrev powPtHom (m : ℕ) : Pt (splitStr ((K.smashPow m).p s)) → Pt (splitStr ((L.smashPow m).p s)) :=
  (SimpOver.ptSimpMap (smashPowHom φ m).toOver).app (op s)

/-- The analytic point map of `φ` on a complement point, read in `* ⊔ P(L'_s)`. -/
abbrev compHom (y : Pt (K.p s)) : Unit ⊕ Pt (L.p s) :=
  (splitPtHomeomorph (L.p s)).symm ((SimpOver.ptSimpMap φ.toOver).app (op s)
    (splitPtHomeomorph (K.p s) (Sum.inr y)))

theorem powPtHom_base (m : ℕ) :
    powPtCoord L s m (powPtHom s φ m ((powPtCoord K s m).symm (Sum.inl ()))) = Sum.inl () := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  show ((powPtCoord K s m).symm (Sum.inl ())).1 ≫ ((smashPowHom φ m).app s).hom = _
  rw [powPtCoord_symm_base, powPtCoord_symm_base, SplitHom.base]

/-- The smash power of a map on a tuple all of whose coordinates survive is coordinatewise. -/
theorem powPtHom_survive (m : ℕ) (y : Fin (m + 1) → Pt (K.p s)) (z : Fin (m + 1) → Pt (L.p s))
    (hz : ∀ j, compHom s φ (y j) = Sum.inr (z j)) :
    powPtCoord L s m (powPtHom s φ m ((powPtCoord K s m).symm (Sum.inr y))) = Sum.inr z := by
  rw [← Homeomorph.eq_symm_apply]
  apply Subtype.ext
  show ((powPtCoord K s m).symm (Sum.inr y)).1 ≫ ((smashPowHom φ m).app s).hom = _
  rw [powPtCoord_symm_tuple, powPtCoord_symm_tuple, Category.assoc]
  refine (powHom_survive φ m _ (fun j => (z j).1) fun j => ?_).trans ?_
  · rw [← Category.assoc _ (K.prj s m j), liftN_prj, ← Category.assoc]
    exact congrArg Subtype.val ((Homeomorph.symm_apply_eq _).1 (hz j))
  · congr 1
    exact liftN_indep _ _ _ _

end SplitSimplicial

end

end StableAdams.AlgebraicPermutativeCategories
