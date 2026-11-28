module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.Shift
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelModule
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.CircleRow
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bisimplicial suspension model of the `HZ` levels

* `susBis M n : (p, q) ↦ Vec M (S¹_p ∧ Sⁿ_q)` (outer index `p` the circle);
* **`susBisDiagIso`**: its diagonal is the level module `levelModule M (n + 1)` (`Sⁿ⁺¹ = S¹ ∧ Sⁿ`);
* `isZero_susBis_zero`: outer degree `0` vanishes;
* `susUnit M n : (susBis M n)_{1,•} ⟶ levelModule M n`, `v ↦ (j ↦ v(1 ∧ j))`, an isomorphism of simplicial
  modules (`isIso_susUnit`);
* **`susUnit_faces`**: `(d₀ - d₁ + d₂) ≫ susUnit = 0` on outer degree `2`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Finset AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.GammaConnectivity
open SimplicialSerreSpectralSequence.EilenbergZilber

variable (M : Type) [AddCommGroup M]

/-- `C ↦ (q ↦ Vec M (C ∧ Sⁿ_q))`. -/
def susRowFun (n : ℕ) : FinPt ⥤ SimplicialObject (ModuleCat.{0} ℤ) where
  obj C := sphere n ⋙ smashLeftFun C ⋙ vecModule M
  map f := Functor.whiskerLeft (sphere n) (Functor.whiskerRight (smashLeftNat f) (vecModule M))
  map_id C := by
    refine NatTrans.ext (funext fun K => ?_)
    change (vecModule M).map (smashHom (𝟙 C) (𝟙 _)) = 𝟙 _
    rw [smashHom_id', (vecModule M).map_id]
  map_comp f g := by
    refine NatTrans.ext (funext fun K => ?_)
    change (vecModule M).map (smashHom (f ≫ g) (𝟙 _)) =
      (vecModule M).map (smashHom f (𝟙 _)) ≫ (vecModule M).map (smashHom g (𝟙 _))
    rw [← Functor.map_comp, ← smashHom_comp', Category.id_comp]

/-- **The bisimplicial suspension model** `(p, q) ↦ Vec M (S¹_p ∧ Sⁿ_q)`. -/
abbrev susBis (n : ℕ) : BisimplicialObject (ModuleCat.{0} ℤ) := circle ⋙ susRowFun M n

/-- **The diagonal of `susBis M n` is the level `n + 1`.** -/
def susBisDiagIso (n : ℕ) : BisimplicialObject.diag.obj (susBis M n) ≅ levelModule M (n + 1) :=
  NatIso.ofComponents (fun K => Iso.refl _) (fun {K L} θ => by
    dsimp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    ext v
    change push (smashHom (𝟙 _) ((sphere n).map θ)) (push (smashHom (circle.map θ) (𝟙 _)) v) =
      push (smashHom (circle.map θ) ((sphere n).map θ)) v
    exact (push_comp _ _ v).symm.trans (congrArg (fun f => push f v)
      ((smashHom_comp' _ _ _ _).symm.trans (by rw [Category.comp_id, Category.id_comp]))))

theorem vec_subsingleton {X : FinPt} (h : X.n = 0) : Subsingleton (Vec M X) :=
  ⟨fun v w => Subtype.ext (funext fun k => by
    have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
    rw [hk, v.2, w.2])⟩

/-- Outer degree `0` vanishes. -/
theorem isZero_susBis_zero (n : ℕ) (K : SimplexCategoryᵒᵖ) : IsZero (((susBis M n).obj (op ⦋0⦌)).obj K) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact vec_subsingleton M (X := smashObj (circle.obj (op ⦋0⦌)) ((sphere n).obj K))
    (by change 0 * _ = 0; exact Nat.zero_mul _)

/-! ### The unit `S¹₁ ∧ X ≅ X` -/

/-- The circle in degree `1` has one nonbase point. -/
abbrev cOne : FinPt := circle.obj (op ⦋1⦌)

/-- Its unique nonbase index. -/
def i0 : Fin cOne.n := ⟨0, Nat.zero_lt_one⟩

/-- `v ↦ (j ↦ v(1 ∧ j))`. -/
def unitFun (X : FinPt) (v : Vec M (smashObj cOne X)) : Vec M X :=
  ⟨fun j => (shiftVec cOne X v).1 j i0, congrFun (shiftVec cOne X v).2 _⟩

theorem unitFun_apply (X : FinPt) (v : Vec M (smashObj cOne X)) (j : X.Elt) :
    (unitFun M X v).1 j = v.1 (smashPair (1 : Fin 2) j) := rfl

/-- The inverse `w ↦ (1 ∧ j ↦ w j)`. -/
def unitInvFun (X : FinPt) (w : Vec M X) : Vec M (smashObj cOne X) :=
  shiftVecInv cOne X ⟨fun j _ => w.1 j, funext fun _ => w.2⟩

theorem unitFun_unitInvFun (X : FinPt) (w : Vec M X) : unitFun M X (unitInvFun M X w) = w := by
  refine Subtype.ext (funext fun j => ?_)
  change (shiftVec cOne X (shiftVecInv cOne X _)).1 j i0 = _
  rw [shiftVec_shiftVecInv]

theorem unitInvFun_unitFun (X : FinPt) (v : Vec M (smashObj cOne X)) : unitInvFun M X (unitFun M X v) = v := by
  rw [show unitInvFun M X (unitFun M X v) = shiftVecInv cOne X (shiftVec cOne X v) from
    congrArg (shiftVecInv cOne X) (Subtype.ext (funext fun j => funext fun i => by
      rw [show i = i0 from Fin.ext (by have h := i.isLt; change (i : ℕ) < 1 at h; change (i : ℕ) = 0; omega)]
      rfl)), shiftVecInv_shiftVec]

/-- The additive unit. -/
def unitHom (X : FinPt) : Vec M (smashObj cOne X) →+ Vec M X where
  toFun := unitFun M X
  map_zero' := rfl
  map_add' _ _ := rfl

theorem push_unitFun {X Y : FinPt} (g : X ⟶ Y) (v : Vec M (smashObj cOne X)) :
    push g (unitFun M X v) = unitFun M Y (push (smashHom (𝟙 cOne) g) v) := by
  refine Subtype.ext (funext fun j => ?_)
  change _ = (shiftVec cOne Y (push (smashHom (𝟙 cOne) g) v)).1 j i0
  rw [shiftVec_push]
  by_cases hj : j = 0
  · subst hj; simp [push]
  · rw [push_apply_ne _ _ hj, push_apply_ne _ _ hj, Finset.sum_apply]
    rfl

/-- **The unit** `(susBis M n)_{1,•} ⟶ levelModule M n`. -/
def susUnit (n : ℕ) : (susBis M n).obj (op ⦋1⦌) ⟶ levelModule M n where
  app K := ModuleCat.ofHom (unitHom M ((sphere n).obj K)).toIntLinearMap
  naturality {K L} θ := by
    ext v
    change unitFun M _ (push (smashHom (𝟙 cOne) ((sphere n).map θ)) v) = push ((sphere n).map θ) (unitFun M _ v)
    exact (push_unitFun M _ v).symm

theorem susUnit_app_apply (n : ℕ) (K : SimplexCategoryᵒᵖ) (v) (j) :
    (((susUnit M n).app K).hom v : Vec M ((sphere n).obj K)).1 j = (v : Vec M (smashObj cOne _)).1 (smashPair (1 : Fin 2) j) :=
  rfl

instance isIso_susUnit_app (n : ℕ) (K : SimplexCategoryᵒᵖ) : IsIso ((susUnit M n).app K) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨Function.LeftInverse.injective (g := unitInvFun M _) (unitInvFun_unitFun M _),
    Function.RightInverse.surjective (g := unitInvFun M _) (unitFun_unitInvFun M _)⟩

instance isIso_susUnit (n : ℕ) : IsIso (susUnit M n) := NatIso.isIso_of_isIso_app _

abbrev cTwo : FinPt := circle.obj (op ⦋2⦌)

theorem filter_face0 : (univ.filter fun k : cTwo.Elt =>
    (circle.map (SimplexCategory.δ (0 : Fin 3)).op).toFun k = (1 : cOne.Elt)) = {2} := by decide
theorem filter_face1 : (univ.filter fun k : cTwo.Elt =>
    (circle.map (SimplexCategory.δ (1 : Fin 3)).op).toFun k = (1 : cOne.Elt)) = {1, 2} := by decide
theorem filter_face2 : (univ.filter fun k : cTwo.Elt =>
    (circle.map (SimplexCategory.δ (2 : Fin 3)).op).toFun k = (1 : cOne.Elt)) = {1} := by decide

theorem face_unit (i : Fin 3) (F : FinPt) (v : Vec M (smashObj cTwo F)) (j : F.Elt) :
    (unitFun M F (push (smashHom (circle.map (SimplexCategory.δ i).op) (𝟙 F)) v)).1 j =
      ∑ k ∈ univ.filter (fun k : cTwo.Elt => (circle.map (SimplexCategory.δ i).op).toFun k = (1 : cOne.Elt)),
        v.1 (smashPair k j) := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨f, rfl⟩
  · rw [(unitFun M F _).2]
    exact (Finset.sum_eq_zero fun k _ => by rw [smashPair_zero_right]; exact v.2).symm
  · exact (unitFun_apply M F _ _).trans (push_smashLeft_apply _ v f (show (1 : Fin 2) ≠ 0 by decide))

theorem susUnit_faces (n : ℕ) :
    ((alternatingFaceMapComplex (SimplicialObject (ModuleCat.{0} ℤ))).obj (susBis M n)).d 2 1 ≫ susUnit M n = 0 := by
  change ((alternatingFaceMapComplex _).obj (susBis M n)).d (1 + 1) 1 ≫ _ = 0
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_three]
  refine NatTrans.ext (funext fun K => ?_)
  ext v
  refine Subtype.ext (funext fun j => ?_)
  simp only [NatTrans.app_add, NatTrans.app_neg, NatTrans.comp_app, ModuleCat.hom_add, ModuleCat.hom_neg,
    ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, pow_zero, pow_one,
    one_smul, neg_smul, Fin.val_zero, Fin.val_one, Fin.val_two, NatTrans.app_zero, ModuleCat.hom_zero,
    LinearMap.zero_apply, even_two, Even.neg_pow, one_pow]
  change ((unitFun M _ (push (smashHom (circle.map (SimplexCategory.δ (0 : Fin 3)).op) (𝟙 _)) v)) +
      -(unitFun M _ (push (smashHom (circle.map (SimplexCategory.δ (1 : Fin 3)).op) (𝟙 _)) v)) +
      (unitFun M _ (push (smashHom (circle.map (SimplexCategory.δ (2 : Fin 3)).op) (𝟙 _)) v))).1 j =
    (0 : Vec M ((sphere n).obj K)).1 j
  simp only [vec_add_val, vec_neg_val, vec_zero_val, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  rw [face_unit M 0 _ v j, face_unit M 1 _ v j, face_unit M 2 _ v j, filter_face0, filter_face1, filter_face2,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair (by decide)]
  abel
end StableAdams.ConnectiveComplexKTheory.HZ
