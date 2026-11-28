module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against the whole Tot tower

If every tower map `Tot_{t+1} Z ⟶ Tot_t Z` with `t ≥ s` has the right lifting property against
`i : K ⟶ L`, then so does `Tot Z ⟶ Tot_s Z` (`hasLiftingProperty_totToTotS_of_tower`): lift one
stage at a time and pass to the limit `Tot Z = lim_t Tot_t Z` (`totTowerIsLimit`). No `lim¹`
argument is needed: the lifting property is preserved strictly by inverse limits of towers.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization

variable (Z : CosimplicialObject SSet.{u}) {K L : SSet.{u}} (i : K ⟶ L) (s : ℕ)
  (h : ∀ j, HasLiftingProperty i ((totSSucc (s + j)).app Z))
  (a : K ⟶ Tot.obj Z) (b : L ⟶ (TotS s).obj Z) (sq : CommSq a i ((totToTotS s).app Z) b)

/-- The successive lifts `L ⟶ Tot_{s+j} Z`, compatible with `a` on `K`. -/
def towerLifts (j : ℕ) :
    {l : L ⟶ (TotS (s + j)).obj Z // i ≫ l = a ≫ (totToTotS (s + j)).app Z} :=
  Nat.rec (motive := fun j =>
      {l : L ⟶ (TotS (s + j)).obj Z // i ≫ l = a ≫ (totToTotS (s + j)).app Z})
    ⟨b, sq.w.symm⟩
    (fun j l =>
      have := h j
      have sq' : CommSq (a ≫ (totToTotS (s + j + 1)).app Z) i ((totSSucc (s + j)).app Z) l.1 :=
        ⟨by rw [Category.assoc, ← NatTrans.comp_app, totToTotS_comp_totSRestr, l.2]⟩
      ⟨sq'.lift, sq'.fac_left⟩) j

lemma towerLifts_succ (j : ℕ) :
    (towerLifts Z i s h a b sq (j + 1)).1 ≫ (totSSucc (s + j)).app Z =
      (towerLifts Z i s h a b sq j).1 :=
  CommSq.fac_right _

lemma towerLifts_restr (j j' : ℕ) (hjj' : j ≤ j') :
    (towerLifts Z i s h a b sq j').1 ≫ (totSRestr (Nat.add_le_add_left hjj' s)).app Z =
      (towerLifts Z i s h a b sq j).1 := by
  induction j', hjj' using Nat.le_induction with
  | base => rfl
  | succ j' hjj' ih =>
    have e : (totSRestr (Nat.add_le_add_left (hjj'.trans (Nat.le_succ j')) s)).app Z =
        (totSSucc (s + j')).app Z ≫ (totSRestr (Nat.add_le_add_left hjj' s)).app Z := rfl
    rw [e, ← Category.assoc, towerLifts_succ, ih]

/-- The cone over the Tot tower assembled from the successive lifts. -/
def towerLiftCone : Cone (totTower Z) where
  pt := L
  π :=
    { app t := (towerLifts Z i s h a b sq t.unop).1 ≫
        (totSRestr (Nat.le_add_left t.unop s)).app Z
      naturality t t' f := by
        have hf : t'.unop ≤ t.unop := leOfHom f.unop
        change 𝟙 L ≫ (towerLifts Z i s h a b sq t'.unop).1 ≫
            (totSRestr (Nat.le_add_left t'.unop s)).app Z =
          ((towerLifts Z i s h a b sq t.unop).1 ≫ (totSRestr (Nat.le_add_left t.unop s)).app Z) ≫
            (totSRestr hf).app Z
        rw [Category.id_comp, Category.assoc, ← towerLifts_restr Z i s h a b sq _ _ hf,
          Category.assoc]
        rfl }

include h in
/-- **Lifting against `Tot Z ⟶ Tot_s Z`** from lifting against every later tower map. -/
theorem hasLiftingProperty_totToTotS_of_tower :
    HasLiftingProperty i ((totToTotS s).app Z) := by
  refine ⟨fun {a b} sq => ?_⟩
  let l : L ⟶ Tot.obj Z := (totTowerIsLimit Z).lift (towerLiftCone Z i s h a b sq)
  have hl : ∀ t : ℕ, l ≫ (totToTotS t).app Z =
      (towerLifts Z i s h a b sq t).1 ≫ (totSRestr (Nat.le_add_left t s)).app Z :=
    fun t => (totTowerIsLimit Z).fac (towerLiftCone Z i s h a b sq) (op t)
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine (totTowerIsLimit Z).hom_ext fun t => ?_
    change (i ≫ l) ≫ (totToTotS t.unop).app Z = a ≫ (totToTotS t.unop).app Z
    rw [Category.assoc, hl, ← Category.assoc, (towerLifts Z i s h a b sq t.unop).2,
      Category.assoc, ← NatTrans.comp_app, totToTotS_comp_totSRestr]
  · have e := towerLifts_restr Z i s h a b sq 0 s (Nat.zero_le s)
    rw [hl]
    have e' : (totSRestr (Nat.le_add_left s s)).app Z =
        (totSRestr (Nat.add_le_add_left (Nat.zero_le s) s)).app Z := rfl
    rw [e', e]
    rfl

end StableAdams.ArithmeticFractureSquare.BKCompleteness
