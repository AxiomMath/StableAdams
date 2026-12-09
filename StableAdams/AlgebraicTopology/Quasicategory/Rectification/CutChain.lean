module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cutting a chain along a natural transformation

For a natural transformation `γ : x → y` of chains `[n] → C` and a flag `t : [n] → [1]`, the cut chain has
`x(k)` where `t(k) = 0` and `y(k)` where `t(k) = 1`, with crossing arrows `γ`. It is the composite of
`k ↦ (t(k), γ_k : x(k) → y(k))` with evaluation `[1] × Fun([1], C) → C`, so it is functorial for free, and
`x → cut → y` are natural. On relative-nerve simplices over `x`, postcomposing the last-vertex values with
`x → cut` gives a simplex over the cut chain; this is compatible with restriction of the flag.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CutChain

open SSet RelNerve

variable {C : Type u} [Category.{u} C] {n : ℕ} {x y : ComposableArrows C n} (γ : x ⟶ y)

/-- The arrows `γ_k` as a functor to arrows. -/
def Γ : Fin (n + 1) ⥤ ComposableArrows C 1 where
  obj k := ComposableArrows.mk₁ (γ.app k)
  map f := ComposableArrows.homMk₁ (x.map f) (y.map f) (γ.naturality f).symm
  map_id k := by apply ComposableArrows.hom_ext₁ <;> simp
  map_comp f g := by apply ComposableArrows.hom_ext₁ <;> simp

/-- A flag as a functor `[n] → [1]`. -/
abbrev tF (t : ⦋n⦌ ⟶ ⦋1⦌) : Fin (n + 1) ⥤ Fin 2 := (SimplexCategory.toCat.map t).toFunctor

/-- **The cut chain.** -/
def cut (t : ⦋n⦌ ⟶ ⦋1⦌) : ComposableArrows C n := (tF t).prod' (Γ γ) ⋙ evaluationUncurried (Fin 2) C

lemma cut_obj (t : ⦋n⦌ ⟶ ⦋1⦌) (k : Fin (n + 1)) :
    (cut γ t).obj k = (ComposableArrows.mk₁ (γ.app k)).obj (t.toOrderHom k) := rfl

lemma cut_map (t : ⦋n⦌ ⟶ ⦋1⦌) {k k' : Fin (n + 1)} (f : k ⟶ k') :
    (cut γ t).map f = ((Γ γ).obj k).map ((tF t).map f) ≫ ((Γ γ).map f).app (t.toOrderHom k') := rfl

lemma aux_inl {F G : Fin 2 ⥤ C} (α : F ⟶ G) {a b : Fin 2} (hab : a ≤ b) :
    α.app 0 ≫ G.map (homOfLE (Fin.zero_le b)) = F.map (homOfLE (Fin.zero_le a)) ≫ F.map (homOfLE hab) ≫ α.app b := by
  rw [← α.naturality, ← Category.assoc, ← F.map_comp]
  rfl

lemma aux_inr {F G : Fin 2 ⥤ C} (α : F ⟶ G) {a b : Fin 2} (hab : a ≤ b) :
    (F.map (homOfLE hab) ≫ α.app b) ≫ G.map (homOfLE (Fin.le_last b)) = F.map (homOfLE (Fin.le_last a)) ≫ α.app 1 := by
  rw [Category.assoc, ← α.naturality, ← Category.assoc, ← F.map_comp]
  rfl

/-- The natural map `x → cut`. -/
def inl (t : ⦋n⦌ ⟶ ⦋1⦌) : x ⟶ cut γ t where
  app k := ((Γ γ).obj k).map (homOfLE (Fin.zero_le _))
  naturality k k' f := aux_inl ((Γ γ).map f) ((tF t).map f).le

/-- The natural map `cut → y`. -/
def inr (t : ⦋n⦌ ⟶ ⦋1⦌) : cut γ t ⟶ y where
  app k := ((Γ γ).obj k).map (homOfLE (Fin.le_last _))
  naturality k k' f := aux_inr ((Γ γ).map f) ((tF t).map f).le

/-- Restricting the chains and the flag commutes with cutting. -/
lemma cut_whisker (t : ⦋n⦌ ⟶ ⦋1⦌) {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    cut (Functor.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor γ) (θ ≫ t) =
      (cut γ t).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor := rfl

/-! ### The homotopy family on relative-nerve simplices -/

variable {Z : C ⥤ SSet.{u}}

/-- The cut simplex: last-vertex values `Z(x(β m') → cut(β m')) (ev s β)`. -/
noncomputable def hFam {q : ℕ} (s : Simp Z q) {y : ComposableArrows C q} (γ : s.b ⟶ y) (t : ⦋q⦌ ⟶ ⦋1⦌) :
    LVFam Z (cut γ t) where
  z β := (Z.map ((inl γ t).app _)).app _ (ev s β)
  nat β θ := by
    rw [← NatTrans.naturality_apply, ev_map]
    change ((tr Z s.b _ ≫ Z.map ((inl γ t).app _)).app _ _) = ((Z.map ((inl γ t).app _) ≫ tr Z (cut γ t) _).app _ _)
    rw [tr, tr, ← Z.map_comp, ← Z.map_comp, (inl γ t).naturality]

/-- **The cut simplex.** -/
noncomputable def hSimp {q : ℕ} (s : Simp Z q) {y : ComposableArrows C q} (γ : s.b ⟶ y) (t : ⦋q⦌ ⟶ ⦋1⦌) :
    Simp Z q := (hFam s γ t).toSimp

lemma hSimp_b {q : ℕ} (s : Simp Z q) {y : ComposableArrows C q} (γ : s.b ⟶ y) (t : ⦋q⦌ ⟶ ⦋1⦌) :
    (hSimp s γ t).b = cut γ t := rfl

lemma ev_hSimp {q m' : ℕ} (s : Simp Z q) {y : ComposableArrows C q} (γ : s.b ⟶ y) (t : ⦋q⦌ ⟶ ⦋1⦌)
    (β : ⦋m'⦌ ⟶ ⦋q⦌) : ev (hSimp s γ t) β = (Z.map ((inl γ t).app _)).app _ (ev s β) :=
  LVFam.ev_toSimp _ β

/-- **The cut simplex is compatible with restriction.** -/
lemma hSimp_mapSimp {q q' : ℕ} (s : Simp Z q) {y : ComposableArrows C q} (γ : s.b ⟶ y) (t : ⦋q⦌ ⟶ ⦋1⦌)
    (θ : ⦋q'⦌ ⟶ ⦋q⦌) :
    hSimp (mapSimp Z θ s) (Functor.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor γ) (θ ≫ t) =
      mapSimp Z θ (hSimp s γ t) := by
  refine ext_ev (cut_whisker γ t θ) fun m' β => ?_
  refine (heq_of_eq (LVFam.ev_toSimp _ β)).trans ?_
  refine HEq.trans ?_ (heq_of_eq (ev_comp (hSimp s γ t) θ β).symm)
  refine HEq.trans ?_ (heq_of_eq (ev_hSimp s γ t (β ≫ θ)).symm)
  change HEq ((Z.map _).app _ (ev (mapSimp Z θ s) β)) ((Z.map _).app _ (ev s (β ≫ θ)))
  rw [ev_comp]
  rfl

end CutChain

end StableAdams.SectionedFibrationClassification
