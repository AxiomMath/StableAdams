module

public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.SimplexChainPair
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma rectification adjunction: the counit

For `Y : B ⥤ sSet`, the counit `ε_Y : L_B(R_B Y) → Y` sends a simplex `(σ, β)` of `L_B(R_B Y)(b)`,
with `σ` a relative-nerve simplex over `c : [n] → B` and `β : c_n → b`, to `Y(β) y_{[n]}(id)`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve

variable {B : Type u} [SmallCategory B]

lemma ofPair_eq_pair2 {E : SSet.{u}} (p : E ⟶ nerve B) {b : B} {n : ℕ} (e : E _⦋n⦌)
    (β : (p.app _ e).obj (Fin.last n) ⟶ b) :
    ofPair p e β = pair2 p e (overChain (p.app _ e) β) (overChain_forget _ _) := rfl

/-- **Postcomposition on pairs**: `g_*(e, β) = (e, g β)`. -/
lemma LBmap_ofPair {E : SSet.{u}} (p : E ⟶ nerve B) {b b' : B} (g : b ⟶ b') {n : ℕ} (e : E _⦋n⦌)
    (β : (p.app _ e).obj (Fin.last n) ⟶ b) : (LBmap p g).app _ (ofPair p e β) = ofPair p e (β ≫ g) := by
  rw [ofPair_eq_pair2, LBmap_pair2, ofPair_eq_pair2]
  exact pair2_ext p rfl (overChain_map g _ β) _ _

/-- **Change of total space on pairs**: `L f (e, β) = (f e, β)`. -/
lemma LBf_ofPair {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p) {b : B}
    {n : ℕ} (e : E _⦋n⦌) (β : (p.app _ e).obj (Fin.last n) ⟶ b) :
    (LBf f hf b).app _ (ofPair p e β) =
      ofPair p' (f.app _ e) (eqToHom (congrArg (fun x : ComposableArrows B n => x.obj (Fin.last n))
        (congrArg (fun F => F.app _ e) hf)) ≫ β) := by
  apply ext_simplex p'
  · rw [← NatTrans.comp_app_apply, LBf_fst, NatTrans.comp_app_apply, fst_ofPair, fst_ofPair]
  · rw [← NatTrans.comp_app_apply, LBf_snd, snd_ofPair, snd_ofPair]
    exact overChain_congr (congrArg (fun F => F.app _ e) hf).symm β

lemma eqToHom_comp_self {C : Type*} [Category C] {X Z : C} (h : X = X) (g : X ⟶ Z) : eqToHom h ≫ g = g := by
  simp

variable (Y : B ⥤ SSet.{u})

/-- The top value of a relative-nerve simplex, in the simplicial-set notation. -/
noncomputable abbrev topR {n : ℕ} (σ : (RN Y) _⦋n⦌) : (Y.obj (((proj Y).app _ σ).obj (Fin.last n))) _⦋n⦌ :=
  topv (σ : Simp Y n)

/-- The second coordinate `β` of a simplex of `L_B(R_B Y)(b)`. -/
noncomputable def betaOf {b : B} {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) :
    ((proj Y).app _ ((pullback.fst (proj Y) (fgt b)).app _ s)).obj (Fin.last n) ⟶ b :=
  (exists_ofPair (proj Y) s).choose

lemma eq_ofPair_betaOf {b : B} {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) :
    s = ofPair (proj Y) ((pullback.fst (proj Y) (fgt b)).app _ s) (betaOf Y s) :=
  (exists_ofPair (proj Y) s).choose_spec

/-- The counit on a simplex: `ε(σ, β) = Y(β) y_{[n]}(id)`. -/
noncomputable def cfun {b : B} {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) : (Y.obj b) _⦋n⦌ :=
  (Y.map (betaOf Y s)).app _ (topR Y ((pullback.fst (proj Y) (fgt b)).app _ s))

lemma cfun_key {b : B} {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) (σ' : (RN Y) _⦋n⦌)
    (hσ : σ' = σ) (β' : ((proj Y).app _ σ').obj (Fin.last n) ⟶ b) (h : ofPair (proj Y) σ' β' = ofPair (proj Y) σ β) :
    (Y.map β').app _ (topR Y σ') = (Y.map β).app _ (topR Y σ) := by
  subst hσ
  have := ofPair_injective (proj Y) σ' h
  subst this
  rfl

lemma cfun_ofPair {b : B} {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) :
    cfun Y (ofPair (proj Y) σ β) = (Y.map β).app _ (topR Y σ) :=
  cfun_key Y σ β _ (fst_ofPair (proj Y) σ β) _ (eq_ofPair_betaOf Y _).symm

/-- **Restriction of the top value.** -/
lemma topv_map {m n : ℕ} (σ : Simp Y n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (Y.obj (σ.b.obj (Fin.last n))).map θ.op (topv σ) =
      (tr Y σ.b (Fin.le_last (θ.toOrderHom (Fin.last m)))).app _ (topv (mapSimp Y θ σ)) := by
  unfold topv
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
    fs_map_id _ _ θ (fun _ => Finset.mem_univ _), y_app_fs]
  change ((tr Y σ.b _ ≫ tr Y σ.b _).app _ _) = _
  rw [tr_comp _ _ _ (Fin.le_last _)]
  rfl

lemma topR_map {m n : ℕ} (σ : (RN Y) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (Y.obj (((proj Y).app _ σ).obj (Fin.last n))).map θ.op (topR Y σ) =
      (Y.map (((proj Y).app _ σ).map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))))).app _
        (topR Y ((RN Y).map θ.op σ)) :=
  topv_map Y σ θ

lemma cfun_map {b : B} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (RN Y) _⦋n⦌)
    (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) :
    cfun Y ((LB (proj Y) b).map θ.op (ofPair (proj Y) σ β)) = (Y.obj b).map θ.op (cfun Y (ofPair (proj Y) σ β)) := by
  rw [map_ofPair, cfun_ofPair, cfun_ofPair, ← NatTrans.naturality_apply (Y.map β), topR_map]
  erw [eqToHom_comp_self, Functor.map_comp]
  rfl

lemma cfun_nat {b : B} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : (LB (proj Y) b) _⦋n⦌) :
    cfun Y ((LB (proj Y) b).map θ.op s) = (Y.obj b).map θ.op (cfun Y s) := by
  rw [eq_ofPair_betaOf Y s]
  exact cfun_map Y θ _ _

/-- The counit at `b`, `ε_b : L_B(R_B Y)(b) → Y(b)`. -/
noncomputable def counitApp (b : B) : LB (proj Y) b ⟶ Y.obj b where
  app U := ↾fun s => cfun Y (n := U.unop.len) s
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun s => by
    obtain ⟨⟨m⟩⟩ := V
    obtain ⟨⟨n⟩⟩ := U
    exact cfun_nat Y θ.unop s

lemma counitApp_ofPair {b : B} {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) :
    (counitApp Y b).app _ (ofPair (proj Y) σ β) = (Y.map β).app _ (topR Y σ) := cfun_ofPair Y σ β

lemma counitApp_LBmap {b b' : B} (g : b ⟶ b') {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) :
    (counitApp Y b').app _ ((LBmap (proj Y) g).app _ s) = (Y.map g).app _ ((counitApp Y b).app _ s) := by
  rw [eq_ofPair_betaOf Y s, LBmap_ofPair, counitApp_ofPair, counitApp_ofPair, Functor.map_comp]
  rfl

/-- **The counit** `ε_Y : L_B(R_B Y) → Y`. -/
noncomputable def counit : LBFunctor (proj Y) ⟶ Y where
  app b := counitApp Y b
  naturality b b' g := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => by
    obtain ⟨⟨n⟩⟩ := U
    exact counitApp_LBmap Y g s)

end CommaRect

end StableAdams.SectionedFibrationClassification
