module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Adjunction
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.TruncatedLift
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.FiberSquare
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bousfield–Kan Tot tower of a Reedy fibrant cosimplicial simplicial set

For a cosimplicial simplicial set `Z` with `Z ⟶ *` a Reedy fibration (`reedyFib reedy SSet`),
and the truncated totalizations `Tot_s Z` (`TotS s`, families on
`Δ_{≤ s}`):

* `totSSucc_fibration`: `Tot_{s+1} Z ⟶ Tot_s Z` is a Kan fibration (`J.rlp` and `Fibration`);
* `totS_kanComplex`: each `Tot_s Z` is a Kan complex;
* `totTowerIsLimit` (in `StableAdams/AlgebraicTopology/HomotopyLimit/Tot/Tower/Basic.lean`): `Tot Z = lim_s Tot_s Z`;
* `totSSucc_isPullback`: the fibre square (no fibrancy needed)
  `Tot_{s+1} Z = Tot_s Z ×_{Map(∂Δ[s+1], Z^{s+1}) × Map(Δ[s+1], M^{s+1} Z)} Map(Δ[s+1], Z^{s+1})`.

The proofs follow `StableAdams.ArithmeticFractureSquare.BKCoefficient.tot_fibration_of_reedyFib`: a lifting problem of
`i : K ⟶ L` against a tower map is an extension problem for `i ▷ Δ[•]` on `Δ_{≤ s}`, solved one
degree at a time by lifting the relative latching maps (pushout-products of `i` with
`∂Δ[n] ⟶ Δ[n]`, `relLatchPushoutObjObj`) against the relative matching maps of `Z`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  HomotopicalAlgebra MorphismProperty

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy SSet

/-! ### Degrees below `n` -/

lemma degLE_le_degLT_succ (s : ℕ) : degLE s ≤ degLT (s + 1) :=
  fun _ (h : _ ≤ s) => (Nat.lt_succ_of_le h : _ < s + 1)

lemma degLT_succ_le_degLE (s : ℕ) : degLT (s + 1) ≤ degLE s :=
  fun _ (h : _ < s + 1) => (Nat.le_of_lt_succ h : _ ≤ s)

/-- `Tot_{<s+1} Z ≅ Tot_s Z` (the same index category). -/
def totPLtSuccIso (s : ℕ) : TotP.{u} (degLT (s + 1)) ≅ TotS.{u} s where
  hom := totPRestr (degLE_le_degLT_succ s)
  inv := totPRestr (degLT_succ_le_degLE s)
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma totSSucc_eq (s : ℕ) :
    totSSucc.{u} s = totPRestr (degLT_le_degLE (s + 1)) ≫ (totPLtSuccIso s).hom := rfl

lemma terminal_obj_hom_ext {X : SSet.{u}} (c : SimplexCategory)
    (f g : X ⟶ (⊤_ (SimplexCategory ⥤ SSet.{u})).obj c) : f = g :=
  (IsTerminal.isTerminalObj ((evaluation SimplexCategory SSet.{u}).obj c) _
    terminalIsTerminal).hom_ext f g

lemma whiskerLeft_terminal_ext {P : ObjectProperty SimplexCategory} {X : P.FullSubcategory ⥤ SSet.{u}}
    (f g : X ⟶ P.ι ⋙ ⊤_ (SimplexCategory ⥤ SSet.{u})) : f = g :=
  NatTrans.ext (funext fun y => terminal_obj_hom_ext y.obj _ _)

/-- The unique `P`-family on an empty index. -/
def emptyTrans {F G : SimplexCategory ⥤ SSet.{u}} : (degLT 0).ι ⋙ F ⟶ (degLT 0).ι ⋙ G where
  app y := absurd y.property (Nat.not_lt_zero _)
  naturality y := absurd y.property (Nat.not_lt_zero _)

lemma degLT_zero_trans_ext {F G : SimplexCategory ⥤ SSet.{u}}
    (f g : (degLT 0).ι ⋙ F ⟶ (degLT 0).ι ⋙ G) : f = g :=
  NatTrans.ext (funext fun y => absurd y.property (Nat.not_lt_zero _))

lemma totP_degLT_zero_hom_ext {K : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
    (f g : K ⟶ (TotP (degLT 0)).obj Z) : f = g := by
  rw [← toTotP_fromTotP f, ← toTotP_fromTotP g, degLT_zero_trans_ext (fromTotP f) (fromTotP g)]

/-- `Tot_{<0} Z` is terminal: every map to the point lifts. -/
lemma hasLiftingProperty_terminal_totP_degLT_zero {K L : SSet.{u}} (i : K ⟶ L)
    (Z : CosimplicialObject SSet.{u}) :
    HasLiftingProperty i (terminal.from ((TotP (degLT 0)).obj Z)) :=
  ⟨fun _ => ⟨⟨{ l := toTotP emptyTrans
                fac_left := totP_degLT_zero_hom_ext _ _
                fac_right := terminal.hom_ext _ _ }⟩⟩⟩

/-! ### Lifting against the tower maps -/

/-- The relative-latching criterion for one stage of the tower:
`Tot_{≤ n} Z ⟶ Tot_{< n} Z` has the right lifting property against `i` as soon as, at every
object of degree `n`, the relative latching map of `i ▷ Δ[•]` lifts against the relative matching
map of `Z ⟶ *`. -/
theorem hasLiftingProperty_totPRestr_degLT {K L : SSet.{u}} (i : K ⟶ L)
    (Z : CosimplicialObject SSet.{u}) (n : ℕ)
    (h : ∀ x : SimplexCategory, reedy.deg x = n → HasLiftingProperty
      (relLatch reedy (tensorDeltaMap i) x)
      (relMatch reedy (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) x)) :
    HasLiftingProperty i ((totPRestr (degLT_le_degLE n)).app Z) := by
  refine hasLiftingProperty_totPRestr i _ Z fun u v e => ?_
  obtain ⟨β, hβ₁, hβ₂, -⟩ := TruncReedy.exists_truncLift (r := reedy) (n := n)
    (tensorDeltaMap i) (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) h u
    (Functor.whiskerLeft (Reedy.le reedy n).ι (terminal.from (tensorDelta L)))
    (whiskerLeft_terminal_ext _ _) v e.symm (whiskerLeft_terminal_ext _ _)
  exact ⟨β, hβ₂, hβ₁⟩

/-! ### Fibrations and Kan complexes -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- Horn inclusions: the relative latching maps lift against a Reedy fibration. -/
lemma relLatch_horn_lifts {Z : CosimplicialObject SSet.{u}}
    (hZ : reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u}))) {m : ℕ}
    (k : Fin (m + 2)) (x : SimplexCategory) :
    HasLiftingProperty
      (relLatch reedy (tensorDeltaMap (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι) x)
      (relMatch reedy (terminal.from (Z : SimplexCategory ⥤ SSet.{u})) x) :=
  anodyne_relLatch_horn k x.len _ (hZ x)

lemma fibration_of_horn {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ ⦃m : ℕ⦄ (k : Fin (m + 2)),
      HasLiftingProperty (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι f) :
    modelCategoryQuillen.J.rlp f ∧ Fibration f := by
  have hJ : modelCategoryQuillen.J.rlp f := by
    intro _ _ i hi
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact h k
  exact ⟨hJ, (modelCategoryQuillen.fibration_iff _).2 hJ⟩

variable {Z : CosimplicialObject SSet.{u}}

/-- `Tot_{≤ n} Z ⟶ Tot_{< n} Z` lifts against horns for `Z` Reedy fibrant. -/
lemma totPRestr_degLT_horn
    (hZ : reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u}))) (n : ℕ)
    {m : ℕ} (k : Fin (m + 2)) :
    HasLiftingProperty (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
      ((totPRestr (degLT_le_degLE n)).app Z) :=
  hasLiftingProperty_totPRestr_degLT _ Z n fun x _ => relLatch_horn_lifts hZ k x

/-- **`Tot_{s+1} Z ⟶ Tot_s Z` is a Kan fibration** for `Z` Reedy fibrant. -/
theorem totSSucc_fibration
    (hZ : reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u}))) (s : ℕ) :
    modelCategoryQuillen.J.rlp ((totSSucc s).app Z) ∧ Fibration ((totSSucc s).app Z) := by
  refine fibration_of_horn _ fun m k => ?_
  have := totPRestr_degLT_horn hZ (s + 1) k
  rw [totSSucc_eq, NatTrans.comp_app]
  infer_instance

/-- Horn lifting against `Tot_s Z ⟶ *`. -/
lemma totS_terminal_horn
    (hZ : reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u}))) (s : ℕ)
    {m : ℕ} (k : Fin (m + 2)) :
    HasLiftingProperty (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
      (terminal.from ((TotS s).obj Z)) := by
  induction s with
  | zero =>
    have := totPRestr_degLT_horn hZ 0 k
    have := hasLiftingProperty_terminal_totP_degLT_zero
      (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι Z
    rw [← terminal.comp_from ((totPRestr (degLT_le_degLE 0)).app Z)]
    infer_instance
  | succ s ih =>
    have := totPRestr_degLT_horn hZ (s + 1) k
    rw [← terminal.comp_from ((totSSucc s).app Z), totSSucc_eq, NatTrans.comp_app]
    infer_instance

/-- **Each `Tot_s Z` is a Kan complex** for `Z` Reedy fibrant. -/
theorem totS_kanComplex
    (hZ : reedyFib reedy SSet.{u} (terminal.from (Z : SimplexCategory ⥤ SSet.{u}))) (s : ℕ) :
    KanComplex ((TotS s).obj Z) :=
  kanComplex_of_hornFilling _ fun _ k => totS_terminal_horn hZ s k

/-! ### The fibre square in tower form -/

/-- The bottom map of the fibre square on `Tot_s Z`. -/
def totSSuccBot (Z : CosimplicialObject SSet.{u}) (s : ℕ) : (TotS s).obj Z ⟶
    mapS (∂Δ[s + 1] : SSet.{u}) (Z.obj ⦋s + 1⦌) ⊗ mapS Δ[s + 1] (matchObj Z (s + 1)) :=
  (totPLtSuccIso s).inv.app Z ≫ totStageBot Z (s + 1)

/-- **The fibre square of the Tot tower** (Bousfield–Kan X.6), for any cosimplicial simplicial
set `Z`:
```
Tot_{s+1} Z ──────────→ Map(Δ[s+1], Z^{s+1})
    │                         │ (y ↦ (y|∂Δ[s+1], m ∘ y))
    ↓                         ↓
 Tot_s Z ──(ℓ, m)──→ Map(∂Δ[s+1], Z^{s+1}) × Map(Δ[s+1], M^{s+1} Z)
```
is a pullback in `SSet`. -/
theorem totSSucc_isPullback (Z : CosimplicialObject SSet.{u}) (s : ℕ) :
    IsPullback (totStageTop Z (s + 1)) ((totSSucc s).app Z) (totStageRight Z (s + 1))
      (totSSuccBot Z s) :=
  (totStage_isPullback Z (s + 1)).of_iso (Iso.refl _) (Iso.refl _) ((totPLtSuccIso s).app Z)
    (Iso.refl _) (by simp) (by simp; rfl) (by simp)
    (by
      simp only [Iso.refl_hom, Category.comp_id, totSSuccBot, Iso.app_hom]
      rw [← Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
        Category.id_comp])

end StableAdams.ArithmeticFractureSquare.BKCompleteness
