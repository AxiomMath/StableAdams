module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.TowerSubcomplex
public import Mathlib.Tactic.Bound
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Free Kan filling: simplices of `T X` and the laws for `T`
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

variable {X : SSet.{u}}

/-- The stage inclusion `T_r X → T X`. -/
noncomputable abbrev ιr (X : SSet.{u}) (r : ℕ) : (towerF r).obj X ⟶ T.obj X := (coconeAt X).ι.app r

/-- The transition `T_r X → T_s X`. -/
noncomputable abbrev trans (X : SSet.{u}) {r s : ℕ} (h : r ≤ s) : (towerF r).obj X ⟶ (towerF s).obj X :=
  (towerAt X).map (homOfLE h)

lemma trans_ιr (X : SSet.{u}) {r s : ℕ} (h : r ≤ s) : trans X h ≫ ιr X s = ιr X r := (coconeAt X).w (homOfLE h)

lemma trans_succ (X : SSet.{u}) {r s : ℕ} (h : r ≤ s) :
    trans X (h.trans (Nat.le_succ s)) = trans X h ≫ incl ((towerF s).obj X) := by
  have := (towerAt X).map_comp (homOfLE h) (homOfLE (Nat.le_succ s))
  exact this.trans (congrArg (trans X h ≫ ·) (towerAt_map_succ X s _))

instance trans_mono (X : SSet.{u}) {r s : ℕ} (h : r ≤ s) : Mono (trans X h) := by
  induction s, h using Nat.le_induction
  case base =>
    change Mono ((towerAt X).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  case succ s h ih =>
    rw [trans_succ X h]
    exact @mono_comp _ _ _ _ _ _ ih _ (inferInstance : Mono (incl ((towerF s).obj X)))

lemma trans_injective (X : SSet.{u}) {r s : ℕ} (h : r ≤ s) (U : SimplexCategoryᵒᵖ) :
    Function.Injective ((trans X h).app U) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance U)

/-- The stagewise subcomplexes are compatible with the transitions, in both directions. -/
lemma mem_trSub_trans (A : X.Subcomplex) {r s : ℕ} (h : r ≤ s) {U : SimplexCategoryᵒᵖ} (x : ((towerF r).obj X).obj U) :
    (trans X h).app U x ∈ (trSub A s).obj U ↔ x ∈ (trSub A r).obj U := by
  induction s, h using Nat.le_induction
  case base =>
    have e : trans X (le_refl r) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    rw [e]
    rfl
  case succ s h ih =>
    rw [trans_succ X h]
    exact ih

/-- The evaluated colimit cocone at `U` is a colimit of types. -/
noncomputable def isColimitAt (X : SSet.{u}) (U : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation _ _).obj U).mapCocone (coconeAt X)) :=
  isColimitOfPreserves ((evaluation _ _).obj U) (coconeAt_isColimit X)

/-- **Every simplex of `T X` comes from a stage.** -/
lemma exists_rep {U : SimplexCategoryᵒᵖ} (x : (T.obj X).obj U) : ∃ (r : ℕ) (x' : ((towerF r).obj X).obj U),
    (ιr X r).app U x' = x :=
  Types.jointly_surjective_of_isColimit (isColimitAt X U) x

/-- **The stage inclusions are injective.** -/
lemma ιr_injective (X : SSet.{u}) (r : ℕ) (U : SimplexCategoryᵒᵖ) : Function.Injective ((ιr X r).app U) := by
  intro x y h
  obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (isColimitAt X U)).1 h
  obtain rfl : f = g := Subsingleton.elim _ _
  exact trans_injective X (leOfHom f) U hfg

/-- Two stage representatives meet at a common stage. -/
lemma rep_common {U : SimplexCategoryᵒᵖ} {r s : ℕ} (x : ((towerF r).obj X).obj U) (y : ((towerF s).obj X).obj U)
    (h : (ιr X r).app U x = (ιr X s).app U y) :
    (trans X (le_max_left r s)).app U x = (trans X (le_max_right r s)).app U y := by
  apply ιr_injective X (max r s) U
  change ((trans X _ ≫ ιr X _).app U x) = ((trans X _ ≫ ιr X _).app U y)
  rw [trans_ιr, trans_ιr]
  exact h

/-- **The image of `T(A ⊆ X)`.** -/
noncomputable abbrev Tsub (A : X.Subcomplex) : (T.obj X).Subcomplex := Subcomplex.range (T.map A.ι)

lemma ιr_naturality {Y : SSet.{u}} (f : Y ⟶ X) (r : ℕ) : (towerF r).map f ≫ ιr X r = ιr Y r ≫ T.map f :=
  (colimit.ι tower.{u} r).naturality f

/-- **Membership in `T A` is detected by any stage representative.** -/
lemma mem_Tsub_iff (A : X.Subcomplex) {U : SimplexCategoryᵒᵖ} {r : ℕ} (x' : ((towerF r).obj X).obj U) :
    (ιr X r).app U x' ∈ (Tsub A).obj U ↔ x' ∈ (trSub A r).obj U := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨s, z', rfl⟩ := exists_rep z
    have e : (ιr X s).app U (((towerF s).map A.ι).app U z') = (ιr X r).app U x' := by
      rw [← hz]
      exact congrArg (fun φ => φ.app U z') (ιr_naturality A.ι s)
    have hz' : ((towerF s).map A.ι).app U z' ∈ (trSub A s).obj U := by
      rw [← range_towerF]
      exact ⟨z', rfl⟩
    have hc := rep_common _ _ e.symm
    have h1 := (mem_trSub_trans A (le_max_right r s) _).2 hz'
    rw [← hc] at h1
    exact (mem_trSub_trans A (le_max_left r s) x').1 h1
  · intro hx
    rw [← range_towerF] at hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨(ιr A r).app U z, (congrArg (fun φ => φ.app U z) (ιr_naturality A.ι r)).symm⟩

/-- **`T` preserves monomorphisms.** -/
instance T_map_mono {Y : SSet.{u}} (f : Y ⟶ X) [Mono f] : Mono (T.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨r, x', rfl⟩ := exists_rep x
  obtain ⟨s, y', rfl⟩ := exists_rep y
  have hx : (ιr Y r).app U x' = (ιr Y (max r s)).app U ((trans Y (le_max_left r s)).app U x') := by
    rw [← trans_ιr Y (le_max_left r s)]; rfl
  have hy : (ιr Y s).app U y' = (ιr Y (max r s)).app U ((trans Y (le_max_right r s)).app U y') := by
    rw [← trans_ιr Y (le_max_right r s)]; rfl
  rw [hx, hy] at h ⊢
  congr 1
  have hinj : Function.Injective (((towerF (max r s)).map f).app U) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance U)
  apply hinj
  apply ιr_injective X (max r s) U
  have e := congrArg (fun φ => φ.app U) (ιr_naturality f (max r s))
  change ((towerF _).map f ≫ ιr X _).app U _ = ((towerF _).map f ≫ ιr X _).app U _
  rw [ιr_naturality]
  exact h

/-- **`T` preserves binary intersections of subcomplexes.** -/
lemma Tsub_inf (A A' : X.Subcomplex) : Tsub (A ⊓ A') = Tsub A ⊓ Tsub A' := by
  ext U x
  obtain ⟨r, x', rfl⟩ := exists_rep x
  change _ ↔ _ ∈ (Tsub A).obj U ∧ _ ∈ (Tsub A').obj U
  rw [mem_Tsub_iff, mem_Tsub_iff, mem_Tsub_iff, trSub_inf]
  rfl

/-- **`T` preserves directed unions of subcomplexes.** -/
lemma Tsub_iSup {ι : Type*} [Nonempty ι] (A : ι → X.Subcomplex) (hA : Directed (· ≤ ·) A) :
    Tsub (⨆ k, A k) = ⨆ k, Tsub (A k) := by
  ext U x
  obtain ⟨r, x', rfl⟩ := exists_rep x
  rw [mem_Tsub_iff, mem_iSup_obj, trSub_iSup A hA, mem_iSup_obj]
  exact exists_congr fun k => (mem_Tsub_iff (A k) x').symm

end KanFill

end StableAdams.SectionedFibrationClassification
