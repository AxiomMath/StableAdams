module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedPoints
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.ConcatenationCoordinates
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.IteratedEquivariance
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.Reindexing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Multiplicativity of the iterated cone product
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {T : Scheme.{0}} {s : SimplexCategory}

lemma assoc_pt {C : Type*} [Category C] {a b c d e f : C} (u : a ⟶ b) (v : b ⟶ c) (L : c ⟶ d)
    (A : d ⟶ e) (P : e ⟶ f) : u ≫ v ≫ ((L ≫ A) ≫ P) = ((u ≫ v ≫ L) ≫ A) ≫ P := by
  simp only [Category.assoc]

/-- Coordinate permutations of `D^n` reindex the vector and fix the label. -/
lemma PtD.perm {n m : ℕ} (e : Fin m ≃ Fin n) {c : s ⟶ SimplexCategory.mk 1} {V : T ⟶ AffA B n}
    {y : T ⟶ DTarget B n s} (h : PtD n s c V y) : PtD m s c (V ≫ reA B e) (y ≫ permApp e s) := by
  rcases h with ⟨h1, rfl⟩ | ⟨X, rfl, rfl⟩
  · exact Or.inl ⟨h1, KA_permApp e V⟩
  · exact Or.inr ⟨X ≫ reU B e, by rw [Category.assoc, reU_ι, Category.assoc], KU_permApp e c X⟩

/-- The minimum label of a concatenated family. -/
lemma labelMinN_catFun {i j : ℕ} (a : Fin (i + 1) → (s ⟶ SimplexCategory.mk 1))
    (b : Fin (j + 1) → (s ⟶ SimplexCategory.mk 1)) :
    labelMinN (i + j + 1) (catFun a b) = labelMin (labelMinN i a) (labelMinN j b) :=
  label_ext fun r => by
    rw [labelMinN_apply_eq_one, labelMin_apply, fin2_min_eq_one, labelMinN_apply_eq_one,
      labelMinN_apply_eq_one]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have := h ⟨k, by omega⟩
        rwa [catFun_lt _ _ _ (by simp; omega)] at this
      · have := h ⟨i + 1 + k, by omega⟩
        rw [catFun_ge _ _ _ (by simp; omega)] at this
        convert this using 4
        ext; simp
    · rintro ⟨ha, hb⟩ k
      by_cases hk : k.val < i + 1
      · rw [catFun_lt _ _ _ hk]; exact ha _
      · rw [catFun_ge _ _ _ hk]; exact hb _

/-- The canonical identification of coordinates `i+j+2 = (i+1)+(j+1)`. -/
def catEquiv (i j : ℕ) : Fin (i + j + 1 + 1) ≃ Fin (i + 1 + (j + 1)) := finCongr (by omega)

/-- The multiplicativity square on complement points. -/
lemma iterTau_mult_inr {i j : ℕ} (x : T ⟶ ((sphereSplitD B 1).smashPow i).obj' s)
    (y : T ⟶ ((sphereSplitD B 1).smashPow j).obj' s)
    (hxy : x ≫ ((sphereSplitD B 1).smashPow i).p s = y ≫ ((sphereSplitD B 1).smashPow j).p s)
    (h₁ : (x ≫ coprod.inr ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      (y ≫ coprod.inr ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s)) :
    (pullback.lift (x ≫ coprod.inr ≫ ((iterTau B i).app s).hom)
        (y ≫ coprod.inr ≫ ((iterTau B j).app s).hom) h₁ ≫
        smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s) ≫ permApp (catEquiv i j) s =
      liftN (x ≫ ((sphereSplitD B 1).smashPow i).p s) (i + j + 1) (catCoord i j x y)
        (catCoord_p x y hxy) ≫ coprod.inr ≫ ((iterTau B (i + j + 1)).app s).hom := by
  classical
  apply pure_extN (i + 1) (fun k => x ≫ (sphereSplitD B 1).prj s i k)
  intro P q hqx
  apply pure_extN (j + 1) (fun k => (q ≫ y) ≫ (sphereSplitD B 1).prj s j k)
  intro P' q' hqy
  obtain ⟨X, hX⟩ : ∃ X, X = q' ≫ q ≫ x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q' ≫ q ≫ y := ⟨_, rfl⟩
  choose cx Vx hVx using fun k => ((hqx k).comp q').ptD
  choose cy Vy hVy using fun k => (hqy k).ptD
  have hX' : ∀ k, PtD 1 s (cx k) (Vx k) (X ≫ (sphereSplitD B 1).prj s i k ≫ coprod.inr) :=
    fun k => (hVx k).of_eq (by
      rw [hX]; simp only [Category.assoc]
      exact congrArg (fun f => q' ≫ q ≫ f) (Category.assoc _ _ _))
  have hY' : ∀ k, PtD 1 s (cy k) (Vy k) (Y ≫ (sphereSplitD B 1).prj s j k ≫ coprod.inr) :=
    fun k => (hVy k).of_eq (by
      rw [hY]; simp only [Category.assoc]
      exact congrArg (fun f => q' ≫ q ≫ f) (Category.assoc _ _ _))
  obtain ⟨Wx, hWxp, hWxc, hWx⟩ := iterTau_pt i X cx Vx hX'
  obtain ⟨Wy, hWyp, hWyc, hWy⟩ := iterTau_pt j Y cy Vy hY'
  have hXYp : X ≫ ((sphereSplitD B 1).smashPow i).p s = Y ≫ ((sphereSplitD B 1).smashPow j).p s := by
    rw [hX, hY]; simp only [Category.assoc]; rw [hxy]
  have hXY : (X ≫ coprod.inr ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      (Y ≫ coprod.inr ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s) :=
    hWx.str.trans (hWxp.trans (hXYp.trans (hWyp.symm.trans hWy.str.symm)))
  have hP := (PtD.prod hWx hWy hXY).perm (catEquiv i j)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q' ≫ q ≫ liftN (x ≫ ((sphereSplitD B 1).smashPow i).p s) (i + j + 1)
      (catCoord i j x y) (catCoord_p x y hxy) := ⟨_, rfl⟩
  have H : ∀ k, PtD 1 s (catFun cx cy k) (catFun Vx Vy k)
      (Z ≫ (sphereSplitD B 1).prj s (i + j + 1) k ≫ coprod.inr) := by
    intro k
    have eZ : Z ≫ (sphereSplitD B 1).prj s (i + j + 1) k = q' ≫ q ≫ catCoord i j x y k := by
      rw [hZ]; simp only [Category.assoc]; rw [liftN_prj]
    by_cases hk : k.val < i + 1
    · rw [catFun_lt _ _ _ hk, catFun_lt _ _ _ hk]
      refine (hX' ⟨k, hk⟩).of_eq ?_
      have e2 : Z ≫ (sphereSplitD B 1).prj s (i + j + 1) k = X ≫ (sphereSplitD B 1).prj s i ⟨k, hk⟩ := by
        rw [eZ, catCoord_lt _ _ _ hk, hX]; simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e2.symm).trans (Category.assoc _ _ _))
    · rw [catFun_ge _ _ _ hk, catFun_ge _ _ _ hk]
      refine (hY' ⟨k - (i + 1), by omega⟩).of_eq ?_
      have e2 : Z ≫ (sphereSplitD B 1).prj s (i + j + 1) k =
          Y ≫ (sphereSplitD B 1).prj s j ⟨k - (i + 1), by omega⟩ := by
        rw [eZ, catCoord_ge _ _ _ hk, hY]; simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e2.symm).trans (Category.assoc _ _ _))
  obtain ⟨W, hWp, hWc, hW⟩ := iterTau_pt (i + j + 1) Z (catFun cx cy) (catFun Vx Vy) H
  rw [labelMinN_catFun] at hW
  have hWW : Wx ≫ pA B (i + 1) = Wy ≫ pA B (j + 1) := hWx.str.symm.trans (hXY.trans hWy.str)
  have hVv : W = (pullback.lift Wx Wy hWW ≫ concatHom B (i + 1) (j + 1)) ≫ reA B (catEquiv i j) := by
    apply aff_ext
    · rw [hWp, Category.assoc, reA_over, Category.assoc, lift_concat_over, hWxp, hZ, hX]
      simp only [Category.assoc]
      rw [liftN_p]
    · funext k
      rw [hWc, cd_reA, cd_concat]
      by_cases hk : k.val < i + 1
      · have e : catEquiv i j k = Fin.castAdd (j + 1) ⟨k, hk⟩ := Fin.ext rfl
        rw [Function.comp_apply, e, Fin.append_left, hWxc, catFun_lt _ _ _ hk]
      · have e : catEquiv i j k = Fin.natAdd (i + 1) ⟨k - (i + 1), by omega⟩ :=
          Fin.ext (by simp [catEquiv]; omega)
        rw [Function.comp_apply, e, Fin.append_right, hWyc, catFun_ge _ _ _ hk]
  rw [hVv] at hW
  have eL : q' ≫ q ≫ pullback.lift (x ≫ coprod.inr ≫ ((iterTau B i).app s).hom)
      (y ≫ coprod.inr ≫ ((iterTau B j).app s).hom) h₁ =
      pullback.lift (X ≫ coprod.inr ≫ ((iterTau B i).app s).hom)
        (Y ≫ coprod.inr ≫ ((iterTau B j).app s).hom) hXY := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hX]
      simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, hY]
      simp only [Category.assoc]
  have eR : q' ≫ q ≫ liftN (x ≫ ((sphereSplitD B 1).smashPow i).p s) (i + j + 1)
      (catCoord i j x y) (catCoord_p x y hxy) ≫ coprod.inr ≫ ((iterTau B (i + j + 1)).app s).hom =
      Z ≫ coprod.inr ≫ ((iterTau B (i + j + 1)).app s).hom := by
    rw [hZ]; simp only [Category.assoc]
  refine Eq.trans ?_ ((hP.unique hW).trans eR.symm)
  exact (assoc_pt q' q _ _ _).trans (congrArg (fun L => (L ≫ smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫
    coneProdApp s) ≫ permApp (catEquiv i j) s) eL)

@[reassoc] lemma coneProdApp_inl (i j : ℕ) (s : SimplexCategory) :
    coprod.inl ≫ coneProdApp (B := B) (i := i) (j := j) s = coprod.inl := coprod.inl_desc _ _

lemma permApp_inl {n m : ℕ} (e : Fin n ≃ Fin m) (s : SimplexCategory) :
    coprod.inl ≫ permApp (B := B) e s = coprod.inl := coprod.inl_desc _ _

/-- The multiplicativity square on a point with a collapsed first factor. -/
lemma iterTau_mult_left {i j : ℕ} (c : T ⟶ B ⨿ ((sphereSplitD B 1).smashPow i).obj' s)
    (d : T ⟶ B ⨿ ((sphereSplitD B 1).smashPow j).obj' s)
    (hcd : c ≫ splitStr (((sphereSplitD B 1).smashPow i).p s) =
      d ≫ splitStr (((sphereSplitD B 1).smashPow j).p s))
    (h₁ : (c ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      (d ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s))
    (b : T ⟶ B) (hb : c = b ≫ coprod.inl) :
    pullback.lift (c ≫ ((iterTau B i).app s).hom) (d ≫ ((iterTau B j).app s).hom) h₁ ≫
        smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s ≫ permApp (catEquiv i j) s =
      pullback.lift c d hcd ≫ prodApp (K := sphereSplitD B 1) i j s ≫
        ((iterTau B (i + j + 1)).app s).hom := by
  have hb' : c ≫ ((iterTau B i).app s).hom = b ≫ coprod.inl := by
    rw [hb, Category.assoc, SplitHom.base]
  refine (lift_smashQ_of_left_assoc (pX := σD B (i + 1) s) (pY := σD B (j + 1) s) _ _ h₁ b hb'
    (coneProdApp s ≫ permApp (catEquiv i j) s)).trans ?_
  refine (congrArg (b ≫ ·) ((coneProdApp_inl_assoc _ _ _ _).trans (permApp_inl _ _))).trans ?_
  refine Eq.trans ?_ (prodApp_left_assoc _ _ _ b hb _).symm
  exact (congrArg (b ≫ ·) ((iterTau B (i + j + 1)).app s).base).symm

/-- The multiplicativity square on a point with a collapsed second factor. -/
lemma iterTau_mult_right {i j : ℕ} (c : T ⟶ B ⨿ ((sphereSplitD B 1).smashPow i).obj' s)
    (d : T ⟶ B ⨿ ((sphereSplitD B 1).smashPow j).obj' s)
    (hcd : c ≫ splitStr (((sphereSplitD B 1).smashPow i).p s) =
      d ≫ splitStr (((sphereSplitD B 1).smashPow j).p s))
    (h₁ : (c ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      (d ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s))
    (b : T ⟶ B) (hb : d = b ≫ coprod.inl) :
    pullback.lift (c ≫ ((iterTau B i).app s).hom) (d ≫ ((iterTau B j).app s).hom) h₁ ≫
        smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s ≫ permApp (catEquiv i j) s =
      pullback.lift c d hcd ≫ prodApp (K := sphereSplitD B 1) i j s ≫
        ((iterTau B (i + j + 1)).app s).hom := by
  have hb' : d ≫ ((iterTau B j).app s).hom = b ≫ coprod.inl := by
    rw [hb, Category.assoc, SplitHom.base]
  refine (lift_smashQ_of_right_assoc (pX := σD B (i + 1) s) (pY := σD B (j + 1) s) _ _ h₁ b hb'
    (coneProdApp s ≫ permApp (catEquiv i j) s)).trans ?_
  refine (congrArg (b ≫ ·) ((coneProdApp_inl_assoc _ _ _ _).trans (permApp_inl _ _))).trans ?_
  refine Eq.trans ?_ (prodApp_right_assoc _ _ _ b hb _).symm
  exact (congrArg (b ≫ ·) ((iterTau B (i + j + 1)).app s).base).symm

/-- The multiplicativity square on every point. -/
lemma iterTau_mult_pt {i j : ℕ} (c : T ⟶ B ⨿ ((sphereSplitD B 1).smashPow i).obj' s)
    (d : T ⟶ B ⨿ ((sphereSplitD B 1).smashPow j).obj' s)
    (hcd : c ≫ splitStr (((sphereSplitD B 1).smashPow i).p s) =
      d ≫ splitStr (((sphereSplitD B 1).smashPow j).p s))
    (h₁ : (c ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      (d ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s)) :
    pullback.lift (c ≫ ((iterTau B i).app s).hom) (d ≫ ((iterTau B j).app s).hom) h₁ ≫
        smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s ≫ permApp (catEquiv i j) s =
      pullback.lift c d hcd ≫ prodApp (K := sphereSplitD B 1) i j s ≫
        ((iterTau B (i + j + 1)).app s).hom := by
  apply split_ext2 c d
  intro P q hc hd
  have L : ∀ {a : P ⟶ B ⨿ ((sphereSplitD B 1).smashPow i).obj' s}
      {b : P ⟶ B ⨿ ((sphereSplitD B 1).smashPow j).obj' s} (ha : q ≫ c = a) (hb : q ≫ d = b) h h',
      q ≫ pullback.lift (c ≫ ((iterTau B i).app s).hom) (d ≫ ((iterTau B j).app s).hom) h₁ ≫
        smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s ≫ permApp (catEquiv i j) s =
      pullback.lift (a ≫ ((iterTau B i).app s).hom) (b ≫ ((iterTau B j).app s).hom) h ≫
        smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s ≫ permApp (catEquiv i j) s ∧
      q ≫ pullback.lift c d hcd ≫ prodApp (K := sphereSplitD B 1) i j s ≫
        ((iterTau B (i + j + 1)).app s).hom =
      pullback.lift a b h' ≫ prodApp (K := sphereSplitD B 1) i j s ≫
        ((iterTau B (i + j + 1)).app s).hom := by
    intro a b ha hb h h'
    subst ha hb
    constructor
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        exact (Category.assoc _ _ _).symm.trans (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, pullback.lift_snd]
        exact (Category.assoc _ _ _).symm.trans (pullback.lift_snd _ _ _).symm
    · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hcd' : (q ≫ c) ≫ splitStr (((sphereSplitD B 1).smashPow i).p s) =
      (q ≫ d) ≫ splitStr (((sphereSplitD B 1).smashPow j).p s) := by
    rw [Category.assoc, hcd, Category.assoc]
  have h₁' : ((q ≫ c) ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      ((q ≫ d) ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s) :=
    (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
  obtain ⟨eL, eR⟩ := L rfl rfl h₁' hcd'
  refine eL.trans (Eq.trans ?_ eR.symm)
  rcases hc with ⟨b, hb⟩ | ⟨x, hx⟩
  · exact iterTau_mult_left _ _ _ _ b hb
  rcases hd with ⟨b, hb⟩ | ⟨y, hy⟩
  · exact iterTau_mult_right _ _ _ _ b hb
  have hxy : x ≫ ((sphereSplitD B 1).smashPow i).p s = y ≫ ((sphereSplitD B 1).smashPow j).p s := by
    have := hcd'
    rw [hx, hy, Category.assoc, Category.assoc, inr_splitStr, inr_splitStr] at this
    exact this
  have ex : (q ≫ c) ≫ ((iterTau B i).app s).hom = x ≫ coprod.inr ≫ ((iterTau B i).app s).hom := by
    rw [hx, Category.assoc]
  have ey : (q ≫ d) ≫ ((iterTau B j).app s).hom = y ≫ coprod.inr ≫ ((iterTau B j).app s).hom := by
    rw [hy, Category.assoc]
  have h₂' : (x ≫ coprod.inr ≫ ((iterTau B i).app s).hom) ≫ splitStr (σD B (i + 1) s) =
      (y ≫ coprod.inr ≫ ((iterTau B j).app s).hom) ≫ splitStr (σD B (j + 1) s) := by
    rw [← ex, ← ey]; exact h₁'
  refine (congrArg (· ≫ smashQ (σD B (i + 1) s) (σD B (j + 1) s) ≫ coneProdApp s ≫
    permApp (catEquiv i j) s) (liftEq ex ey h₁')).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((Category.assoc _ _ _).symm.trans ?_)
  refine (iterTau_mult_inr x y hxy h₂').trans ?_
  exact (prodApp_inr_assoc _ _ hcd' x y hx hy hxy _).symm

end StableAdams.AlgebraicPermutativeCategories
