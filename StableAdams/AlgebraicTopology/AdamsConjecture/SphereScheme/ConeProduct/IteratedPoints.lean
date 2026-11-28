module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DPoints
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.FiberPower
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The iterated cone product `τ̃^{(m+1)} : E^{m+1} ⟶ D^{m+1}` on points
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {s : SimplexCategory}

/-- The minimum of finitely many labels, nested as the iterated product. -/
def labelMinN : (m : ℕ) → (Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) → (s ⟶ SimplexCategory.mk 1)
  | 0, c => c 0
  | m + 1, c => labelMin (labelMinN m fun j => c j.castSucc) (c (Fin.last _))

lemma fin2_min_eq_one (a b : Fin 2) : min a b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> rcases fin2_eq_zero_or_one b with rfl | rfl <;>
    decide

lemma labelMinN_apply_eq_one : ∀ (m : ℕ) (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) (r : Fin (s.len + 1)),
    (labelMinN m c).toOrderHom r = 1 ↔ ∀ j, (c j).toOrderHom r = 1
  | 0, c, r => ⟨fun h j => by rw [Fin.fin_one_eq_zero j]; exact h, fun h => h 0⟩
  | m + 1, c, r => by
    rw [labelMinN, labelMin_apply, fin2_min_eq_one, labelMinN_apply_eq_one m]
    constructor
    · rintro ⟨h₁, h₂⟩ j
      induction j using Fin.lastCases with
      | last => exact h₂
      | cast i => exact h₁ i
    · intro h
      exact ⟨fun i => h _, h _⟩

lemma label_ext {a b : s ⟶ SimplexCategory.mk 1} (h : ∀ r, a.toOrderHom r = 1 ↔ b.toOrderHom r = 1) : a = b := by
  ext r : 3
  have := h r
  rcases fin2_eq_zero_or_one (a.toOrderHom r) with ha | ha <;>
    rcases fin2_eq_zero_or_one (b.toOrderHom r) with hb | hb
  · rw [ha, hb]
  · rw [hb] at this; exact absurd (this.2 rfl) (by rw [ha]; decide)
  · rw [ha] at this; exact absurd (this.1 rfl) (by rw [hb]; decide)
  · rw [ha, hb]

/-- The minimum label is invariant under permuting the factors. -/
lemma labelMinN_perm (m : ℕ) (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    labelMinN m (c ∘ σ) = labelMinN m c :=
  label_ext fun r => by
    rw [labelMinN_apply_eq_one, labelMinN_apply_eq_one]
    exact ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩

variable {B : Scheme.{0}} {T : Scheme.{0}}

lemma PtD.of_eq {n : ℕ} {c : s ⟶ SimplexCategory.mk 1} {V : T ⟶ AffA B n} {y y' : T ⟶ DTarget B n s}
    (h : PtD n s c V y) (e : y = y') : PtD n s c V y' := e ▸ h

lemma iterTau_app_succ (m : ℕ) (s : SimplexCategory) :
    ((iterTau B (m + 1)).app s).hom =
      smashMap ((iterTau B m).app s) (SplitHom.id _) ≫ coneProdApp s := rfl

lemma iterTau_succ_inr (m : ℕ) (x : T ⟶ ((sphereSplitD B 1).smashPow (m + 1)).obj' s)
    (f₁ : ((sphereSplitD B 1).smashPow (m + 1)).obj' s ⟶ ((sphereSplitD B 1).smashPow m).obj' s)
    (f₂ : ((sphereSplitD B 1).smashPow (m + 1)).obj' s ⟶ (sphereSplitD B 1).obj' s)
    (h₁ : f₁ = pullback.fst _ _) (h₂ : f₂ = pullback.snd _ _)
    (hc : (x ≫ f₁ ≫ coprod.inr ≫ ((iterTau B m).app s).hom) ≫ splitStr ((sphereSplitD B (m + 1)).p s) =
      (x ≫ f₂ ≫ coprod.inr) ≫ splitStr ((sphereSplitD B 1).p s)) :
    x ≫ coprod.inr ≫ ((iterTau B (m + 1)).app s).hom =
      pullback.lift (x ≫ f₁ ≫ coprod.inr ≫ ((iterTau B m).app s).hom)
        (x ≫ f₂ ≫ coprod.inr) hc ≫
        smashQ ((sphereSplitD B (m + 1)).p s) ((sphereSplitD B 1).p s) ≫ coneProdApp s := by
  subst h₁ h₂
  exact inr_smashMap_pt_assoc ((iterTau B m).app s) (SplitHom.id ((sphereSplitD B 1).p s)) x
    (coneProdApp s)

/-- The iterated product on a
complement point of `E^{m+1}` whose coordinates are the points `(c_j, V_j)` of `D^1` is the point of
`D^{m+1}` with label `min_j c_j` and the concatenated coordinates. -/
theorem iterTau_pt : ∀ (m : ℕ) (x : T ⟶ ((sphereSplitD B 1).smashPow m).obj' s)
    (c : Fin (m + 1) → (s ⟶ SimplexCategory.mk 1)) (V : Fin (m + 1) → (T ⟶ AffA B 1))
    (_ : ∀ j, PtD 1 s (c j) (V j) (x ≫ (sphereSplitD B 1).prj s m j ≫ coprod.inr)),
    ∃ W : T ⟶ AffA B (m + 1), W ≫ pA B (m + 1) = x ≫ ((sphereSplitD B 1).smashPow m).p s ∧
      (∀ k, cd W k = cd (V k) 0) ∧
      PtD (m + 1) s (labelMinN m c) W (x ≫ coprod.inr ≫ ((iterTau B m).app s).hom)
  | 0, x, c, V, h => by
    refine ⟨V 0, ?_, fun k => by rw [Fin.fin_one_eq_zero k], ?_⟩
    · have := (h 0).str
      rw [← this]
      erw [Category.assoc, Category.id_comp, inr_splitStr]
      rfl
    · have := h 0
      erw [Category.id_comp] at this
      erw [Category.comp_id]
      exact this
  | m + 1, x, c, V, h => by
    let K := sphereSplitD B 1
    let f₁ : (K.smashPow (m + 1)).obj' s ⟶ (K.smashPow m).obj' s :=
      pullback.fst ((K.smashPow m).p s) (K.p s)
    let f₂ : (K.smashPow (m + 1)).obj' s ⟶ K.obj' s := pullback.snd ((K.smashPow m).p s) (K.p s)
    have hcond : f₁ ≫ (K.smashPow m).p s = f₂ ≫ K.p s := pullback.condition
    obtain ⟨W', hW'p, hW'c, hW'⟩ := iterTau_pt m (x ≫ f₁) (fun j => c j.castSucc)
      (fun j => V j.castSucc) (fun j => by
        have := h j.castSucc
        rw [prj_castSucc] at this
        refine this.of_eq ?_
        simp only [Category.assoc]
        rfl)
    have hl := h (Fin.last _)
    rw [prj_last] at hl
    have hl' : PtD 1 s (c (Fin.last _)) (V (Fin.last _)) (x ≫ f₂ ≫ coprod.inr) := hl
    have hW'' : PtD (m + 1) s (labelMinN m fun j => c j.castSucc) W'
        (x ≫ f₁ ≫ coprod.inr ≫ ((iterTau B m).app s).hom) :=
      hW'.of_eq (Category.assoc _ _ _)
    have hyz : (x ≫ f₁ ≫ coprod.inr ≫ ((iterTau B m).app s).hom) ≫
        splitStr (σD B (m + 1) s) = (x ≫ f₂ ≫ coprod.inr) ≫ splitStr (σD B 1 s) := by
      have ez : (x ≫ f₂ ≫ coprod.inr) ≫ splitStr (σD B 1 s) = x ≫ f₂ ≫ K.p s :=
        (Category.assoc _ _ _).trans (congrArg (x ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (f₂ ≫ ·) (inr_splitStr _))))
      exact hW''.str.trans (hW'p.trans ((Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) hcond).trans ez.symm)))
    have hP := PtD.prod hW'' hl' hyz
    refine ⟨_, ?_, ?_, hP.of_eq ?_⟩
    · exact (lift_concat_over _ _ _).trans (hW'p.trans (Category.assoc _ _ _))
    · intro k
      rw [cd_concat]
      induction k using Fin.lastCases with
      | last =>
        rw [show (Fin.last (m + 1) : Fin (m + 1 + 1)) = Fin.natAdd (m + 1) (0 : Fin 1) from
          Fin.ext (by simp), Fin.append_right]
      | cast i =>
        rw [show (Fin.castSucc i : Fin (m + 1 + 1)) = Fin.castAdd 1 i from rfl, Fin.append_left,
          hW'c]
        rfl
    · exact (iterTau_succ_inr m x f₁ f₂ rfl rfl hyz).symm

end StableAdams.AlgebraicPermutativeCategories
