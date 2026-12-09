module

public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashQuotientAssociator
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The iterated complements of smash powers as `n`-ary fiber powers

The complement of `K^{∧ (n+1)}` in degree `s` is the
left-nested fiber power of `K'_s` over `B`, with coordinate projections, an `n`-ary lift and
extensionality, and the smash-power operators are computed on points coordinatewise, collapsing
to the basepoint as soon as one coordinate does.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  (K : SplitSimplicial B) (s : SimplexCategory)

/-- The `j`-th coordinate projection of the complement of `K^{∧ (n+1)}`. -/
noncomputable def prj : (n : ℕ) → Fin (n + 1) → ((K.smashPow n).obj' s ⟶ K.obj' s)
  | 0, _ => 𝟙 _
  | n + 1, j => Fin.lastCases
      (pullback.snd ((K.smashPow n).p s) (K.p s) : (K.smashPow (n + 1)).obj' s ⟶ K.obj' s)
      (fun i => (pullback.fst ((K.smashPow n).p s) (K.p s) :
        (K.smashPow (n + 1)).obj' s ⟶ (K.smashPow n).obj' s) ≫ prj n i) j

lemma prj_zero (j : Fin 1) : K.prj s 0 j = 𝟙 _ := rfl

lemma prj_last (n : ℕ) :
    K.prj s (n + 1) (Fin.last _) = pullback.snd ((K.smashPow n).p s) (K.p s) :=
  Fin.lastCases_last

lemma prj_castSucc (n : ℕ) (i : Fin (n + 1)) :
    K.prj s (n + 1) i.castSucc = pullback.fst ((K.smashPow n).p s) (K.p s) ≫ K.prj s n i :=
  Fin.lastCases_castSucc _

lemma prj_p : ∀ (n : ℕ) (j : Fin (n + 1)), K.prj s n j ≫ K.p s = (K.smashPow n).p s
  | 0, _ => Category.id_comp _
  | n + 1, j => by
    induction j using Fin.lastCases with
    | last => rw [prj_last]; exact pullback.condition.symm
    | cast i =>
      rw [prj_castSucc]
      erw [Category.assoc, prj_p n i]
      rfl

variable {K s} {T : C}

variable (b : T ⟶ B)

/-- The `n`-ary lift, with its structure-map compatibility. -/
noncomputable def liftN' : (n : ℕ) → (x : Fin (n + 1) → (T ⟶ K.obj' s)) →
    (∀ j, x j ≫ K.p s = b) → {f : T ⟶ (K.smashPow n).obj' s // f ≫ (K.smashPow n).p s = b}
  | 0, x, h => ⟨x 0, h 0⟩
  | n + 1, x, h =>
    let r := liftN' n (fun i => x i.castSucc) (fun i => h i.castSucc)
    ⟨pullback.lift (f := (K.smashPow n).p s) (g := K.p s) r.1 (x (Fin.last _))
      (r.2.trans (h (Fin.last _)).symm), (pullback.lift_fst_assoc _ _ _ _).trans r.2⟩

/-- The `n`-ary lift into the complement of `K^{∧ (n+1)}`. -/
noncomputable def liftN (n : ℕ) (x : Fin (n + 1) → (T ⟶ K.obj' s)) (h : ∀ j, x j ≫ K.p s = b) :
    T ⟶ (K.smashPow n).obj' s :=
  (liftN' b n x h).1

variable {b}

lemma liftN_p (n : ℕ) (x : Fin (n + 1) → (T ⟶ K.obj' s)) (h : ∀ j, x j ≫ K.p s = b) :
    liftN b n x h ≫ (K.smashPow n).p s = b :=
  (liftN' b n x h).2

lemma liftN_succ (n : ℕ) (x : Fin (n + 2) → (T ⟶ K.obj' s)) (h : ∀ j, x j ≫ K.p s = b) :
    liftN b (n + 1) x h = pullback.lift (f := (K.smashPow n).p s) (g := K.p s)
      (liftN b n (fun i => x i.castSucc) (fun i => h i.castSucc))
      (x (Fin.last _)) ((liftN_p _ _ _).trans (h (Fin.last _)).symm) := rfl

lemma liftN_prj : ∀ (n : ℕ) (x : Fin (n + 1) → (T ⟶ K.obj' s))
    (h : ∀ j, x j ≫ K.p s = b) (j : Fin (n + 1)), liftN b n x h ≫ K.prj s n j = x j
  | 0, x, _, j => by rw [Subsingleton.elim (α := Fin 1) j 0]; exact Category.comp_id _
  | n + 1, x, h, j => by
    induction j using Fin.lastCases with
    | last =>
      rw [liftN_succ, prj_last]
      exact pullback.lift_snd _ _ _
    | cast i =>
      rw [liftN_succ, prj_castSucc]
      exact (pullback.lift_fst_assoc _ _ _ _).trans (liftN_prj n _ _ i)

lemma prjN_ext : ∀ (n : ℕ) {f g : T ⟶ (K.smashPow n).obj' s},
    (∀ j, f ≫ K.prj s n j = g ≫ K.prj s n j) → f = g
  | 0, f, g, h => (Category.comp_id f).symm.trans ((h 0).trans (Category.comp_id g))
  | n + 1, f, g, h => by
    apply pullback.hom_ext
    · apply prjN_ext n
      intro i
      have := h i.castSucc
      rw [prj_castSucc] at this
      exact (Category.assoc _ _ _).trans (this.trans (Category.assoc _ _ _).symm)
    · have := h (Fin.last _)
      rwa [prj_last] at this

/-- The lift does not depend on the chosen base. -/
lemma liftN_indep {b' : T ⟶ B} (n : ℕ) (x : Fin (n + 1) → (T ⟶ K.obj' s))
    (h : ∀ j, x j ≫ K.p s = b) (h' : ∀ j, x j ≫ K.p s = b') : liftN b n x h = liftN b' n x h' :=
  prjN_ext n fun j => by rw [liftN_prj, liftN_prj]

/-- Every point of the complement is the lift of its coordinates. -/
lemma eq_liftN (n : ℕ) (f : T ⟶ (K.smashPow n).obj' s) :
    f = liftN (f ≫ (K.smashPow n).p s) n (fun j => f ≫ K.prj s n j)
      (fun j => by rw [Category.assoc, prj_p]) :=
  prjN_ext n fun j => by rw [liftN_prj]

variable {r : SimplexCategory} (α : r ⟶ s)

lemma powMap_hom_succ (n : ℕ) : ((K.smashPow (n + 1)).map α).hom =
    smashMap ((K.smashPow n).map α) (K.map α) := rfl

/-- The smash-power operator on a complement point all of whose coordinates survive. -/
theorem powMap_survive : ∀ (n : ℕ) (x : T ⟶ (K.smashPow n).obj' s) (z : Fin (n + 1) → (T ⟶ K.obj' r))
    (hz : ∀ j, x ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom = z j ≫ coprod.inr),
    x ≫ coprod.inr ≫ ((K.smashPow n).map α).hom =
      liftN (x ≫ (K.smashPow n).p s) n z (fun j => by
        have := hz j =≫ splitStr (K.p r)
        simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p] at this
        exact this.symm) ≫ coprod.inr
  | 0, x, z, hz => (congrArg (x ≫ ·) (Category.id_comp _)).symm.trans (hz 0)
  | n + 1, x, z, hz => by
    rw [powMap_hom_succ]
    erw [inr_smashMap_pt]
    have ih := powMap_survive n (x ≫ pullback.fst _ _) (fun i => z i.castSucc) (fun i => by
      have := hz i.castSucc
      rw [prj_castSucc] at this
      exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Category.assoc _ _ _).symm).trans this))
    have hl := hz (Fin.last _)
    rw [prj_last] at hl
    refine (lift_smashQ_of_inr _ _ _ _ _ ((Category.assoc _ _ _).symm.trans ih) hl).trans ?_
    congr 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact (liftN_indep _ _ _ _).trans (pullback.lift_fst _ _ _).symm
    · rw [pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).symm

/-- The smash-power operator on a complement point with a collapsing coordinate. -/
theorem powMap_collapse : ∀ (n : ℕ) (x : T ⟶ (K.smashPow n).obj' s) (j : Fin (n + 1)) (c : T ⟶ B)
    (hc : x ≫ K.prj s n j ≫ coprod.inr ≫ (K.map α).hom = c ≫ coprod.inl),
    x ≫ coprod.inr ≫ ((K.smashPow n).map α).hom = c ≫ coprod.inl
  | 0, x, j, c, hc => by
    rw [Subsingleton.elim (α := Fin 1) j 0] at hc
    exact (congrArg (x ≫ ·) (Category.id_comp _)).symm.trans hc
  | n + 1, x, j, c, hc => by
    rw [powMap_hom_succ]
    erw [inr_smashMap_pt]
    induction j using Fin.lastCases with
    | last =>
      rw [prj_last] at hc
      exact lift_smashQ_of_right _ _ _ c hc
    | cast i =>
      rw [prj_castSucc] at hc
      have ih := powMap_collapse n (x ≫ pullback.fst _ _) i c
        ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Category.assoc _ _ _).symm).trans hc))
      exact lift_smashQ_of_left _ _ _ c ((Category.assoc _ _ _).symm.trans ih)

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B X : C}

/-- Maps are determined on points all of whose finitely many split coordinates are pure. -/
lemma split_extN : ∀ (n : ℕ) {T W : C} (c : Fin n → (T ⟶ B ⨿ X)) {u w : T ⟶ W},
    (∀ {P : C} (q : P ⟶ T), (∀ j, IsSplitPure (q ≫ c j)) → q ≫ u = q ≫ w) → u = w
  | 0, T, W, c, u, w, h => by
    simpa only [Category.id_comp] using h (𝟙 T) (fun j => j.elim0)
  | n + 1, T, W, c, u, w, h => by
    refine split_ext1 (c 0) fun q h₀ => split_extN n (fun j => q ≫ c j.succ) fun q' hq' => ?_
    have := h (q' ≫ q) (fun j => by
      induction j using Fin.cases with
      | zero => simpa only [Category.assoc] using h₀.comp q'
      | succ i => simpa only [Category.assoc] using hq' i)
    simpa only [Category.assoc] using this

end StableAdams.AlgebraicPermutativeCategories
