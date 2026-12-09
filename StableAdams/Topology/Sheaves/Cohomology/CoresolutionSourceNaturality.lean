module

public import StableAdams.Topology.Sheaves.Cohomology.AcyclicCoresolution
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Naturality of the acyclic-coresolution comparison in the first variable

For `g : A' ⟶ A`, the identifications
`cohEquivExtSucc : Hⁿ⁺¹(Hom(A, R^•)) ≃+ Extⁿ⁺¹(A, F)` intertwine precomposition with `g` on cocycles and
`Ext.mk₀ g`-precomposition on `Ext`; likewise in degree zero.

* `cocycPre`, `cohPre`: precomposition on cocycles and cohomology;
* `shiftOne_natural`, `shiftOne_symm_natural`, `extShift_natural`, `cohSuccEquivExtOne_natural`;
* **`cohEquivExtSucc_natural`**, **`cohEquivExtZero_natural`**.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace CoResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {R : CochainComplex C ℕ} {F : C} {η : F ⟶ R.X 0}
  {wη : η ≫ R.d 0 1 = 0} {A A' : C} (g : A' ⟶ A)

/-- Precomposition on cocycles. -/
def cocycPre (m : ℕ) : cocyc R A m →+ cocyc R A' m where
  toFun φ := ⟨g ≫ φ.1, by
    change (g ≫ φ.1) ≫ R.d m (m + 1) = 0
    rw [Category.assoc]
    have : φ.1 ≫ R.d m (m + 1) = 0 := φ.2
    rw [this, comp_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

variable (R)

/-- **Precomposition on the cohomology of `Hom(-, R^•)`.** -/
def cohPre : (n : ℕ) → cohH R A n →+ cohH R A' n
  | 0 => cocycPre g 0
  | n + 1 => QuotientAddGroup.map _ _ (cocycPre g (n + 1)) (by
      rintro ⟨φ, hφ⟩ ⟨b, hb⟩
      refine ⟨g ≫ b, ?_⟩
      change (g ≫ b) ≫ R.d n (n + 1) = g ≫ φ
      rw [Category.assoc]
      exact congrArg _ hb)

variable {R} [HasExt.{w} C] (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0) (hacyc' : ∀ p q, ∀ x : Ext A' (R.X p) (q + 1), x = 0)

/-- Precomposition by `g` on `Ext`. -/
abbrev pre {Y : C} {n : ℕ} (y : Ext A Y n) : Ext A' Y n := (Ext.mk₀ g).comp y (zero_add n)

lemma pre_comp {Y Z : C} {a b c : ℕ} (y : Ext A Y a) (z : Ext Y Z b) (h : a + b = c) :
    pre g (y.comp z h) = (pre g y).comp z h := by
  rw [pre, pre, Ext.comp_assoc (Ext.mk₀ g) y z (zero_add a) h (by omega)]

include hacyc hacyc' in
lemma shiftOne_natural (k q : ℕ) (y : Ext A (Zs R η wη (k + 1)) (q + 1)) :
    shiftOne A' hη hex₀ hex hacyc' k q (pre g y) = pre g (shiftOne A hη hex₀ hex hacyc k q y) :=
  (pre_comp g y (ses_shortExact hη hex₀ hex k).extClass (show q + 1 + 1 = q + 2 by omega)).symm

include hacyc hacyc' in
lemma shiftOne_symm_natural (k q : ℕ) (y : Ext A (Zs R η wη k) (q + 2)) :
    (shiftOne A' hη hex₀ hex hacyc' k q).symm (pre g y) = pre g ((shiftOne A hη hex₀ hex hacyc k q).symm y) := by
  apply (shiftOne A' hη hex₀ hex hacyc' k q).injective
  rw [AddEquiv.apply_symm_apply, shiftOne_natural g hη hex₀ hex hacyc hacyc', AddEquiv.apply_symm_apply]

/-- Transport along an equality of cosyzygy indices commutes with precomposition. -/
lemma cast_natural {m n : ℕ} (h : m = n) (y : Ext A (Zs R η wη m) 1)
    (E : Ext A' (Zs R η wη m) 1 ≃+ Ext A' (Zs R η wη n) 1) (E' : Ext A (Zs R η wη m) 1 ≃+ Ext A (Zs R η wη n) 1)
    (hE : HEq E (AddEquiv.refl (Ext A' (Zs R η wη m) 1))) (hE' : HEq E' (AddEquiv.refl (Ext A (Zs R η wη m) 1))) :
    E (pre g y) = pre g (E' y) := by
  subst h; cases hE; cases hE'; rfl

lemma refl_heq {B : C} {m n : ℕ} (h : m = n) :
    HEq (AddEquiv.refl (Ext B (Zs R η wη m) 1)) (AddEquiv.refl (Ext B (Zs R η wη n) 1)) := by
  subst h; rfl

include hacyc hacyc' in
lemma extShift_natural : ∀ (n k : ℕ) (y : Ext A (Zs R η wη k) (n + 1)),
    extShift A' hη hex₀ hex hacyc' n k (pre g y) = pre g (extShift A hη hex₀ hex hacyc n k y)
  | 0, _, _ => rfl
  | n + 1, k, y => by
    change (_ : _ ≃+ _) ((extShift A' hη hex₀ hex hacyc' n (k + 1))
        ((shiftOne A' hη hex₀ hex hacyc' k n).symm (pre g y))) =
      pre g ((_ : _ ≃+ _) ((extShift A hη hex₀ hex hacyc n (k + 1)) ((shiftOne A hη hex₀ hex hacyc k n).symm y)))
    rw [shiftOne_symm_natural g hη hex₀ hex hacyc hacyc', extShift_natural n (k + 1)]
    exact cast_natural g (m := k + 1 + n) (n := k + (n + 1)) (by omega) _ _ _
      (by simp; exact refl_heq (by omega)) (by simp; exact refl_heq (by omega))

include hacyc hacyc' in
lemma cohSuccEquivExtOne_natural (n : ℕ) (x : cohH R A (n + 1)) :
    cohSuccEquivExtOne A' hη hex₀ hex hacyc' n (cohPre R g (n + 1) x) =
      pre g (cohSuccEquivExtOne A hη hex₀ hex hacyc n x) := by
  induction x using QuotientAddGroup.induction_on with
  | H φ =>
    let ψ := (cocycEquiv A hη hex₀ hex (n + 1)).symm φ
    have hψ : ψ ≫ ιs R η wη (n + 1) = φ.1 := by
      have := cocycEquiv_apply A hη hex₀ hex (n + 1) ψ
      rw [AddEquiv.apply_symm_apply] at this
      exact this.symm
    have hψ' : (cocycEquiv A' hη hex₀ hex (n + 1)).symm (cocycPre g (n + 1) φ) = g ≫ ψ := by
      apply (cocycEquiv A' hη hex₀ hex (n + 1)).injective
      rw [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [cocycEquiv_apply, Category.assoc, hψ]
      rfl
    change δ₀ A' hη hex₀ hex n ((cocycEquiv A' hη hex₀ hex (n + 1)).symm (cocycPre g (n + 1) φ)) =
      pre g (δ₀ A hη hex₀ hex n ψ)
    rw [hψ']
    change (Ext.mk₀ (g ≫ ψ)).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega) =
      pre g ((Ext.mk₀ ψ).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega))
    rw [pre_comp, pre, Ext.mk₀_comp_mk₀]

include hacyc hacyc' in
/-- **Naturality of `cohEquivExtSucc` in the first variable.** -/
theorem cohEquivExtSucc_natural (n : ℕ) (x : cohH R A (n + 1)) :
    cohEquivExtSucc A' hη hex₀ hex hacyc' n (cohPre R g (n + 1) x) =
      pre g (cohEquivExtSucc A hη hex₀ hex hacyc n x) := by
  change (extShift A' hη hex₀ hex hacyc' n 0).symm ((_ : _ ≃+ _) (cohSuccEquivExtOne A' hη hex₀ hex hacyc' n
      (cohPre R g (n + 1) x))) =
    pre g ((extShift A hη hex₀ hex hacyc n 0).symm ((_ : _ ≃+ _) (cohSuccEquivExtOne A hη hex₀ hex hacyc n x)))
  apply (extShift A' hη hex₀ hex hacyc' n 0).injective
  rw [AddEquiv.apply_symm_apply, extShift_natural g hη hex₀ hex hacyc hacyc', AddEquiv.apply_symm_apply,
    cohSuccEquivExtOne_natural g hη hex₀ hex hacyc hacyc']
  exact cast_natural g (m := n) (n := 0 + n) (by omega) _ _ _ (by simp) (by simp)

/-- **Naturality in degree zero.** -/
theorem cohEquivExtZero_natural (x : cohH R A 0) :
    cohEquivExtZero A' hη hex₀ hex (cohPre R g 0 x) = pre g (cohEquivExtZero A hη hex₀ hex x) := by
  let ψ := (cocycEquiv A hη hex₀ hex 0).symm x
  have hψ' : (cocycEquiv A' hη hex₀ hex 0).symm (cocycPre g 0 x) = g ≫ ψ := by
    apply (cocycEquiv A' hη hex₀ hex 0).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    have hx : ψ ≫ ιs R η wη 0 = x.1 :=
      (cocycEquiv_apply A hη hex₀ hex 0 ψ).symm.trans (congrArg Subtype.val (AddEquiv.apply_symm_apply _ x))
    rw [cocycEquiv_apply, Category.assoc, hx]
    rfl
  change Ext.addEquiv₀.symm ((cocycEquiv A' hη hex₀ hex 0).symm (cocycPre g 0 x)) =
    pre g (Ext.addEquiv₀.symm ψ)
  rw [hψ']
  change Ext.mk₀ (g ≫ ψ) = (Ext.mk₀ g).comp (Ext.mk₀ ψ) _
  rw [Ext.mk₀_comp_mk₀]

end CoResolution

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
