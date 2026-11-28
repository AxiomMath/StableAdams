module

public import StableAdams.Topology.Sheaves.Cohomology.AcyclicCoresolution
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.CoresolutionSourceNaturality

@[expose] public section

/-!
# Naturality of the acyclic-coresolution comparison in the coefficients

Let `F ⟶ R^•` and `F' ⟶ R'^•` be acyclic coresolutions
and `φ : R ⟶ R'` a chain map covering `ψ : F ⟶ F'`. Then `φ` induces maps of cosyzygies `zmap n : Zⁿ ⟶ Z'ⁿ` and of
the cosyzygy short exact sequences, and the identifications `cohEquivExtSucc : Hⁿ⁺¹(Hom(A, R^•)) ≃+ Extⁿ⁺¹(A, F)`
intertwine `φ ∘ -` on cocycles with `Ext.mk₀ ψ`-postcomposition: the comparison is natural in the coefficient sheaf.

* `zmapS`, `zmap`, `zmap_ι`, `π_zmap`, `sesMap`;
* `post`, `shiftOne_natural_coef`, `shiftOne_symm_natural_coef`, `cast_natural_coef`,
  `extShift_natural_coef`, `cocycMap`, `cohMap`, `cohSuccEquivExtOne_natural_coef`;
* **`cohEquivExtSucc_natural_coef`**.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace CoResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {R R' : CochainComplex C ℕ} {F F' : C}
  {η : F ⟶ R.X 0} {wη : η ≫ R.d 0 1 = 0} {η' : F' ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0}
  (φ : R ⟶ R') (ψ : F ⟶ F') (hψ : ψ ≫ η' = η ≫ φ.f 0)

include hψ in
/-- **The induced maps of cosyzygies**, with their compatibility with the inclusions. -/
def zmapS : (n : ℕ) → {g : Zs R η wη n ⟶ Zs R' η' wη' n // g ≫ ιs R' η' wη' n = ιs R η wη n ≫ φ.f n}
  | 0 => ⟨ψ, hψ⟩
  | n + 1 => ⟨cokernel.desc (ιs R η wη n) (φ.f n ≫ πs R' η' wη' n) (by
      rw [← Category.assoc, ← (zmapS n).2]
      exact (Category.assoc _ _ _).trans ((congrArg _ (cokernel.condition _)).trans comp_zero)), by
      apply (cancel_epi (cokernel.π (ιs R η wη n))).1
      calc _ = (cokernel.π (ιs R η wη n) ≫ cokernel.desc (ιs R η wη n) (φ.f n ≫ πs R' η' wη' n) _) ≫
            ιs R' η' wη' (n + 1) := (Category.assoc _ _ _).symm
        _ = (φ.f n ≫ πs R' η' wη' n) ≫ ιs R' η' wη' (n + 1) := by rw [cokernel.π_desc]
        _ = φ.f n ≫ R'.d n (n + 1) := by rw [Category.assoc, π_ι]
        _ = R.d n (n + 1) ≫ φ.f (n + 1) := φ.comm _ _
        _ = (πs R η wη n ≫ ιs R η wη (n + 1)) ≫ φ.f (n + 1) := by rw [π_ι]
        _ = _ := Category.assoc _ _ _⟩

/-- The induced map `Zⁿ ⟶ Z'ⁿ`. -/
abbrev zmap (n : ℕ) : Zs R η wη n ⟶ Zs R' η' wη' n := (zmapS φ ψ hψ n).1

lemma zmap_ι (n : ℕ) : zmap φ ψ hψ n ≫ ιs R' η' wη' n = ιs R η wη n ≫ φ.f n := (zmapS φ ψ hψ n).2

lemma π_zmap (n : ℕ) : πs R η wη n ≫ zmap φ ψ hψ (n + 1) = φ.f n ≫ πs R' η' wη' n := cokernel.π_desc _ _ _

/-- The induced map of cosyzygy short exact sequences. -/
def sesMap (n : ℕ) : ses R η wη n ⟶ ses R' η' wη' n where
  τ₁ := zmap φ ψ hψ n
  τ₂ := φ.f n
  τ₃ := zmap φ ψ hψ (n + 1)
  comm₁₂ := zmap_ι φ ψ hψ n
  comm₂₃ := (π_zmap φ ψ hψ n).symm

variable [HasExt.{w} C] (A : C)

/-- Postcomposition with a morphism on `Ext`. -/
abbrev post {Y Y' : C} (g : Y ⟶ Y') {n : ℕ} (y : Ext A Y n) : Ext A Y' n := y.comp (Ext.mk₀ g) (add_zero n)

variable (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hacyc : ∀ p q, ∀ x : Ext A (R.X p) (q + 1), x = 0)
  (hη' : Mono η') (hex₀' : (ShortComplex.mk η' (R'.d 0 1) wη').Exact)
  (hex' : ∀ n, (ShortComplex.mk (R'.d n (n + 1)) (R'.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hacyc' : ∀ p q, ∀ x : Ext A (R'.X p) (q + 1), x = 0)

include hacyc hacyc' in
lemma shiftOne_natural_coef (k q : ℕ) (y : Ext A (Zs R η wη (k + 1)) (q + 1)) :
    shiftOne A hη' hex₀' hex' hacyc' k q (post A (zmap φ ψ hψ (k + 1)) y) =
      post A (zmap φ ψ hψ k) (shiftOne A hη hex₀ hex hacyc k q y) := by
  change (y.comp (Ext.mk₀ (zmap φ ψ hψ (k + 1))) (add_zero _)).comp
      (ses_shortExact hη' hex₀' hex' k).extClass (show q + 1 + 1 = q + 2 by omega) =
    (y.comp (ses_shortExact hη hex₀ hex k).extClass (show q + 1 + 1 = q + 2 by omega)).comp
      (Ext.mk₀ (zmap φ ψ hψ k)) (add_zero _)
  rw [Ext.comp_assoc y _ _ (add_zero _) (zero_add 1) (by omega),
    Ext.comp_assoc y _ _ (show q + 1 + 1 = q + 2 by omega) (add_zero 1) (by omega)]
  congr 1
  exact ((ses_shortExact hη hex₀ hex k).extClass_naturality (ses_shortExact hη' hex₀' hex' k)
    (sesMap φ ψ hψ k)).symm

include hacyc hacyc' in
lemma shiftOne_symm_natural_coef (k q : ℕ) (y : Ext A (Zs R η wη k) (q + 2)) :
    (shiftOne A hη' hex₀' hex' hacyc' k q).symm (post A (zmap φ ψ hψ k) y) =
      post A (zmap φ ψ hψ (k + 1)) ((shiftOne A hη hex₀ hex hacyc k q).symm y) := by
  apply (shiftOne A hη' hex₀' hex' hacyc' k q).injective
  rw [AddEquiv.apply_symm_apply, shiftOne_natural_coef φ ψ hψ A hη hex₀ hex hacyc hη' hex₀' hex' hacyc',
    AddEquiv.apply_symm_apply]

/-- Transport along an equality of cosyzygy indices commutes with postcomposition. -/
lemma cast_natural_coef {m n : ℕ} (h : m = n) (y : Ext A (Zs R η wη m) 1)
    (E : Ext A (Zs R η wη m) 1 ≃+ Ext A (Zs R η wη n) 1) (E' : Ext A (Zs R' η' wη' m) 1 ≃+ Ext A (Zs R' η' wη' n) 1)
    (hE : HEq E (AddEquiv.refl (Ext A (Zs R η wη m) 1))) (hE' : HEq E' (AddEquiv.refl (Ext A (Zs R' η' wη' m) 1))) :
    E' (post A (zmap φ ψ hψ m) y) = post A (zmap φ ψ hψ n) (E y) := by
  subst h; cases hE; cases hE'; rfl

include hacyc hacyc' in
lemma extShift_natural_coef : ∀ (n k : ℕ) (y : Ext A (Zs R η wη k) (n + 1)),
    extShift A hη' hex₀' hex' hacyc' n k (post A (zmap φ ψ hψ k) y) =
      post A (zmap φ ψ hψ (k + n)) (extShift A hη hex₀ hex hacyc n k y)
  | 0, _, _ => rfl
  | n + 1, k, y => by
    change (_ : _ ≃+ _) ((extShift A hη' hex₀' hex' hacyc' n (k + 1))
        ((shiftOne A hη' hex₀' hex' hacyc' k n).symm (post A (zmap φ ψ hψ k) y))) =
      post A (zmap φ ψ hψ (k + (n + 1)))
        ((_ : _ ≃+ _) ((extShift A hη hex₀ hex hacyc n (k + 1)) ((shiftOne A hη hex₀ hex hacyc k n).symm y)))
    rw [shiftOne_symm_natural_coef φ ψ hψ A hη hex₀ hex hacyc hη' hex₀' hex' hacyc', extShift_natural_coef n (k + 1)]
    exact cast_natural_coef φ ψ hψ A (m := k + 1 + n) (n := k + (n + 1)) (by omega) _ _ _
      (by simp; exact refl_heq (by omega)) (by simp; exact refl_heq (by omega))

/-- Postcomposition with `φ` on cocycles. -/
def cocycMap (m : ℕ) : cocyc R A m →+ cocyc R' A m where
  toFun a := ⟨a.1 ≫ φ.f m, by
    change (a.1 ≫ φ.f m) ≫ R'.d m (m + 1) = 0
    rw [Category.assoc, φ.comm, ← Category.assoc]
    have : a.1 ≫ R.d m (m + 1) = 0 := a.2
    rw [this, zero_comp]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- **The induced map on the cohomology of `Hom(A, -)`.** -/
def cohMap : (n : ℕ) → cohH R A n →+ cohH R' A n
  | 0 => cocycMap φ A 0
  | n + 1 => QuotientAddGroup.map _ _ (cocycMap φ A (n + 1)) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b ≫ φ.f n, ?_⟩
      change (b ≫ φ.f n) ≫ R'.d n (n + 1) = a ≫ φ.f (n + 1)
      rw [Category.assoc, φ.comm, ← Category.assoc]
      exact congrArg (· ≫ φ.f (n + 1)) hb)

include hacyc hacyc' in
lemma cohSuccEquivExtOne_natural_coef (n : ℕ) (x : cohH R A (n + 1)) :
    cohSuccEquivExtOne A hη' hex₀' hex' hacyc' n (cohMap φ A (n + 1) x) =
      post A (zmap φ ψ hψ n) (cohSuccEquivExtOne A hη hex₀ hex hacyc n x) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    let ψa := (cocycEquiv A hη hex₀ hex (n + 1)).symm a
    have hψa : ψa ≫ ιs R η wη (n + 1) = a.1 :=
      (cocycEquiv_apply A hη hex₀ hex (n + 1) ψa).symm.trans (congrArg Subtype.val (AddEquiv.apply_symm_apply _ a))
    have hψ' : (cocycEquiv A hη' hex₀' hex' (n + 1)).symm (cocycMap φ A (n + 1) a) = ψa ≫ zmap φ ψ hψ (n + 1) := by
      apply (cocycEquiv A hη' hex₀' hex' (n + 1)).injective
      rw [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [cocycEquiv_apply, Category.assoc, zmap_ι, ← Category.assoc, hψa]
      rfl
    change δ₀ A hη' hex₀' hex' n ((cocycEquiv A hη' hex₀' hex' (n + 1)).symm (cocycMap φ A (n + 1) a)) =
      post A (zmap φ ψ hψ n) (δ₀ A hη hex₀ hex n ψa)
    rw [hψ']
    change (Ext.mk₀ (ψa ≫ zmap φ ψ hψ (n + 1))).comp (ses_shortExact hη' hex₀' hex' n).extClass
        (show 0 + 1 = 1 by omega) =
      ((Ext.mk₀ ψa).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega)).comp
        (Ext.mk₀ (zmap φ ψ hψ n)) (add_zero _)
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc (Ext.mk₀ ψa) _ _ (show 0 + 1 = 1 by omega) (add_zero _) (by omega)]
    congr 1
    exact ((ses_shortExact hη hex₀ hex n).extClass_naturality (ses_shortExact hη' hex₀' hex' n)
      (sesMap φ ψ hψ n)).symm

include hψ hacyc hacyc' in
/-- **Naturality of `cohEquivExtSucc` in the coefficients.** -/
theorem cohEquivExtSucc_natural_coef (n : ℕ) (x : cohH R A (n + 1)) :
    cohEquivExtSucc A hη' hex₀' hex' hacyc' n (cohMap φ A (n + 1) x) =
      post A ψ (cohEquivExtSucc A hη hex₀ hex hacyc n x) := by
  change (extShift A hη' hex₀' hex' hacyc' n 0).symm ((_ : _ ≃+ _) (cohSuccEquivExtOne A hη' hex₀' hex' hacyc' n
      (cohMap φ A (n + 1) x))) =
    post A (zmap φ ψ hψ 0) ((extShift A hη hex₀ hex hacyc n 0).symm
      ((_ : _ ≃+ _) (cohSuccEquivExtOne A hη hex₀ hex hacyc n x)))
  apply (extShift A hη' hex₀' hex' hacyc' n 0).injective
  rw [AddEquiv.apply_symm_apply, extShift_natural_coef φ ψ hψ A hη hex₀ hex hacyc hη' hex₀' hex' hacyc',
    AddEquiv.apply_symm_apply, cohSuccEquivExtOne_natural_coef φ ψ hψ A hη hex₀ hex hacyc hη' hex₀' hex' hacyc']
  refine cast_natural_coef φ ψ hψ A (m := n) (n := 0 + n) (by omega) _ _ _ ?_ ?_
  · simp
  · simp

end CoResolution

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
