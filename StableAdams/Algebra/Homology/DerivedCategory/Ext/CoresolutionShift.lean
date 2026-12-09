/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Algebra.Homology.DerivedCategory.Ext.CoresolutionExactFunctor
public import StableAdams.Topology.Sheaves.Cohomology.CoresolutionCoefficientNaturality
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.Cohomology.CoresolutionSourceNaturality

@[expose] public section

/-!
# Naturality of the coresolution comparison under exact functors, with a shift of one degree

The setting of `StableAdams/Algebra/Homology/DerivedCategory/Ext/CoresolutionExactFunctor.lean`, except that the maps raise the degree by one:

* `φₙ : G(Rⁿ) ⟶ R'ⁿ⁺¹` commute with the differentials;
* `ψ : G F ⟶ Z'¹` covers them (`Z'¹ = coker(F' ⟶ R'⁰)`, the first cosyzygy of `R'`).

**`cohEquivExtSucc_natural_exact_shift`**: for `x ∈ H^{n+1}(Hom(A, R^•))`,
`cohEquivExtSucc' (n + 1) (cohMapGS x) = (α^* (G (cohEquivExtSucc n x)) ∘ ψ) ∘ e`.
Here `cohMapGS` sends a cocycle `a : A ⟶ R^{n+1}` to `α ≫ G a ≫ φ_{n+1} : A' ⟶ R'^{n+2}`, and
`e ∈ Ext¹(Z'¹, F')` is the class of `0 ⟶ F' ⟶ R'⁰ ⟶ Z'¹ ⟶ 0`.

For a map `σ : X ⟶ Y`, with `R` the shifted pushed resolution `(σ_* I^•)^{•+1}` of `Z¹ = ker(σ_* I¹ ⟶ σ_* I²)` on
`Y` and `R' = I^•` on `X`, this is the comparison of the Leray shift (`genShiftEquiv`) with pullback
along `σ`.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Abelian StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.SheafComparison.CoResolution

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {R : CochainComplex C ℕ} {R' : CochainComplex D ℕ} {F : C} {F' : D}
  {η : F ⟶ R.X 0} {wη : η ≫ R.d 0 1 = 0} {η' : F' ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0}
  (φ : ∀ n, G.obj (R.X n) ⟶ R'.X (n + 1))
  (hφ : ∀ n, G.map (R.d n (n + 1)) ≫ φ (n + 1) = φ n ≫ R'.d (n + 1) (n + 2))
  (ψ : G.obj F ⟶ Zs R' η' wη' 1) (hψ : ψ ≫ ιs R' η' wη' 1 = G.map η ≫ φ 0)
  (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

include hφ hψ hη hex₀ hex in
/-- **The induced maps of cosyzygies** `G(Zⁿ) ⟶ Z'ⁿ⁺¹`. -/
def zmapSS : (n : ℕ) →
    {g : G.obj (Zs R η wη n) ⟶ Zs R' η' wη' (n + 1) //
      g ≫ ιs R' η' wη' (n + 1) = G.map (ιs R η wη n) ≫ φ n}
  | 0 => ⟨ψ, hψ⟩
  | n + 1 =>
    let hS := (ses_shortExact hη hex₀ hex n).map_of_exact G
    have hcol := hS.gIsCokernel
    let l := CokernelCofork.IsColimit.desc' hcol (φ n ≫ πs R' η' wη' (n + 1)) (by
      change G.map (ιs R η wη n) ≫ φ n ≫ πs R' η' wη' (n + 1) = 0
      rw [← Category.assoc, ← (zmapSS n).2, Category.assoc]
      rw [show ιs R' η' wη' (n + 1) ≫ πs R' η' wη' (n + 1) = 0 from cokernel.condition _, comp_zero])
    ⟨l.1, by
      have : Epi (G.map (πs R η wη n)) := hS.epi_g
      apply (cancel_epi (G.map (πs R η wη n))).1
      have hl : G.map (πs R η wη n) ≫ l.1 = φ n ≫ πs R' η' wη' (n + 1) := l.2
      calc G.map (πs R η wη n) ≫ l.1 ≫ ιs R' η' wη' (n + 1 + 1)
          = (G.map (πs R η wη n) ≫ l.1) ≫ ιs R' η' wη' (n + 1 + 1) := (Category.assoc _ _ _).symm
        _ = φ n ≫ R'.d (n + 1) (n + 2) := by rw [hl, Category.assoc, π_ι]
        _ = G.map (R.d n (n + 1)) ≫ φ (n + 1) := (hφ n).symm
        _ = G.map (πs R η wη n) ≫ G.map (ιs R η wη (n + 1)) ≫ φ (n + 1) := by
          rw [← π_ι R η wη n, G.map_comp, Category.assoc]⟩

/-- The induced map `G(Zⁿ) ⟶ Z'ⁿ⁺¹`. -/
abbrev zmapS' (n : ℕ) : G.obj (Zs R η wη n) ⟶ Zs R' η' wη' (n + 1) := (zmapSS G φ hφ ψ hψ hη hex₀ hex n).1

lemma zmapS'_ι (n : ℕ) :
    zmapS' G φ hφ ψ hψ hη hex₀ hex n ≫ ιs R' η' wη' (n + 1) = G.map (ιs R η wη n) ≫ φ n :=
  (zmapSS G φ hφ ψ hψ hη hex₀ hex n).2

lemma π_zmapS' (n : ℕ) :
    G.map (πs R η wη n) ≫ zmapS' G φ hφ ψ hψ hη hex₀ hex (n + 1) = φ n ≫ πs R' η' wη' (n + 1) :=
  (CokernelCofork.IsColimit.desc' ((ses_shortExact hη hex₀ hex n).map_of_exact G).gIsCokernel
    (φ n ≫ πs R' η' wη' (n + 1)) _).2

/-- The induced map from the image of the cosyzygy sequence to the next one. -/
def sesMapS' (n : ℕ) : (ses R η wη n).map G ⟶ ses R' η' wη' (n + 1) where
  τ₁ := zmapS' G φ hφ ψ hψ hη hex₀ hex n
  τ₂ := φ n
  τ₃ := zmapS' G φ hφ ψ hψ hη hex₀ hex (n + 1)
  comm₁₂ := zmapS'_ι G φ hφ ψ hψ hη hex₀ hex n
  comm₂₃ := (π_zmapS' G φ hφ ψ hψ hη hex₀ hex n).symm

variable [HasExt.{w} C] [HasExt.{w'} D] (A : C) (A' : D) (α : A' ⟶ G.obj A)
  (hacyc : ∀ p q, ∀ x : Ext.{w} A (R.X p) (q + 1), x = 0)
  (hη' : Mono η') (hex₀' : (ShortComplex.mk η' (R'.d 0 1) wη').Exact)
  (hex' : ∀ n, (ShortComplex.mk (R'.d n (n + 1)) (R'.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hacyc' : ∀ p q, ∀ x : Ext.{w'} A' (R'.X p) (q + 1), x = 0)

include hacyc hacyc' in
lemma shiftOne_natural_shift (k q : ℕ) (y : Ext.{w} A (Zs R η wη (k + 1)) (q + 1)) :
    shiftOne A' hη' hex₀' hex' hacyc' (k + 1) q
        (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex (k + 1)) (tr G A A' α y)) =
      post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex k) (tr G A A' α (shiftOne A hη hex₀ hex hacyc k q y)) := by
  change ((tr G A A' α y).comp (Ext.mk₀ (zmapS' G φ hφ ψ hψ hη hex₀ hex (k + 1))) (add_zero _)).comp
      (ses_shortExact hη' hex₀' hex' (k + 1)).extClass (show q + 1 + 1 = q + 2 by omega) =
    (tr G A A' α (y.comp (ses_shortExact hη hex₀ hex k).extClass (show q + 1 + 1 = q + 2 by omega))).comp
      (Ext.mk₀ (zmapS' G φ hφ ψ hψ hη hex₀ hex k)) (add_zero _)
  rw [tr_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc (tr G A A' α y) _ _ (add_zero _) (zero_add 1) (by omega),
    Ext.comp_assoc (tr G A A' α y) _ _ (show q + 1 + 1 = q + 2 by omega) (add_zero 1) (by omega)]
  congr 1
  exact (((ses_shortExact hη hex₀ hex k).map_of_exact G).extClass_naturality
    (ses_shortExact hη' hex₀' hex' (k + 1)) (sesMapS' G φ hφ ψ hψ hη hex₀ hex k)).symm

include hacyc hacyc' in
lemma shiftOne_symm_natural_shift (k q : ℕ) (y : Ext.{w} A (Zs R η wη k) (q + 2)) :
    (shiftOne A' hη' hex₀' hex' hacyc' (k + 1) q).symm
        (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex k) (tr G A A' α y)) =
      post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex (k + 1))
        (tr G A A' α ((shiftOne A hη hex₀ hex hacyc k q).symm y)) := by
  apply (shiftOne A' hη' hex₀' hex' hacyc' (k + 1) q).injective
  rw [AddEquiv.apply_symm_apply,
    shiftOne_natural_shift G φ hφ ψ hψ hη hex₀ hex A A' α hacyc hη' hex₀' hex' hacyc', AddEquiv.apply_symm_apply]

/-- Transport along equalities of cosyzygy indices commutes with `post ∘ tr`. -/
lemma cast_natural_shift {i j a : ℕ} (h : i = j) (y : Ext.{w} A (Zs R η wη i) 1)
    (E₀ : Ext.{w} A (Zs R η wη i) 1 ≃+ Ext.{w} A (Zs R η wη j) 1)
    (hE₀ : HEq E₀ (AddEquiv.refl (Ext.{w} A (Zs R η wη i) 1)))
    (E₁ : Ext.{w'} A' (Zs R' η' wη' (i + 1)) 1 ≃+ Ext.{w'} A' (Zs R' η' wη' a) 1)
    (E₂ : Ext.{w'} A' (Zs R' η' wη' (j + 1)) 1 ≃+ Ext.{w'} A' (Zs R' η' wη' a) 1)
    (hE : HEq E₁ E₂) :
    E₁ (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex i) (tr G A A' α y)) =
      E₂ (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex j) (tr G A A' α (E₀ y))) := by
  subst h; cases hE₀; cases hE; rfl

/-- The transport `Ext¹(B, Z'ᵃ) ≃+ Ext¹(B, Z'ᵇ)` along `a = b`. -/
def castZ (B : D) {a b : ℕ} (h : a = b) :
    Ext.{w'} B (Zs R' η' wη' a) 1 ≃+ Ext.{w'} B (Zs R' η' wη' b) 1 := by
  subst h; exact AddEquiv.refl _

omit [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [HasExt.{w} C] in
lemma castZ_heq (B : D) {a b : ℕ} (h : a = b) :
    HEq (castZ (R' := R') (η' := η') (wη' := wη') B h) (AddEquiv.refl (Ext.{w'} B (Zs R' η' wη' a) 1)) := by
  subst h; rfl

omit [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [HasExt.{w} C] in
lemma heq_of_heq_refl {B : D} {a b c : ℕ} (h₁ : a = c) (h₂ : b = c)
    (E₁ : Ext.{w'} B (Zs R' η' wη' a) 1 ≃+ Ext.{w'} B (Zs R' η' wη' c) 1)
    (E₂ : Ext.{w'} B (Zs R' η' wη' b) 1 ≃+ Ext.{w'} B (Zs R' η' wη' c) 1)
    (hE₁ : HEq E₁ (AddEquiv.refl (Ext.{w'} B (Zs R' η' wη' a) 1)))
    (hE₂ : HEq E₂ (AddEquiv.refl (Ext.{w'} B (Zs R' η' wη' b) 1))) : HEq E₁ E₂ := by
  subst h₁; subst h₂; cases hE₁; cases hE₂; rfl

omit [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] [HasExt.{w} C] in
lemma trans_heq_refl {B : D} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (E₁ : Ext.{w'} B (Zs R' η' wη' a) 1 ≃+ Ext.{w'} B (Zs R' η' wη' b) 1)
    (E₂ : Ext.{w'} B (Zs R' η' wη' b) 1 ≃+ Ext.{w'} B (Zs R' η' wη' c) 1)
    (hE₁ : HEq E₁ (AddEquiv.refl (Ext.{w'} B (Zs R' η' wη' a) 1)))
    (hE₂ : HEq E₂ (AddEquiv.refl (Ext.{w'} B (Zs R' η' wη' b) 1))) :
    HEq (E₁.trans E₂) (AddEquiv.refl (Ext.{w'} B (Zs R' η' wη' a) 1)) := by
  subst h₁; subst h₂; cases hE₁; cases hE₂; rfl

include hacyc hacyc' in
lemma extShift_natural_shift : ∀ (n k : ℕ) (y : Ext.{w} A (Zs R η wη k) (n + 1))
    (E : Ext.{w'} A' (Zs R' η' wη' (k + n + 1)) 1 ≃+ Ext.{w'} A' (Zs R' η' wη' (k + 1 + n)) 1),
    HEq E (AddEquiv.refl (Ext.{w'} A' (Zs R' η' wη' (k + n + 1)) 1)) →
    extShift A' hη' hex₀' hex' hacyc' n (k + 1) (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex k) (tr G A A' α y)) =
      E (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex (k + n)) (tr G A A' α (extShift A hη hex₀ hex hacyc n k y)))
  | 0, k, y, E, hE => by
    cases hE
    rfl
  | n + 1, k, y, E, hE => by
    change (_ : _ ≃+ _) ((extShift A' hη' hex₀' hex' hacyc' n (k + 1 + 1))
        ((shiftOne A' hη' hex₀' hex' hacyc' (k + 1) n).symm
          (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex k) (tr G A A' α y)))) =
      E (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex (k + (n + 1))) (tr G A A' α
        ((_ : _ ≃+ _) ((extShift A hη hex₀ hex hacyc n (k + 1)) ((shiftOne A hη hex₀ hex hacyc k n).symm y)))))
    rw [shiftOne_symm_natural_shift G φ hφ ψ hψ hη hex₀ hex A A' α hacyc hη' hex₀' hex' hacyc',
      extShift_natural_shift n (k + 1) _ (castZ A' (show k + 1 + n + 1 = k + 1 + 1 + n by omega))
        (castZ_heq A' _)]
    rw [← AddEquiv.trans_apply]
    refine cast_natural_shift G φ hφ ψ hψ hη hex₀ hex A A' α (i := k + 1 + n) (j := k + (n + 1)) (by omega) _ _
      (by simp; exact refl_heq (by omega)) _ _ ?_
    refine heq_of_heq_refl (show k + 1 + n + 1 = k + 1 + (n + 1) by omega)
      (show k + (n + 1) + 1 = k + 1 + (n + 1) by omega) _ _ ?_ hE
    refine trans_heq_refl (show k + 1 + n + 1 = k + 1 + 1 + n by omega)
      (show k + 1 + 1 + n = k + 1 + (n + 1) by omega) _ _ (castZ_heq A' _) ?_
    simp; exact refl_heq (by omega)

/-- Cocycles: `a ↦ α ≫ G a ≫ φₘ`, raising the degree by one. -/
def cocycMapGS (m : ℕ) : cocyc R A m →+ cocyc R' A' (m + 1) where
  toFun a := ⟨α ≫ G.map a.1 ≫ φ m, by
    change (α ≫ G.map a.1 ≫ φ m) ≫ R'.d (m + 1) (m + 1 + 1) = 0
    have ha : a.1 ≫ R.d m (m + 1) = 0 := a.2
    rw [Category.assoc, Category.assoc, ← hφ, ← Category.assoc (G.map a.1), ← G.map_comp, ha, G.map_zero,
      zero_comp, comp_zero]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- **The induced map on cohomology**, raising the degree by one. -/
def cohMapGS (n : ℕ) : cohH R A (n + 1) →+ cohH R' A' (n + 2) :=
  QuotientAddGroup.map _ _ (cocycMapGS G φ hφ A A' α (n + 1)) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨α ≫ G.map b ≫ φ n, ?_⟩
    change (α ≫ G.map b ≫ φ n) ≫ R'.d (n + 1) (n + 1 + 1) = α ≫ G.map a ≫ φ (n + 1)
    change b ≫ R.d n (n + 1) = a at hb
    rw [Category.assoc, Category.assoc, ← hφ, ← Category.assoc (G.map b), ← G.map_comp, hb])

include hacyc hacyc' in
lemma cohSuccEquivExtOne_natural_shift (n : ℕ) (x : cohH R A (n + 1)) :
    cohSuccEquivExtOne A' hη' hex₀' hex' hacyc' (n + 1) (cohMapGS G φ hφ A A' α n x) =
      post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex n) (tr G A A' α (cohSuccEquivExtOne A hη hex₀ hex hacyc n x)) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    let ψa := (cocycEquiv A hη hex₀ hex (n + 1)).symm a
    have hψa : ψa ≫ ιs R η wη (n + 1) = a.1 :=
      (cocycEquiv_apply A hη hex₀ hex (n + 1) ψa).symm.trans (congrArg Subtype.val (AddEquiv.apply_symm_apply _ a))
    have hψ' : (cocycEquiv A' hη' hex₀' hex' (n + 1 + 1)).symm (cocycMapGS G φ hφ A A' α (n + 1) a) =
        α ≫ G.map ψa ≫ zmapS' G φ hφ ψ hψ hη hex₀ hex (n + 1) := by
      apply (cocycEquiv A' hη' hex₀' hex' (n + 1 + 1)).injective
      rw [AddEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [cocycEquiv_apply, Category.assoc, Category.assoc, zmapS'_ι, ← Category.assoc (G.map ψa), ← G.map_comp,
        hψa]
      rfl
    change δ₀ A' hη' hex₀' hex' (n + 1)
        ((cocycEquiv A' hη' hex₀' hex' (n + 1 + 1)).symm (cocycMapGS G φ hφ A A' α (n + 1) a)) =
      post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex n) (tr G A A' α (δ₀ A hη hex₀ hex n ψa))
    rw [hψ']
    change (Ext.mk₀ (α ≫ G.map ψa ≫ zmapS' G φ hφ ψ hψ hη hex₀ hex (n + 1))).comp
        (ses_shortExact hη' hex₀' hex' (n + 1)).extClass (show 0 + 1 = 1 by omega) =
      (tr G A A' α ((Ext.mk₀ ψa).comp (ses_shortExact hη hex₀ hex n).extClass (show 0 + 1 = 1 by omega))).comp
        (Ext.mk₀ (zmapS' G φ hφ ψ hψ hη hex₀ hex n)) (add_zero _)
    rw [tr_comp, Ext.mapExactFunctor_extClass, tr, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
      ← Category.assoc α (G.map ψa), ← Ext.mk₀_comp_mk₀ (α ≫ G.map ψa), Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc (Ext.mk₀ (α ≫ G.map ψa)) _ _ (show 0 + 1 = 1 by omega) (add_zero _) (by omega)]
    congr 1
    exact (((ses_shortExact hη hex₀ hex n).map_of_exact G).extClass_naturality
      (ses_shortExact hη' hex₀' hex' (n + 1)) (sesMapS' G φ hφ ψ hψ hη hex₀ hex n)).symm

include hψ hacyc hacyc' in
/-- **Naturality with a shift of one degree**:
`cohEquivExtSucc' (n + 1) (cohMapGS x) = (α^* (G (cohEquivExtSucc n x)) ∘ ψ) ∘ e`, where
`e ∈ Ext¹(Z'¹, F')` is the class of `0 ⟶ F' ⟶ R'⁰ ⟶ Z'¹ ⟶ 0`. -/
theorem cohEquivExtSucc_natural_exact_shift (n : ℕ) (x : cohH R A (n + 1)) :
    cohEquivExtSucc A' hη' hex₀' hex' hacyc' (n + 1) (cohMapGS G φ hφ A A' α n x) =
      (post A' ψ (tr G A A' α (cohEquivExtSucc A hη hex₀ hex hacyc n x))).comp
        (ses_shortExact hη' hex₀' hex' 0).extClass (show n + 1 + 1 = n + 1 + 1 from rfl) := by
  set u := cohSuccEquivExtOne A hη hex₀ hex hacyc n x
  have h1 := cohSuccEquivExtOne_natural_shift G φ hφ ψ hψ hη hex₀ hex A A' α hacyc hη' hex₀' hex' hacyc' n x
  set v := (extShift A hη hex₀ hex hacyc n 0).symm ((by rw [Nat.zero_add] : Ext.{w} A (Zs R η wη n) 1 ≃+
    Ext.{w} A (Zs R η wη (0 + n)) 1) u)
  have hv : cohEquivExtSucc A hη hex₀ hex hacyc n x = v := rfl
  have h2 := extShift_natural_shift G φ hφ ψ hψ hη hex₀ hex A A' α hacyc hη' hex₀' hex' hacyc' n 0 v
    (castZ A' (show 0 + n + 1 = 0 + 1 + n by omega)) (castZ_heq A' _)
  rw [AddEquiv.apply_symm_apply] at h2
  rw [hv]
  change (extShift A' hη' hex₀' hex' hacyc' (n + 1) 0).symm ((_ : _ ≃+ _)
      (cohSuccEquivExtOne A' hη' hex₀' hex' hacyc' (n + 1) (cohMapGS G φ hφ A A' α n x))) = _
  rw [h1]
  apply (extShift A' hη' hex₀' hex' hacyc' (n + 1) 0).injective
  rw [AddEquiv.apply_symm_apply]
  change _ = ((extShift A' hη' hex₀' hex' hacyc' n (0 + 1)).trans (_ : _ ≃+ _))
    ((shiftOne A' hη' hex₀' hex' hacyc' 0 n).symm
      ((post A' ψ (tr G A A' α v)).comp (ses_shortExact hη' hex₀' hex' 0).extClass _))
  have h3 : (shiftOne A' hη' hex₀' hex' hacyc' 0 n).symm
      ((post A' ψ (tr G A A' α v)).comp (ses_shortExact hη' hex₀' hex' 0).extClass
        (show n + 1 + 1 = n + 1 + 1 from rfl)) = post A' ψ (tr G A A' α v) := by
    apply (shiftOne A' hη' hex₀' hex' hacyc' 0 n).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [h3, AddEquiv.trans_apply]
  change _ = (_ : _ ≃+ _) (extShift A' hη' hex₀' hex' hacyc' n 1
    (post A' (zmapS' G φ hφ ψ hψ hη hex₀ hex 0) (tr G A A' α v)))
  rw [h2, ← AddEquiv.trans_apply]
  refine cast_natural_shift G φ hφ ψ hψ hη hex₀ hex A A' α (i := n) (j := 0 + n) (by omega) _ _
    (by simp) _ _ ?_
  refine heq_of_heq_refl (show n + 1 = 0 + (n + 1) by omega) (show 0 + n + 1 = 0 + (n + 1) by omega) _ _
    (by simp) ?_
  refine trans_heq_refl (show 0 + n + 1 = 0 + 1 + n by omega) (show 0 + 1 + n = 0 + (n + 1) by omega) _ _
    (castZ_heq A' _) ?_
  simp; exact refl_heq (by omega)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement.CoResExact
