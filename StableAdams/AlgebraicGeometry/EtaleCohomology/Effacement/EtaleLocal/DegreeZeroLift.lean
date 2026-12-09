/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.DegreeOne
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ClosedRestrictionLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale-local lifting of degree-zero classes over a base, and its transport

* `LiftAt R ρ`: for `ρ : A₂ ⟶ A₃` on `AffPt R`, every degree-zero class of `A₃` lifts along `ρ` after an étale
  `R → R'` with a prime over any given prime.
* **`liftAt_of_iso`**: `LiftAt` is invariant under isomorphisms of arrows.
* **`etH0Lift_of_liftAt`**: `EtH0Lift ρ` holds once `LiftAt R''` holds for the pullback of `ρ` to every étale
  tower `ℂ[x] → R' → R''`.
* **`liftAt_restrC`**: `exists_etale_lift_restrC` in this form.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Étale-local lifting of degree-zero classes along `ρ` over `AffPt R`.** -/
def LiftAt (R : Type) [CommRing R] [Algebra ℂ R] {A₂ A₃ : OSh (TopCat.of (AffPt R))} (ρ : A₂ ⟶ A₃) : Prop :=
  ∀ (b : Ext.{0} (topFree (TopCat.of (AffPt R))) A₃ 0) (𝔮 : Ideal R) [𝔮.IsPrime],
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧
      (letI : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
      haveI : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ∃ a : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R R'))).obj A₂) 0,
        a.comp (Ext.mk₀ ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R R'))).map ρ)) (add_zero 0) =
          pullTop (ptHom (IsScalarTower.toAlgHom ℂ R R')) b)

private lemma liftAt_of_iso_aux {X X' : TopCat.{0}} (f : X' ⟶ X) {A₂ A₃ A₂' A₃' : OSh X} {ρ : A₂ ⟶ A₃}
    {ρ' : A₂' ⟶ A₃'} (e₂ : A₂ ≅ A₂') (e₃ : A₃ ≅ A₃') (h : ρ ≫ e₃.hom = e₂.hom ≫ ρ')
    (b' : Ext.{0} (topFree X) A₃' 0)
    (ha : ∃ a : Ext.{0} (topFree X') ((oPull f).obj A₂) 0, a.comp (Ext.mk₀ ((oPull f).map ρ)) (add_zero 0) =
      pullTop f (b'.comp (Ext.mk₀ e₃.inv) (add_zero 0))) :
    ∃ a : Ext.{0} (topFree X') ((oPull f).obj A₂') 0,
      a.comp (Ext.mk₀ ((oPull f).map ρ')) (add_zero 0) = pullTop f b' := by
  obtain ⟨a, ha⟩ := ha
  refine ⟨a.comp (Ext.mk₀ ((oPull f).map e₂.hom)) (add_zero 0), ?_⟩
  have h' : (oPull f).map e₂.hom ≫ (oPull f).map ρ' = (oPull f).map ρ ≫ (oPull f).map e₃.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h', ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, ha, ← pullTop_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]

private lemma liftAt_spec_aux {X : TopCat.{0}} {A₃ A₃' : OSh X} (e₃ : A₃ ≅ A₃') (b' : Ext.{0} (topFree X) A₃' 0)
    {P : Ext.{0} (topFree X) A₃ 0 → Prop} (h : ∀ b, P b) : P (b'.comp (Ext.mk₀ e₃.inv) (add_zero 0)) := h _

private lemma exists₆_and_imp {A : Sort*} {B : A → Sort*} {C : ∀ a, B a → Sort*} {D : ∀ a b, C a b → Sort*}
    {E : ∀ a b (c : C a b), D a b c → Sort*} {F : ∀ a b (c : C a b) (d : D a b c), E a b c d → Sort*}
    {r p q : ∀ a b (c : C a b) (d : D a b c) (e : E a b c d), F a b c d e → Prop}
    (h : ∀ a b c d e f, p a b c d e f → q a b c d e f) :
    (∃ a b c d e f, r a b c d e f ∧ p a b c d e f) → ∃ a b c d e f, r a b c d e f ∧ q a b c d e f :=
  fun ⟨a, b, c, d, e, f, hr, hp⟩ => ⟨a, b, c, d, e, f, hr, h a b c d e f hp⟩

/-- **`LiftAt` is invariant under isomorphisms of arrows.** -/
theorem liftAt_of_iso {R : Type} [CommRing R] [Algebra ℂ R] {A₂ A₃ A₂' A₃' : OSh (TopCat.of (AffPt R))}
    {ρ : A₂ ⟶ A₃} {ρ' : A₂' ⟶ A₃'} (e₂ : A₂ ≅ A₂') (e₃ : A₃ ≅ A₃') (h : ρ ≫ e₃.hom = e₂.hom ≫ ρ')
    (hρ : LiftAt R ρ) : LiftAt R ρ' := fun b' 𝔮 _ =>
  exists₆_and_imp (fun _ _ _ _ _ _ => liftAt_of_iso_aux _ e₂ e₃ h b') (liftAt_spec_aux e₃ b' hρ 𝔮)

variable {m : ℕ}

/-- **`EtH0Lift` from `LiftAt` on every étale tower.** -/
theorem etH0Lift_of_liftAt {A₂ A₃ : OSh (TopCat.of (Fin m → ℂ))} (ρ : A₂ ⟶ A₃)
    (h : ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
      letI : Algebra ℂ R' :=
        ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
      haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ∀ (R'' : Type) [CommRing R''] [Algebra R' R''] [Algebra.Etale R' R''],
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      LiftAt R'' ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R''))).map
        ((oPull (etPt (m := m) (R' := R'))).map ρ))) : EtH0Lift ρ :=
  fun R' _ _ _ R'' _ _ _ b 𝔮 _ => h R' R'' b 𝔮

/-- **`exists_etale_lift_restrC` in `LiftAt` form.** -/
theorem liftAt_restrC (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (A : Type) [CommRing A] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A] [Module.Finite R A]
    (I : Ideal A) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalAddGroup G] :
    LiftAt R ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).map
      (restrC (ptHom (Ideal.Quotient.mkₐ ℂ I)) (AddCommGrpCat.of G))) :=
  fun b 𝔮 _ => exists_etale_lift_restrC R A I G b 𝔮

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
