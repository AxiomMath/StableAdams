/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.DirectImage.BaseChangeDegreeZero
import StableAdams.Topology.Sheaves.DirectImage.BaseChangeConstantSheaf
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ClopenFamily
import StableAdams.AlgebraicGeometry.Analytification.TensorBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale-local lifting of degree-zero classes along a pushed closed restriction

**`exists_etale_lift_restrC`**: let `R` be of finite type over `ℂ`, `A` finite over `R`, `I ⊆ A` an ideal, and `G` a
finite discrete group. Let `β : AffPt A ⟶ AffPt R` and `γ : AffPt(A ⧸ I) ⟶ AffPt A`. Every degree-zero class `b` of
`β_*(γ_* G)` lifts along `β_*(restrC γ G) : β_* G ⟶ β_*(γ_* G)` after an étale `R → R'` with a prime over any
given prime.

Proof:
* `b` becomes a locally constant function `φ` on `AffPt(A ⧸ I)` (`anExtEquiv` twice, `funOfClass`);
* `φ` extends after an étale `R → R'` to `Ψ = idemFun η` on `AffPt(R' ⊗_R A)`;
* the lift is the class of `Ψ`, moved back through the tensor base change (`tensorSq`);
* the verification passes through the tensor square (`anExtEquiv_pullTop_bc`), the closed square
  (`closedSq`, `bc_restrC`, `anExtEquiv_unit`) and ends in the equality `Ψ ∘ f₂ = φ ∘ g₂` of
  pulled-back functions on `AffPt((R' ⊗_R A) ⧸ I)` (`funOfClass_pullTop`), which is the defining property of
  the idempotents.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement


/-- Composition with `mk₀` of an isomorphism is injective. -/
lemma comp_mk₀_iso_injective {X : TopCat.{0}} {F F' : OSh X} (e : F ≅ F') {n : ℕ} :
    Function.Injective (fun u : Ext.{0} (topFree X) F n => u.comp (Ext.mk₀ e.hom) (add_zero n)) := by
  intro u v h
  have := congrArg (fun z => z.comp (Ext.mk₀ e.inv) (add_zero n)) h
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id] at this
  exact this

/-- Introduction rule for the existential of `exists_etale_lift_restrC`, with the final clause kept abstract. -/
private lemma exists_etale_intro {R : Type} [CommRing R] {𝔮 : Ideal R}
    {P : ∀ (R' : Type) [CommRing R'] [Algebra R R'], Prop} (R' : Type) [CommRing R'] [Algebra R R']
    [Algebra.Etale R R'] (Q : Ideal R') [Q.IsPrime] (hQ : Q.comap (algebraMap R R') = 𝔮) (h : P R') :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ P R' :=
  ⟨R', _, _, ‹_›, Q, ‹_›, hQ, h⟩

/-- The diagram chase of `exists_etale_lift_restrC`, for arbitrary spaces and squares: a class `b` of `β_*(γ_* G)`
determines a function `ρ` on `Z`, and every function on `X'` agreeing with `ρ` over `Z'` gives a lift of the
pullback of `b` to `Y'`. No local definitions are used, so that every step is checked syntactically. -/
private lemma exists_fun_lift_restrC (G : Type) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalAddGroup G] {Y X Z : TopCat.{0}} {β : X ⟶ Y} {γ : Z ⟶ X} (hβ : IsFiniteClosed β)
    (hγ : IsFiniteClosed γ)
    (b : Ext.{0} (topFree Y) ((oPush β).obj ((oPush γ).obj
      ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))) 0) :
    ∃ ρ : C(((⊤ : Opens Z)), G), ∀ {Y' X' Z' : TopCat.{0}} {p : Y' ⟶ Y} {β' : X' ⟶ Y'} {t : X' ⟶ X}
      {f2 : Z' ⟶ X'} {g2 : Z' ⟶ Z} (w1 : β' ≫ p = t ≫ β) (w2 : f2 ≫ t = g2 ≫ γ), IsFiniteClosed β' →
      IsFiniteClosed f2 → (∀ F, IsIso ((bc w1).app F)) →
      IsIso ((bc w2).app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of G))) →
      ∀ Ψ : C(((⊤ : Opens X')), G), (∀ d : Z', Ψ ⟨f2 d, trivial⟩ = ρ ⟨g2 d, trivial⟩) →
        ∃ a : Ext.{0} (topFree Y') ((oPull p).obj ((oPush β).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))) 0,
          a.comp (Ext.mk₀ ((oPull p).map ((oPush β).map (restrC γ (AddCommGrpCat.of G))))) (add_zero 0) =
            pullTop p b := by
  obtain ⟨ab, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  obtain ⟨ax, hax⟩ := (Ext.mk₀_bijective _ _).2 (anExtEquiv β hβ _ 0 (Ext.mk₀ ab))
  refine ⟨funOfClass G Z (anExtEquiv γ hγ _ 0 (Ext.mk₀ ax)),
    fun {Y' X' Z' p β' t f2 g2} w1 w2 hβ' hf2 hbc1 hbc2 Ψ hΨ => ?_⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, anExtEquiv β' hβ' ((oPull t).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))) 0 a₁ =
      (classOfFun G X' Ψ).comp (Ext.mk₀ (constPullIso t (AddCommGrpCat.of G)).inv) (add_zero 0) :=
    ⟨_, AddEquiv.apply_symm_apply _ _⟩
  have := hbc1 ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))
  refine ⟨a₁.comp (Ext.mk₀ (inv ((bc w1).app
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))))) (add_zero 0), ?_⟩
  -- V1: the functions agree
  have hF : (pullTop f2 (classOfFun G X' Ψ)).comp (Ext.mk₀ (constPullIso f2 (AddCommGrpCat.of G)).hom)
      (add_zero 0) = (pullTop g2 (anExtEquiv γ hγ _ 0 (Ext.mk₀ ax))).comp
        (Ext.mk₀ (constPullIso g2 (AddCommGrpCat.of G)).hom) (add_zero 0) := by
    apply funOfClass_injective G
    rw [funOfClass_pullTop, funOfClass_pullTop, funOfClass_classOfFun]
    ext ⟨d, hd⟩
    exact hΨ d
  -- V2: through the closed square
  have hE : ((classOfFun G X' Ψ).comp (Ext.mk₀ (constPullIso t (AddCommGrpCat.of G)).inv) (add_zero 0)).comp
      (Ext.mk₀ ((oPull t).map (restrC γ (AddCommGrpCat.of G)))) (add_zero 0) = pullTop t (Ext.mk₀ ax) := by
    apply comp_mk₀_iso_injective (asIso ((bc w2).app
      ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))))
    apply (anExtEquiv f2 hf2 _ 0).injective
    simp only [asIso_hom]
    refine Eq.trans ?_ (anExtEquiv_pullTop_bc w2 hγ hf2
      ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)) ax).symm
    have hr := bc_restrC w2 (AddCommGrpCat.of G)
    have hX : ((constPullIso t (AddCommGrpCat.of G)).inv ≫ (oPull t).map (restrC γ (AddCommGrpCat.of G))) ≫
        (bc w2).app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)) =
        (oAdj f2).unit.app ((constantSheaf (Opens.grothendieckTopology X') AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of G)) ≫ (oPush f2).map ((constPullIso f2 (AddCommGrpCat.of G)).hom ≫
            (constPullIso g2 (AddCommGrpCat.of G)).inv) := by
      rw [Functor.map_comp, ← Category.assoc]
      refine (Iso.eq_comp_inv ((oPush f2).mapIso (constPullIso g2 (AddCommGrpCat.of G)))).2 ?_
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hr)
    have hL : (((classOfFun G X' Ψ).comp (Ext.mk₀ (constPullIso t (AddCommGrpCat.of G)).inv) (add_zero 0)).comp
        (Ext.mk₀ ((oPull t).map (restrC γ (AddCommGrpCat.of G)))) (add_zero 0)).comp
        (Ext.mk₀ ((bc w2).app ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of G)))) (add_zero 0) =
        ((classOfFun G X' Ψ).comp (Ext.mk₀ ((oAdj f2).unit.app ((constantSheaf (Opens.grothendieckTopology X')
          AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))) (add_zero 0)).comp (Ext.mk₀ ((oPush f2).map
            ((constPullIso f2 (AddCommGrpCat.of G)).hom ≫ (constPullIso g2 (AddCommGrpCat.of G)).inv)))
              (add_zero 0) := by
      simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
      exact congrArg (fun m => (classOfFun G X' Ψ).comp m (add_zero 0)) (congrArg Ext.mk₀ hX)
    erw [hL, anExtEquiv_naturality, anExtEquiv_unit]
    have hF' := congrArg (fun z => z.comp (Ext.mk₀ (constPullIso g2 (AddCommGrpCat.of G)).inv) (add_zero 0)) hF
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id] at hF'
    exact hF'
  -- V3: through the tensor square
  have := hbc1 ((oPush γ).obj
    ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))
  apply comp_mk₀_iso_injective (asIso ((bc w1).app ((oPush γ).obj
    ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))))
  apply (anExtEquiv β' hβ' _ 0).injective
  simp only [asIso_hom]
  refine Eq.trans ?_ (anExtEquiv_pullTop_bc w1 hβ hβ' ((oPush γ).obj
    ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))) ab).symm
  have hN : inv ((bc w1).app ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of G))) ≫ (oPull p).map ((oPush β).map (restrC γ (AddCommGrpCat.of G))) ≫
      (bc w1).app ((oPush γ).obj ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of G))) = (oPush β').map ((oPull t).map (restrC γ (AddCommGrpCat.of G))) := by
    have hn := (bc w1).naturality (restrC γ (AddCommGrpCat.of G))
    simp only [Functor.comp_map] at hn
    rw [hn, IsIso.inv_hom_id_assoc]
  have hL : ((a₁.comp (Ext.mk₀ (inv ((bc w1).app ((constantSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of G))))) (add_zero 0)).comp
      (Ext.mk₀ ((oPull p).map ((oPush β).map (restrC γ (AddCommGrpCat.of G))))) (add_zero 0)).comp
      (Ext.mk₀ ((bc w1).app ((oPush γ).obj ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of G))))) (add_zero 0) =
      a₁.comp (Ext.mk₀ ((oPush β').map ((oPull t).map (restrC γ (AddCommGrpCat.of G))))) (add_zero 0) := by
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    exact congrArg (fun m => a₁.comp m (add_zero 0)) (congrArg Ext.mk₀ ((Category.assoc _ _ _).trans hN))
  erw [hL, anExtEquiv_naturality, ha₁, ← hax]
  exact hE

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  (A : Type) [CommRing A] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A] [Module.Finite R A]
  (I : Ideal A) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [TopologicalSpace G]
  [DiscreteTopology G] [IsTopologicalAddGroup G]

/-- **Degree-zero classes of a pushed closed restriction lift étale-locally.** For `R` of finite type, `A` finite
over `R`, `I ⊆ A` and a finite discrete group `G`, every degree-zero class of `β_*(γ_* G)` on `AffPt R`
(`β : AffPt A ⟶ AffPt R`, `γ : AffPt(A ⧸ I) ⟶ AffPt A`) lifts along `β_*(G ⟶ γ_* G)` after an étale `R → R'` with a
prime over any given prime. -/
theorem exists_etale_lift_restrC (b : Ext.{0} (topFree (TopCat.of (AffPt R))) ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj
      ((oPush (ptHom (Ideal.Quotient.mkₐ ℂ I))).obj ((constantSheaf (Opens.grothendieckTopology
        (TopCat.of (AffPt (A ⧸ I)))) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))) 0)
    (𝔮 : Ideal R) [𝔮.IsPrime] :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧
      (letI : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
      haveI : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ∃ a : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R R'))).obj
          ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj ((constantSheaf (Opens.grothendieckTopology
            (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj (AddCommGrpCat.of G)))) 0,
        a.comp (Ext.mk₀ ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R R'))).map
          ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).map
            (restrC (ptHom (Ideal.Quotient.mkₐ ℂ I)) (AddCommGrpCat.of G))))) (add_zero 0) =
          pullTop (ptHom (IsScalarTower.toAlgHom ℂ R R')) b) := by
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hβ : IsFiniteClosed (ptHom (IsScalarTower.toAlgHom ℂ R A)) := isFiniteClosed_ptHom_tower (R := R) (A := A)
  have hγ : IsFiniteClosed (ptHom (Ideal.Quotient.mkₐ ℂ I)) :=
    isFiniteClosed_of_isClosedEmbedding (isClosedEmbedding_ptHom_mk I)
  -- the function of `b` on `AffPt (A ⧸ I)`, and its étale-local extension
  obtain ⟨ρ, hρ⟩ := exists_fun_lift_restrC G hβ hγ b
  obtain ⟨R', i1, i2, i3, Q, hQ, hQc, η, hη, hP⟩ := exists_etale_extend R A I G (fun z => ρ ⟨z, trivial⟩)
    (ρ.continuous.comp (continuous_id.subtype_mk _)) 𝔮
  refine exists_etale_intro R' Q hQc ?_
  let _ : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
  have : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType R R' := inferInstance
  have : Algebra.FiniteType ℂ R' := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let _ : Algebra A (R' ⊗[R] A) := (tensorRight (R := R) (A := A) (B := R')).toRingHom.toAlgebra
  have : IsScalarTower ℂ A (R' ⊗[R] A) := IsScalarTower.of_algebraMap_eq fun c =>
    ((tensorRight (R := R) (A := A) (B := R')).commutes c).symm
  have hf2 : IsFiniteClosed (ptHom (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap A (R' ⊗[R] A))))) :=
    isFiniteClosed_of_isClosedEmbedding (isClosedEmbedding_ptHom_mk _)
  -- the lift is the class of the extension `idemFun η`, moved back through the tensor base change
  refine hρ (tensorSq (R := R) (A := A) (B := R')) (closedSq (R := A) (B := R' ⊗[R] A) I)
    (isFiniteClosed_ptHom_tensorLeft (R := R) (A := A) (B := R')) hf2
    (fun F => isIso_bc_tensorSq (R := R) (A := A) (B := R') F) (isIso_bc_closedSq (B := R' ⊗[R] A) I _)
    ⟨fun χ => idemFun G η χ.1, (continuous_idemFun G η hη).comp continuous_subtype_val⟩ fun d => ?_
  -- the functions agree
  change idemFun G η (ptHom (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap A (R' ⊗[R] A)))) d) =
    ρ ⟨ptHom (quotMapB (B := R' ⊗[R] A) I) d, trivial⟩
  apply idemFun_eq
  intro c
  refine hP (ptHom (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap A (R' ⊗[R] A)))) d : R' ⊗[R] A →+* ℂ)
    (fun x hx => ?_) (ptHom (quotMapB (B := R' ⊗[R] A) I) d) (fun b => rfl) c
  change d (Ideal.Quotient.mk _ (algebraMap A (R' ⊗[R] A) x)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx), map_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
