/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.FiniteDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.DimensionInduction
public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
public import StableAdams.AlgebraicGeometry.Analytification.TensorBaseChange
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ConstantDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ConstantDirectImageAffineSpace
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ConstantDirectImageDegreeOne
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BoundedDimension
public import StableAdams.RingTheory.KrullDimension.Integral
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConstantOnCover
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Killing pulled-back finite-pushforward classes over an étale neighbourhood of `ℂ^m`

The second and third stages of the frame dévissage are classes on an étale neighbourhood
`AffPt R' ⟶ AffPt ℂ[x] ≃ ℂ^m`, not on `ℂ^m` itself. They have coefficients `h^*((coordMap G)_* 𝔽_p)`.

* **`higherKill_specStr_of_dim`**: `IHk p (m + 1)` gives `HigherKill` on `Spec A` for `A` finite over any `R` with
  `dim R ≤ m`.
* **`constPushKill_dim`**: hence every positive-degree constant finite-pushforward class on
  `AffPt R` dies étale-locally around every prime.
* `etSq`, **`bcFib_bijective_etSq`**, **`isIso_bc_etSq`**: for `ψ : ℂ[x] → R'` and `G : ℂ[x] → A` finite, the square
  of `AffPt(R' ⊗ A)` over `AffPt R' ⟶ ℂ^m ⟵ AffPt A` has invertible base change.
* `ringKrullDim_le_of_etale_poly`: an étale `ℂ[x]`-algebra has dimension `≤ m`.
* `etPt`, `pulledStageClass`, `pullTop_pulledStageClass_eq_zero`: the pulled-back class as a constant
  finite-pushforward class from `AffPt(R' ⊗ A)`.
* **`pulledStageKill_ihk`**: under `IHk p (m + 1)`, for `R'` étale over `ℂ[x]`, every positive-degree class with
  coefficients `(ψ-point map)^*((coordMap G)_* 𝔽_p)` on `AffPt R'` dies along `AffPt R'' ⟶ AffPt R'` for an étale
  `R' → R''` with a prime over any given prime of `R'`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section dim

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R A : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Algebra R A] [IsScalarTower ℂ R A] [Module.Finite R A]

omit [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsScalarTower ℂ R A] in
/-- **`IHk p (m + 1)` gives higher killing on finite covers of bases of dimension `≤ m`.** -/
theorem higherKill_specStr_of_dim (hIH : IHk p (m + 1)) (hdim : ringKrullDim R ≤ m) :
    HigherKill p (Over.mk (specStr A)) := by
  have : LocallyOfFiniteType (Over.mk (specStr A)).hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.2 inferInstance)
  have : IsAffine (Over.mk (specStr A)).left := by change IsAffine (Spec _); infer_instance
  refine higherKill_of_ringKrullDim_le hIH _ ?_
  rw [ringKrullDim_ZAlg_specStr]
  exact (ringKrullDim_le_of_isIntegral (R := R) (S := A)).trans hdim

/-- **Positive-degree constant finite-pushforward classes on `AffPt R`, `dim R ≤ m`, die étale-locally.** -/
theorem constPushKill_dim (hIH : IHk p (m + 1)) (hdim : ringKrullDim R ≤ m) {n : ℕ}
    (x : Ext.{0} (topFree (TopCat.of (AffPt R)))
      ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj (kX (ZMod p) A)) (n + 1))
    (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔭 ∧
        (letI : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
        haveI : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R R')) x = 0) := by
  rcases n with _ | q
  · exact constPushKill_one x 𝔭
  · exact constPushKill_of_killable x (higherKill_specStr_of_dim (R := R) hIH hdim q (constPushClass x)) 𝔭

end dim

/-- **An étale `ℂ[x₁, …, x_m]`-algebra has dimension `≤ m`.** -/
theorem ringKrullDim_le_of_etale_poly {m : ℕ} (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R']
    [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] : ringKrullDim R' ≤ m := by
  rw [← ringKrullDim_mvPolynomial_fin m]
  exact ringKrullDim_le_of_quasiFinite (R := MvPolynomial (Fin m) ℂ) (S := R')


section square

variable {m : ℕ} {A R' : Type} [CommRing A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin m) ℂ) A]
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) A] [CommRing R'] [Algebra ℂ R'] [Algebra (MvPolynomial (Fin m) ℂ) R']
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R']

/-- The point map of an étale neighbourhood of `ℂ^m`. -/
abbrev etPt : TopCat.of (AffPt R') ⟶ TopCat.of (Fin m → ℂ) :=
  ptHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R') ≫ polyHMap

/-- **The square of `AffPt(R' ⊗ A)` over the étale neighbourhood.** -/
lemma etSq : ptHom (tensorLeft (R := MvPolynomial (Fin m) ℂ) (A := A) (B := R')) ≫ etPt (m := m) (R' := R') =
    ptHom (tensorRight (R := MvPolynomial (Fin m) ℂ) (A := A) (B := R')) ≫
      coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A) := by
  ext χ i
  change χ (algebraMap (MvPolynomial (Fin m) ℂ) R' (MvPolynomial.X i) ⊗ₜ[MvPolynomial (Fin m) ℂ] (1 : A)) =
    χ ((1 : R') ⊗ₜ[MvPolynomial (Fin m) ℂ] algebraMap (MvPolynomial (Fin m) ℂ) A (MvPolynomial.X i))
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **Its fibre reindexing is bijective.** -/
theorem bcFib_bijective_etSq (y : AffPt R') : Function.Bijective (bcFib (etSq (m := m) (A := A) (R' := R')) y) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    apply tensor_point_ext
    · intro b
      exact congrArg (fun χ : AffPt R' => χ b) (u.2.trans v.2.symm)
    · intro a
      exact congrArg (fun z => (z.1 : AffPt A) a) huv
  · rintro ⟨a, ha⟩
    have hc : AffPt.coordMap (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A) a =
        AffPt.coordMap (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R') y := ha
    have h : ∀ r : MvPolynomial (Fin m) ℂ,
        a (algebraMap (MvPolynomial (Fin m) ℂ) A r) = y (algebraMap (MvPolynomial (Fin m) ℂ) R' r) := fun r => by
      have h1 := AffPt.apply_q_eq_eval (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A) a r
      have h2 := AffPt.apply_q_eq_eval (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R') y r
      rw [hc] at h1
      exact h1.trans h2.symm
    refine ⟨⟨tensorPoint y a h, ?_⟩, ?_⟩
    · ext b
      exact tensorPoint_left y a h b
    · apply Subtype.ext
      ext x
      exact tensorPoint_right y a h x

variable [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R'] [Module.Finite (MvPolynomial (Fin m) ℂ) A]

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R'] in
lemma isFiniteClosed_coordHom_tower :
    IsFiniteClosed (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A)) := by
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance
  have : T2Space (AffPt A) := AffPt.isEmbedding_eval.t2Space
  have hG : ((IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) :
      MvPolynomial (Fin m) ℂ →+* A).Finite := RingHom.finite_algebraMap.2 inferInstance
  exact IsFiniteClosed.of_t2 (isProperMap_coordMap hG).isClosedMap (finite_fibre_coordMap hG)

omit [Algebra.FiniteType ℂ A] in
/-- **The base change over an étale neighbourhood is an isomorphism.** -/
theorem isIso_bc_etSq (F : OSh (TopCat.of (AffPt A))) : IsIso ((bc (etSq (m := m) (A := A) (R' := R'))).app F) :=
  isIso_bc_app etSq (isFiniteClosed_coordHom_tower (A := A))
    (isFiniteClosed_ptHom_tensorLeft (R := MvPolynomial (Fin m) ℂ) (A := A) (B := R')) bcFib_bijective_etSq F


/-- The counterpart on `AffPt(R' ⊗ A)` of a pulled-back constant finite-pushforward class. -/
def pulledStageClass (M : AddCommGrpCat.{0}) {n : ℕ}
    (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj
      ((oPush (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A))).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj M))) n) :
    Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPush (ptHom (tensorLeft (R := MvPolynomial (Fin m) ℂ)
      (A := A) (B := R')))).obj ((constantSheaf (Opens.grothendieckTopology
        (TopCat.of (AffPt (R' ⊗[MvPolynomial (Fin m) ℂ] A)))) AddCommGrpCat.{0}).obj M)) n :=
  (z.comp (Ext.mk₀ ((bc (etSq (m := m) (A := A) (R' := R'))).app _)) (add_zero n)).comp
    (Ext.mk₀ ((oPush (ptHom (tensorLeft (R := MvPolynomial (Fin m) ℂ) (A := A) (B := R')))).map
      (constPullIso (ptHom (tensorRight (R := MvPolynomial (Fin m) ℂ) (A := A) (B := R'))) M).hom)) (add_zero n)

omit [Algebra.FiniteType ℂ A] in
/-- **Killing the counterpart kills the pulled-back class.** -/
theorem pullTop_pulledStageClass_eq_zero (M : AddCommGrpCat.{0}) {n : ℕ}
    (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj
      ((oPush (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A))).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj M))) n)
    {Y : TopCat.{0}} (h : Y ⟶ TopCat.of (AffPt R')) (hk : pullTop h (pulledStageClass M z) = 0) :
    pullTop h z = 0 := by
  have := isIso_bc_etSq (m := m) (A := A) (R' := R')
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj M)
  unfold pulledStageClass at hk
  rw [pullTop_comp_mk₀] at hk
  have hk2 := eq_zero_of_comp_mk₀_iso' ((oPull h).mapIso ((oPush (ptHom (tensorLeft (R := MvPolynomial (Fin m) ℂ)
    (A := A) (B := R')))).mapIso (constPullIso (ptHom (tensorRight (R := MvPolynomial (Fin m) ℂ) (A := A)
      (B := R'))) M))) _ hk
  rw [pullTop_comp_mk₀] at hk2
  exact eq_zero_of_comp_mk₀_iso' ((oPull h).mapIso (asIso ((bc (etSq (m := m) (A := A) (R' := R'))).app _))) _ hk2


variable {p : ℕ} [Fact p.Prime] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R']

omit [Algebra.FiniteType ℂ A] in
/-- **Under `IHk p (m + 1)`, pulled-back finite-pushforward constant classes on an étale neighbourhood of `ℂ^m`
die étale-locally around every prime.** -/
theorem pulledStageKill_ihk (hIH : IHk p (m + 1)) {n : ℕ}
    (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj
      ((oPush (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A))).obj (kX (ZMod p) A))) (n + 1))
    (𝔮 : Ideal R') [𝔮.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  have : Algebra.FiniteType R' (R' ⊗[MvPolynomial (Fin m) ℂ] A) := inferInstance
  have : Algebra.FiniteType ℂ (R' ⊗[MvPolynomial (Fin m) ℂ] A) :=
    Algebra.FiniteType.trans (S := R') inferInstance inferInstance
  obtain ⟨R'', i1, i2, i3, Q, hQ, hQc, hk⟩ := constPushKill_dim (R := R') (A := R' ⊗[MvPolynomial (Fin m) ℂ] A)
    hIH (ringKrullDim_le_of_etale_poly R') (pulledStageClass (AddCommGrpCat.of (ZMod p)) z) 𝔮
  exact ⟨R'', i1, i2, i3, Q, hQ, hQc, pullTop_pulledStageClass_eq_zero _ z _ hk⟩

end square

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
