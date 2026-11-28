/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.Leray.R1AbelianSheaf
public import StableAdams.Topology.Sheaves.ConstantSheaf.ComplexPointsComparisonPullback
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.ExtClass
public import StableAdams.Topology.Sheaves.ExtensionByZero.ClosedDirectImageCohomology
public import StableAdams.Algebra.Homology.DerivedCategory.Ext.RightDerivedExactFunctor
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.ConstantSheaf.SingularRestriction
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.PushedResolution
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one resolution machinery along an arbitrary closed quotient

For any ideal `J` of `A` and `e = qER J : AffPt(A ⧸ J) ⟶ AffPt A`, this file develops the degree-one resolution machinery
along `e`:
* `qEJ`: the pushed resolution `e_* J` of `e_* k`;
* `qResolMap`: the map of resolutions over `restrC : k ⟶ e_* k`;
* `qROneHom`: the degree-one map `R¹ σ_* k ⟶ R¹(σ_*(e_* J))`;
* **`qInjSec_resolMap_cTransfer`**: on degree-one section cohomology the resolution map is the transfer
  `cTransfer` along `e`.

This is the input for the degree-one row on every ideal stratum.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {m : ℕ}
  (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (J : Ideal A)

/-- The closed embedding of the restricted points. -/
abbrev qER : TopCat.of (AffPt (A ⧸ J)) ⟶ TopCat.of (AffPt A) :=
  comapHom (Ideal.Quotient.mkₐ ℂ (J))

lemma isFiniteClosed_qER : IsFiniteClosed (qER J) :=
  isFiniteClosed_comapHom _ (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)

instance preservesHomology_qER : (oPush (qER J)).PreservesHomology :=
  preservesHomology_pushforward _ (isFiniteClosed_qER J)

instance preservesInjectiveObjects_oPush_qER : (oPush (qER J)).PreservesInjectiveObjects :=
  preservesInjectiveObjects_oPush _

instance additive_oPush_qER : (oPush (qER J)).Additive :=
  additive_pushforward (qER J)

/-- **The pushed resolution** `e_* J` of `e_* k`. -/
def qEJ : InjectiveResolution ((oPush (qER J)).obj (kX k (A ⧸ J))) :=
  Curve.mapInjectiveResolution (oPush (qER J)) (injRes (kX k (A ⧸ J)))

/-- The augmentation of `e_* J`. -/
def qEJη : (oPush (qER J)).obj (kX k (A ⧸ J)) ⟶ (qEJ k J).cocomplex.X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).inv ≫ (qEJ k J).ι.f 0

lemma qEJη_d : qEJη k J ≫ (qEJ k J).cocomplex.d 0 1 = 0 := by
  rw [qEJη, Category.assoc, (qEJ k J).ι_f_zero_comp_complex_d, comp_zero]

/-- **The map of resolutions** `I ⟶ e_* J` over the restriction `k ⟶ e_* k`. -/
def qResolMap : (injRes (kX k A)).cocomplex ⟶ (qEJ k J).cocomplex :=
  InjectiveResolution.desc (restrC (qER J) (AddCommGrpCat.of k)) (qEJ k J) (injRes (kX k A))

lemma qResolMap_zero :
    injη (kX k A) ≫ (qResolMap k J).f 0 = restrC (qER J) (AddCommGrpCat.of k) ≫ qEJη k J := by
  have h := InjectiveResolution.desc_commutes_zero (restrC (qER J) (AddCommGrpCat.of k)) (qEJ k J)
    (injRes (kX k A))
  simp only [injη, qEJη, qResolMap, Category.assoc, h]
  simp only [HomologicalComplex.singleObjXSelf]
  erw [Category.id_comp]

/-- **The degree-one restriction of the actual `R¹ σ_* k` to the stratum**, before identifying the target. -/
def qROneHom :
    genR (curveSigma G') (kX k A) ⟶
      TwoRow.rOne (pushCx (curveSigma G') (qEJ k J).cocomplex) (pushη (curveSigma G') (qEJη k J))
        (pushη_d (curveSigma G') (qEJη k J) (qEJη_d k J)) :=
  rOneMap (pushη (curveSigma G') (injη (kX k A))) (genη_d (curveSigma G') (kX k A))
    (pushη (curveSigma G') (qEJη k J)) (pushη_d (curveSigma G') (qEJη k J) (qEJη_d k J))
    ((pushF (curveSigma G')).map (restrC (qER J) (AddCommGrpCat.of k)))
    ((pushF (curveSigma G')).map ((qResolMap k J).f 0)) ((pushF (curveSigma G')).map ((qResolMap k J).f 1))
    ((pushF (curveSigma G')).map ((qResolMap k J).f 2))
    (((pushF (curveSigma G')).map_comp _ _).symm.trans
      ((congrArg (pushF (curveSigma G')).map (qResolMap_zero k J)).trans ((pushF (curveSigma G')).map_comp _ _)))
    ((congrArg (· ≫ _) (pushCx_d (curveSigma G') _ 0)).trans (((pushF (curveSigma G')).map_comp _ _).symm.trans
      ((congrArg (pushF (curveSigma G')).map ((qResolMap k J).comm 0 1).symm).trans
        (((pushF (curveSigma G')).map_comp _ _).trans (congrArg (_ ≫ ·) (pushCx_d (curveSigma G') _ 0).symm)))))
    ((congrArg (· ≫ _) (pushCx_d (curveSigma G') _ 1)).trans (((pushF (curveSigma G')).map_comp _ _).symm.trans
      ((congrArg (pushF (curveSigma G')).map ((qResolMap k J).comm 1 2).symm).trans
        (((pushF (curveSigma G')).map_comp _ _).trans (congrArg (_ ≫ ·) (pushCx_d (curveSigma G') _ 1).symm)))))

/-- The Ext–section identification for the pushed resolution `e_* J`. -/
abbrev qEJSec (U : Opens (TopCat.of (AffPt A))) :
    Ext.{0} (freeOpen U) ((oPush (qER J)).obj (kX k (A ⧸ J))) (0 + 1) ≃+
      secH (qEJ k J).cocomplex U (0 + 1) :=
  extSecEquiv (res_flasque (qEJ k J)) (resη (qEJ k J)) (resη_d (qEJ k J)) (mono_resη (qEJ k J))
    (resη_exact (qEJ k J)) (res_exact_succ (qEJ k J)) U 0

/-! The helper lemmas below are elaborated without `UnivLE.zero`, so that their instance arguments are those of
the universe-polymorphic upstream definitions and the kernel compares them syntactically. -/

attribute [-instance] UnivLE.zero in
private lemma cohEquivSecH_cohMap_aux {X : TopCat.{0}}
    {R R' : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ} (φ : R ⟶ R')
    (U : Opens X) (x : CoResolution.cohH R (freeOpen U) (0 + 1)) :
    cohEquivSecH R' U (0 + 1) (CoResolution.cohMap φ (freeOpen U) (0 + 1) x) =
      secHMap (φ.f 0) (φ.f 1) (φ.f 2) (φ.comm 0 1).symm (φ.comm 1 2).symm U (cohEquivSecH R U (0 + 1) x) :=
  cohEquivSecH_cohMap φ U x

attribute [-instance] UnivLE.zero in
private lemma extSecEquiv_flasque_aux {X : TopCat.{0}}
    {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} {η : F ⟶ R.X 0}
    {wη : η ≫ R.d 0 1 = 0} (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R.X p))
    (U : Opens X) (z : CoResolution.cohH R (freeOpen U) (0 + 1)) :
    extSecEquiv hfl η wη hη hex₀ hex U 0 (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl U 0 z) =
      cohEquivSecH R U (0 + 1) z :=
  congrArg (cohEquivSecH R U (0 + 1))
    ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl U 0).symm_apply_apply z)

attribute [-instance] UnivLE.zero in
private lemma extSecEquiv_apply_aux {X : TopCat.{0}}
    {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} {η : F ⟶ R.X 0}
    {wη : η ≫ R.d 0 1 = 0} (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R.X p))
    (U : Opens X) (c : Ext.{0} (freeOpen U) F (0 + 1)) :
    extSecEquiv hfl η wη hη hex₀ hex U 0 c =
      cohEquivSecH R U (0 + 1) ((flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl U 0).symm c) := rfl

attribute [-instance] UnivLE.zero in
private lemma flasque_eq_aux {X : TopCat.{0}}
    {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} {η : F ⟶ R.X 0}
    {wη : η ≫ R.d 0 1 = 0} (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R.X p))
    (U : Opens X) (hη₂ : Mono η) (hex₀₂ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex₂ : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hacyc : ∀ p q, ∀ y : Ext.{0} (freeOpen U) (R.X p) (q + 1), y = 0) :
    flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl U 0 =
      CoResolution.cohEquivExtSucc (freeOpen U) hη₂ hex₀₂ hex₂ hacyc 0 := rfl

attribute [-instance] UnivLE.zero in
private lemma flasque_natural_coef_aux {X : TopCat.{0}}
    {R R' : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ} (φ : R ⟶ R')
    {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (ψ : F ⟶ F') {η : F ⟶ R.X 0}
    {wη : η ≫ R.d 0 1 = 0} {η' : F' ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0} (hψ : ψ ≫ η' = η ≫ φ.f 0)
    (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R.X p))
    (hη' : Mono η') (hex₀' : (ShortComplex.mk η' (R'.d 0 1) wη').Exact)
    (hex' : ∀ n, (ShortComplex.mk (R'.d n (n + 1)) (R'.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hfl' : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R'.X p))
    (U : Opens X) (z : CoResolution.cohH R (freeOpen U) (0 + 1)) :
    flasqueCohEquivExtSucc R' η' wη' hη' hex₀' hex' hfl' U 0 (CoResolution.cohMap φ (freeOpen U) (0 + 1) z) =
      (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl U 0 z).comp (Ext.mk₀ ψ) (add_zero _) := by
  have hacyc : ∀ p q, ∀ y : Ext.{0} (freeOpen U) (R.X p) (q + 1), y = 0 :=
    fun p q y => by have := hfl p; exact ext_succ_eq_zero_of_isFlasque U q _ y
  have hacyc' : ∀ p q, ∀ y : Ext.{0} (freeOpen U) (R'.X p) (q + 1), y = 0 :=
    fun p q y => by have := hfl' p; exact ext_succ_eq_zero_of_isFlasque U q _ y
  rw [flasque_eq_aux hη hex₀ hex hfl U hη hex₀ hex hacyc,
    flasque_eq_aux hη' hex₀' hex' hfl' U hη' hex₀' hex' hacyc']
  exact CoResolution.cohEquivExtSucc_natural_coef φ ψ hψ (freeOpen U) hη hex₀ hex hacyc hη' hex₀' hex'
    hacyc' 0 z

attribute [-instance] UnivLE.zero in
private lemma secHMap_injSec_aux {X : TopCat.{0}}
    {F F' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {R' : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    (φ : (injRes F).cocomplex ⟶ R') (ψ : F ⟶ F') {η' : F' ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0}
    (hψ : ψ ≫ η' = injη F ≫ φ.f 0)
    (hη' : Mono η') (hex₀' : (ShortComplex.mk η' (R'.d 0 1) wη').Exact)
    (hex' : ∀ n, (ShortComplex.mk (R'.d n (n + 1)) (R'.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hfl' : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R'.X p))
    (U : Opens X) (c : Ext.{0} (freeOpen U) F (0 + 1)) :
    secHMap (φ.f 0) (φ.f 1) (φ.f 2) (φ.comm 0 1).symm (φ.comm 1 2).symm U (injSec F U c) =
      extSecEquiv hfl' η' wη' hη' hex₀' hex' U 0 (c.comp (Ext.mk₀ ψ) (add_zero _)) := by
  obtain ⟨z, rfl⟩ : ∃ z, flasqueCohEquivExtSucc (injRes F).cocomplex (injη F) (injη_d F) (mono_injη F)
      (injη_exact F) (injRes_exact F) (injRes_flasque F) U 0 z = c :=
    ⟨_, (flasqueCohEquivExtSucc (injRes F).cocomplex (injη F) (injη_d F) (mono_injη F)
      (injη_exact F) (injRes_exact F) (injRes_flasque F) U 0).apply_symm_apply c⟩
  rw [injSec_flasque, ← cohEquivSecH_cohMap_aux, ← extSecEquiv_flasque_aux hη' hex₀' hex' hfl',
    flasque_natural_coef_aux φ ψ hψ (mono_injη F) (injη_exact F) (injRes_exact F) (injRes_flasque F)
      hη' hex₀' hex' hfl']

/-- **The resolution map on degree-one section cohomology is postcomposition with `restrC` on Ext¹.** -/
theorem qInjSec_resolMap (U : Opens (TopCat.of (AffPt A))) (c : Ext.{0} (freeOpen U) (kX k A) (0 + 1)) :
    secHMap ((qResolMap k J).f 0) ((qResolMap k J).f 1) ((qResolMap k J).f 2)
        ((qResolMap k J).comm 0 1).symm ((qResolMap k J).comm 1 2).symm U (injSec (kX k A) U c) =
      qEJSec k J U (c.comp (Ext.mk₀ (restrC (qER J) (AddCommGrpCat.of k))) (add_zero _)) :=
  secHMap_injSec_aux (F := kX k A) (F' := (oPush (qER J)).obj (kX k (A ⧸ J))) (qResolMap k J)
    (restrC (qER J) (AddCommGrpCat.of k)) (qResolMap_zero k J).symm
    (mono_resη (qEJ k J)) (resη_exact (qEJ k J)) (res_exact_succ (qEJ k J)) (res_flasque (qEJ k J)) U c

lemma qResη_eJ : resη (qEJ k J) = (oPush (qER J)).map (injη (kX k (A ⧸ J))) := by
  change (oPush (qER J)).map _ = (oPush (qER J)).map _
  congr 1

/-- **The counits as a map of coresolutions** `e^*(e_* J) ⟶ J` over `e^* e_* k ⟶ k`. -/
def qEFunMap : CoResFun.FunMap (oPull (qER J)) (qEJ k J).cocomplex (injRes (kX k (A ⧸ J))).cocomplex
    (resη (qEJ k J)) (injη (kX k (A ⧸ J))) where
  φ n := (oAdj (qER J)).counit.app ((injRes (kX k (A ⧸ J))).cocomplex.X n)
  hφ n := (oAdj (qER J)).counit.naturality ((injRes (kX k (A ⧸ J))).cocomplex.d n (n + 1))
  ψ := (oAdj (qER J)).counit.app (kX k (A ⧸ J))
  hψ := by
    rw [qResη_eJ]
    exact ((oAdj (qER J)).counit.naturality (injη (kX k (A ⧸ J)))).symm

lemma qEJ_coResHyp : CoResFun.CoResHyp (qEJ k J).cocomplex (resη (qEJ k J)) (resη_d (qEJ k J)) :=
  ⟨mono_resη _, resη_exact _, res_exact_succ _⟩

omit [Algebra.FiniteType ℂ A] in
lemma qJ_coResHyp : CoResFun.CoResHyp (injRes (kX k (A ⧸ J))).cocomplex
    (injη (kX k (A ⧸ J))) (injη_d _) :=
  ⟨mono_injη _, injη_exact _, injRes_exact _⟩

/-- On sections the cocycle map of `qEFunMap` is the identity `(e_* J)(U) = J(e⁻¹U)`. -/
lemma qCohEquivSecH_cohMapF_e (U : Opens (TopCat.of (AffPt A)))
    (x : CoResolution.cohH (qEJ k J).cocomplex (freeOpen U) (0 + 1)) :
    cohEquivSecH (injRes (kX k (A ⧸ J))).cocomplex ((Opens.map (qER J)).obj U) (0 + 1)
        (CoResFun.cohMapF (qEFunMap k J) (freeOpen U) (freeOpen ((Opens.map (qER J)).obj U))
          (freePullOpenIso (qER J) U).inv (0 + 1) x) =
      cohEquivSecH (qEJ k J).cocomplex U (0 + 1) x := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    change (QuotientAddGroup.mk (cocycSecEquiv _ _ (0 + 1) (CoResFun.cocycMapF (qEFunMap k J) (freeOpen U)
      (freeOpen ((Opens.map (qER J)).obj U)) (freePullOpenIso (qER J) U).inv (0 + 1) a)) : secH _ _ (0 + 1)) =
        QuotientAddGroup.mk (cocycSecEquiv _ U (0 + 1) a)
    congr 1
    apply Subtype.ext
    change secEquiv ((Opens.map (qER J)).obj U) ((injRes (kX k (A ⧸ J))).cocomplex.X 1)
        ((freePullOpenIso (qER J) U).inv ≫ (oPull (qER J)).map a.1 ≫
          (oAdj (qER J)).counit.app ((injRes (kX k (A ⧸ J))).cocomplex.X 1)) =
      secEquiv U ((qEJ k J).cocomplex.X 1) a.1
    rw [freePullOpenIso_inv_comp, secEquiv_freePullOpenEquiv]
    congr 1
    have h : (oPull (qER J)).map a.1 ≫
        (oAdj (qER J)).counit.app ((injRes (kX k (A ⧸ J))).cocomplex.X 1) =
        ((oAdj (qER J)).homEquiv (freeOpen U) ((injRes (kX k (A ⧸ J))).cocomplex.X 1)).symm a.1 :=
      ((oAdj (qER J)).homEquiv_counit _ _ a.1).symm
    rw [h]
    exact Equiv.apply_symm_apply _ _

attribute [-instance] UnivLE.zero in
private lemma flasque_cohMapF_aux {Z X : TopCat.{0}} (i : Z ⟶ X)
    {G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}}
    {R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ}
    {R' : CochainComplex (Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) ℕ}
    {η : (oPush i).obj G ⟶ R.X 0} {wη : η ≫ R.d 0 1 = 0} {η' : G ⟶ R'.X 0} {wη' : η' ≫ R'.d 0 1 = 0}
    (M : CoResFun.FunMap (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
      (D := Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (oPull i) R R' η η')
    (hM : M.ψ = (oAdj i).counit.app G)
    (hR : CoResFun.CoResHyp R η wη) (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R.X p))
    (hR' : CoResFun.CoResHyp R' η' wη')
    (hfl' : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (R'.X p))
    (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
    (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (hη' : Mono η') (hex₀' : (ShortComplex.mk η' (R'.d 0 1) wη').Exact)
    (hex' : ∀ n, (ShortComplex.mk (R'.d n (n + 1)) (R'.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
    (U : Opens X) (x : CoResolution.cohH R (freeOpen U) (0 + 1)) :
    flasqueCohEquivExtSucc R' η' wη' hη' hex₀' hex' hfl' ((Opens.map i).obj U) 0
        (CoResFun.cohMapF (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
          (D := Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) M (freeOpen U)
          (freeOpen ((Opens.map i).obj U)) (freePullOpenIso i U).inv (0 + 1) x) =
      stratRes i G U (0 + 1) (flasqueCohEquivExtSucc R η wη hη hex₀ hex hfl U 0 x) := by
  have hacyc : ∀ p q, ∀ y : Ext.{0} (freeOpen U) (R.X p) (q + 1), y = 0 :=
    fun p q y => by have := hfl p; exact ext_succ_eq_zero_of_isFlasque U q _ y
  have hacyc' : ∀ p q, ∀ y : Ext.{0} (freeOpen ((Opens.map i).obj U)) (R'.X p) (q + 1), y = 0 :=
    fun p q y => by have := hfl' p; exact ext_succ_eq_zero_of_isFlasque _ q _ y
  rw [flasque_eq_aux hη hex₀ hex hfl U hR.mono hR.exact₀ hR.exact hacyc,
    flasque_eq_aux hη' hex₀' hex' hfl' _ hR'.mono hR'.exact₀ hR'.exact hacyc']
  refine (CoResFun.cohEquivExtSucc_natural_fun (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (D := Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) M hR (freeOpen U)
    (freeOpen ((Opens.map i).obj U)) (freePullOpenIso i U).inv hacyc hR' hacyc' 0 x).trans ?_
  rw [hM]
  exact (Ext.comp_assoc _ _ _ (zero_add _) (add_zero _) (by omega)).symm

/-- **The derived adjunction on section cohomology**: `qEJSec U d = injSec_{e⁻¹U}(stratRes d)`. -/
theorem qEJSec_stratRes (U : Opens (TopCat.of (AffPt A)))
    (d : Ext.{0} (freeOpen U) ((oPush (qER J)).obj (kX k (A ⧸ J))) (0 + 1)) :
    (qEJSec k J U d : secH (injRes (kX k (A ⧸ J))).cocomplex ((Opens.map (qER J)).obj U) (0 + 1)) =
      injSec (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U)
        (stratRes (qER J) (kX k (A ⧸ J)) U (0 + 1) d) := by
  have hd := (flasqueCohEquivExtSucc (qEJ k J).cocomplex (resη (qEJ k J)) (resη_d (qEJ k J))
    (mono_resη (qEJ k J)) (resη_exact (qEJ k J)) (res_exact_succ (qEJ k J)) (res_flasque (qEJ k J))
      U 0).apply_symm_apply d
  have h0 : qEJSec k J U d = extSecEquiv (R := (qEJ k J).cocomplex) (res_flasque (qEJ k J)) (resη (qEJ k J))
      (resη_d (qEJ k J)) (mono_resη (qEJ k J)) (resη_exact (qEJ k J)) (res_exact_succ (qEJ k J)) U 0 d := rfl
  have h1 := h0.trans (extSecEquiv_apply_aux (R := (qEJ k J).cocomplex) (mono_resη (qEJ k J))
    (resη_exact (qEJ k J)) (res_exact_succ (qEJ k J)) (res_flasque (qEJ k J)) U d)
  exact (h1.trans (qCohEquivSecH_cohMapF_e k J U _).symm).trans
    ((injSec_flasque (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U) _).symm.trans
      ((congrArg (injSec (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U))
        (flasque_cohMapF_aux (qER J) (G := kX k (A ⧸ J)) (qEFunMap k J) rfl (qEJ_coResHyp k J)
          (res_flasque (qEJ k J)) (qJ_coResHyp k J) (injRes_flasque _) (mono_resη (qEJ k J))
          (resη_exact (qEJ k J)) (res_exact_succ (qEJ k J)) (mono_injη _) (injη_exact _) (injRes_exact _) U
          _)).trans
        (congrArg (fun y => injSec (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U)
          (stratRes (qER J) (kX k (A ⧸ J)) U (0 + 1) y)) hd)))

/-- **The degree-one resolution map is restriction to the stratum points**: on section cohomology it sends
`injSec c` to `injSec_{e⁻¹U}(stratRes (c ∘ restrC))`. -/
theorem qInjSec_resolMap_restr (U : Opens (TopCat.of (AffPt A))) (c : Ext.{0} (freeOpen U) (kX k A) (0 + 1)) :
    (secHMap ((qResolMap k J).f 0) ((qResolMap k J).f 1) ((qResolMap k J).f 2)
        ((qResolMap k J).comm 0 1).symm ((qResolMap k J).comm 1 2).symm U (injSec (kX k A) U c) :
          secH (injRes (kX k (A ⧸ J))).cocomplex ((Opens.map (qER J)).obj U) (0 + 1)) =
      injSec (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U)
        (stratRes (qER J) (kX k (A ⧸ J)) U (0 + 1)
          (c.comp (Ext.mk₀ (restrC (qER J) (AddCommGrpCat.of k))) (add_zero _))) := by
  rw [qInjSec_resolMap]
  exact qEJSec_stratRes k J U _

/-- `stratRes (c ∘ restrC)` is the transfer `cTransfer` of `c` along `e`. -/
theorem qStratRes_restrC (U : Opens (TopCat.of (AffPt A))) (n : ℕ) (c : Ext.{0} (freeOpen U) (kX k A) n) :
    stratRes (qER J) (kX k (A ⧸ J)) U n
        (c.comp (Ext.mk₀ (restrC (qER J) (AddCommGrpCat.of k))) (add_zero n)) = cTransfer k (qER J) U n c := by
  rw [stratRes_eq, extAdj_restrC _ _ (isFiniteClosed_qER J), cTransfer_eq_resZ]

/-- **The degree-one resolution map is the transfer along `e`** on section cohomology. -/
theorem qInjSec_resolMap_cTransfer (U : Opens (TopCat.of (AffPt A))) (c : Ext.{0} (freeOpen U) (kX k A) (0 + 1)) :
    (secHMap ((qResolMap k J).f 0) ((qResolMap k J).f 1) ((qResolMap k J).f 2)
        ((qResolMap k J).comm 0 1).symm ((qResolMap k J).comm 1 2).symm U (injSec (kX k A) U c) :
          secH (injRes (kX k (A ⧸ J))).cocomplex ((Opens.map (qER J)).obj U) (0 + 1)) =
      injSec (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U) (cTransfer k (qER J) U (0 + 1) c) := by
  exact (qInjSec_resolMap_restr k J U c).trans
    (congrArg (injSec (kX k (A ⧸ J)) ((Opens.map (qER J)).obj U)) (qStratRes_restrC k J U (0 + 1) c))

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
