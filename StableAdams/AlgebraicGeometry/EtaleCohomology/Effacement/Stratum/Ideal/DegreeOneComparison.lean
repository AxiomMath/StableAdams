/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.ClosedQuotient
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiberStalk
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.Algebra.MvPolynomial
public import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPointsRestriction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.StalkBijective
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.GoodLocusPoint
public import StableAdams.Topology.Sheaves.Leray.ShiftPullback
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.StalkBijective
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree-one comparison along an ideal stratum

For a finite curve family `G'`, an ideal `I ⊆ ℂ[x₁, …, x_m]`, the stratum `i : V(I) ⟶ ℂ^m` (`idealIncl`) and
`ρ = idealRho G' I` (with `σ ∘ e = i ∘ ρ` definitionally for `e = qER (idealJ G' I)`):
* **`idealROnePush`** `R¹ σ_* k ⟶ i_*(R¹ ρ_* k)` and its adjoint **`idealROnePull`** `i^*(R¹ σ_* k) ⟶ R¹ ρ_* k`;
* `idealROnePush_classToR`, **`idealROnePush_genClassToR`**: on classes the comparison is the transfer along `e`;
* `idealFibreIso`, `idealRFibreClass1`, `idealRFibreClass1_extRes`, `idealRFibreClass1_cTransfer`;
* **`idealROnePushStalk_bijective`**, **`idealROnePullStalk_bijective`**: these stalk maps are bijective at every
  `z ∈ V(I)` with small contractible neighbourhoods in the Serre locus of `ρ`.

This generalises the degree-one comparison from the hypersurface stratum to every ideal stratum. The original `x₀`, `σ` and all
components of `σ⁻¹ V(I)` are kept.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The inclusion of an ideal stratum. -/
abbrev idealIncl {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) : TopCat.of (idealW I) ⟶ TopCat.of (Fin m → ℂ) :=
  zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I)

theorem isClosed_idealW {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) : IsClosed (idealW I) := by
  have : idealW I = ⋂ f ∈ I, {z : Fin m → ℂ | MvPolynomial.eval z f = 0} := by
    ext z
    simp [idealW]
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const

/-- **The fibre homeomorphism** `ρ⁻¹{z} ≅ σ⁻¹{z}` of an ideal stratum. -/
def idealFibreIso {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (I : Ideal (MvPolynomial (Fin m) ℂ)) (z : idealW I) :
    TopCat.of (idealRho G' I ⁻¹' ({z} : Set (idealW I))) ≅
      TopCat.of (curveSigma G' ⁻¹' ({(zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I)) z} : Set (Fin m → ℂ))) :=
  @asIso _ _ _ _ (gFib (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
    (idealRho_sq G' I) z)
    (isIso_gFib (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
      (idealRho_sq G' I) (idealE G' I) (idealE_val G' I) z)

variable (k : Type) [Field k] {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (I : Ideal (MvPolynomial (Fin m) ℂ))

instance additive_pushF_idealIncl : (pushF (idealIncl I)).Additive :=
  additive_pushforward (idealIncl I)

lemma isFiniteClosed_idealIncl : IsFiniteClosed (idealIncl I) :=
  isFiniteClosed_of_isClosedEmbedding (isClosed_idealW I).isClosedEmbedding_subtypeVal

instance preservesHomology_pushF_idealIncl : (pushF (idealIncl I)).PreservesHomology :=
  preservesHomology_pushforward _ (isFiniteClosed_idealIncl I)

instance preservesFiniteLimits_pushF_idealIncl : PreservesFiniteLimits (pushF (idealIncl I)) :=
  (pushF (idealIncl I)).preservesFiniteLimits_of_preservesHomology

/-- The complex `i_*(ρ_* J)`. -/
abbrev idealRhoJ : CochainComplex (OSh (TopCat.of (Fin m → ℂ))) ℕ :=
  ((pushF (idealIncl I)).mapHomologicalComplex _).obj (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))

lemma idealRTarget_η :
    pushη (curveSigma G') (qEJη k (idealJ G' I)) ≫ 𝟙 _ =
      𝟙 _ ≫ (pushF (idealIncl I)).map (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I)))) := by
  rw [Category.comp_id, Category.id_comp]
  change (pushF (curveSigma G')).map (qEJη k (idealJ G' I)) =
    (pushF (curveSigma G')).map ((oPush (qER (idealJ G' I))).map (injη (kX k (A ⧸ idealJ G' I))))
  congr 1

/-- **The identification `R¹(σ_*(e_* J)) ⟶ R¹(i_*(ρ_* J))`.** -/
def idealRTarget :
    TwoRow.rOne (pushCx (curveSigma G') (qEJ k (idealJ G' I)).cocomplex) (pushη (curveSigma G') (qEJη k (idealJ G' I)))
        (pushη_d (curveSigma G') (qEJη k (idealJ G' I)) (qEJη_d k (idealJ G' I))) ⟶
      TwoRow.rOne (idealRhoJ k G' I) ((pushF (idealIncl I)).map (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I)))))
        (mapη_d (pushF (idealIncl I)) (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I))) _
          (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I)))) :=
  rOneMap _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (idealRTarget_η k G' I)
    ((Category.comp_id _).trans (((pushCx_d (curveSigma G') (qEJ k (idealJ G' I)).cocomplex 0).trans
      (congrArg (pushF (idealIncl I)).map (pushCx_d (idealRho G' I) (injRes (kX k (A ⧸ idealJ G' I))).cocomplex 0)).symm).trans
        (Category.id_comp _).symm))
    ((Category.comp_id _).trans (((pushCx_d (curveSigma G') (qEJ k (idealJ G' I)).cocomplex 1).trans
      (congrArg (pushF (idealIncl I)).map (pushCx_d (idealRho G' I) (injRes (kX k (A ⧸ idealJ G' I))).cocomplex 1)).symm).trans
        (Category.id_comp _).symm))

/-- **The degree-one comparison** `R¹ σ_* k ⟶ i_*(R¹ ρ_* k)`. -/
def idealROnePush :
    genR (curveSigma G') (kX k A) ⟶ (oPush (idealIncl I)).obj (genR (idealRho G' I) (kX k (A ⧸ idealJ G' I))) :=
  qROneHom k G' (idealJ G' I) ≫ idealRTarget k G' I ≫
    rOneToMap (pushF (idealIncl I)) (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))
      (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I))))
      (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I)))

/-- **Its adjoint** `i^*(R¹ σ_* k) ⟶ R¹ ρ_* k`. -/
def idealROnePull :
    (oPull (idealIncl I)).obj (genR (curveSigma G') (kX k A)) ⟶ genR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) :=
  ((oAdj (idealIncl I)).homEquiv _ _).symm (idealROnePush k G' I)

/-- **The germ formula of the degree-one comparison** on section-cohomology classes. -/
theorem idealROnePush_classToR (W : Opens (TopCat.of (Fin m → ℂ)))
    (x : secH (genP (curveSigma G') (kX k A)) W 1) :
    (idealROnePush k G' I).hom.app (op W)
        (classToR (genP (curveSigma G') (kX k A)) (pushη (curveSigma G') (injη (kX k A)))
          (genη_d (curveSigma G') (kX k A)) W x) =
      classToR (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))
        (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I))))
        (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I))) ((Opens.map (idealIncl I)).obj W)
        (secHMap (P := pushCx (curveSigma G') (qEJ k (idealJ G' I)).cocomplex) (P' := idealRhoJ k G' I) (𝟙 _) (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (((pushCx_d (curveSigma G') (qEJ k (idealJ G' I)).cocomplex 0).trans
            (congrArg (pushF (idealIncl I)).map
              (pushCx_d (idealRho G' I) (injRes (kX k (A ⧸ idealJ G' I))).cocomplex 0)).symm).trans
                (Category.id_comp _).symm))
          ((Category.comp_id _).trans (((pushCx_d (curveSigma G') (qEJ k (idealJ G' I)).cocomplex 1).trans
            (congrArg (pushF (idealIncl I)).map
              (pushCx_d (idealRho G' I) (injRes (kX k (A ⧸ idealJ G' I))).cocomplex 1)).symm).trans
                (Category.id_comp _).symm)) W
          (secHMap ((pushF (curveSigma G')).map ((qResolMap k (idealJ G' I)).f 0))
            ((pushF (curveSigma G')).map ((qResolMap k (idealJ G' I)).f 1))
            ((pushF (curveSigma G')).map ((qResolMap k (idealJ G' I)).f 2))
            ((congrArg (· ≫ _) (pushCx_d (curveSigma G') _ 0)).trans (((pushF (curveSigma G')).map_comp _ _).symm.trans
              ((congrArg (pushF (curveSigma G')).map ((qResolMap k (idealJ G' I)).comm 0 1).symm).trans
                (((pushF (curveSigma G')).map_comp _ _).trans
                  (congrArg (_ ≫ ·) (pushCx_d (curveSigma G') _ 0).symm)))))
            ((congrArg (· ≫ _) (pushCx_d (curveSigma G') _ 1)).trans (((pushF (curveSigma G')).map_comp _ _).symm.trans
              ((congrArg (pushF (curveSigma G')).map ((qResolMap k (idealJ G' I)).comm 1 2).symm).trans
                (((pushF (curveSigma G')).map_comp _ _).trans
                  (congrArg (_ ≫ ·) (pushCx_d (curveSigma G') _ 1).symm))))) W x)) := by
  change (rOneToMap (pushF (idealIncl I)) (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))
      (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I))))
      (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I)))).hom.app (op W) ((idealRTarget k G' I).hom.app (op W)
    ((qROneHom k G' (idealJ G' I)).hom.app (op W) (classToR _ _ _ W x))) = _
  refine (congrArg (fun t => (rOneToMap (pushF (idealIncl I)) (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))
      (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I))))
      (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I)))).hom.app (op W) ((idealRTarget k G' I).hom.app (op W) t))
    (classToR_rOneMap _ _ _ _ _ _ _ _ _ _ _ W x)).trans ?_
  refine (congrArg (fun t => (rOneToMap (pushF (idealIncl I)) (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))
      (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I))))
      (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I)))).hom.app (op W) t)
    (classToR_rOneMap _ _ _ _ _ _ _ _ _ _ _ W _)).trans ?_
  exact classToR_rOneToMap (idealIncl I) (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I))) _ _ W _



/-- The transfer of `c` along `e`, as a class on the restricted points over `i⁻¹W`. -/
def idealRTransfer (W : Opens (TopCat.of (Fin m → ℂ)))
    (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj W)) (kX k A) 1) :
    Ext.{0} (freeOpen ((Opens.map (idealRho G' I)).obj ((Opens.map (idealIncl I)).obj W))) (kX k (A ⧸ idealJ G' I)) 1 :=
  cTransfer k (qER (idealJ G' I)) ((Opens.map (curveSigma G')).obj W) (0 + 1) c

set_option maxHeartbeats 1600000 in
/-- **The degree-one comparison on classes is the transfer along `e`.** -/
theorem idealROnePush_genClassToR (W : Opens (TopCat.of (Fin m → ℂ)))
    (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj W)) (kX k A) 1) :
    (idealROnePush k G' I).hom.app (op W) (genClassToR (curveSigma G') (kX k A) W c) =
      genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) ((Opens.map (idealIncl I)).obj W)
        (idealRTransfer k G' I W c) := by
  unfold idealRTransfer
  change (idealROnePush k G' I).hom.app (op W) (classToR (genP (curveSigma G') (kX k A))
      (pushη (curveSigma G') (injη (kX k A))) (genη_d (curveSigma G') (kX k A)) W
      ((secHPushEquiv (curveSigma G') (injRes (kX k A)).cocomplex W 1).symm
        (injSec (kX k A) ((Opens.map (curveSigma G')).obj W) c))) =
    classToR (genP (idealRho G' I) (kX k (A ⧸ idealJ G' I)))
      (pushη (idealRho G' I) (injη (kX k (A ⧸ idealJ G' I))))
      (genη_d (idealRho G' I) (kX k (A ⧸ idealJ G' I))) ((Opens.map (idealIncl I)).obj W)
      ((secHPushEquiv (idealRho G' I) (injRes (kX k (A ⧸ idealJ G' I))).cocomplex ((Opens.map (idealIncl I)).obj W) 1).symm
        (injSec (kX k (A ⧸ idealJ G' I)) ((Opens.map (idealRho G' I)).obj ((Opens.map (idealIncl I)).obj W))
          (cTransfer k (qER (idealJ G' I)) ((Opens.map (curveSigma G')).obj W) (0 + 1) c)))
  obtain ⟨x, hx⟩ : ∃ x, secHPushEquiv (curveSigma G') (injRes (kX k A)).cocomplex W 1 x =
      injSec (kX k A) ((Opens.map (curveSigma G')).obj W) c :=
    ⟨_, AddEquiv.apply_symm_apply _ _⟩
  erw [← qInjSec_resolMap_cTransfer k (idealJ G' I) ((Opens.map (curveSigma G')).obj W) c]
  rw [← hx, AddEquiv.symm_apply_apply]
  rw [idealROnePush_classToR]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    refine (AddEquiv.eq_symm_apply _).2 ?_
    erw [secHPushEquiv_mk (curveSigma G') (injRes (kX k A)).cocomplex W 0 b]
    erw [secHPushEquiv_mk]
    rfl

/-- **The degree-one fibre class for `ρ`** at `z ∈ V`. -/
def idealRFibreClass1 (V : Opens (TopCat.of (idealW I))) {z : idealW I} (hz : z ∈ V)
    (c : Ext.{0} (freeOpen ((Opens.map (idealRho G' I)).obj V)) (kX k (A ⧸ idealJ G' I)) 1) :
    ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (idealRho G' I ⁻¹' ({z} : Set (idealW I))))) (0 + 1) :=
  ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (idealRho G' I) (Set.singleton_subset_iff.2 hz))) (0 + 1)
    (affPtConstExtEquivSucc k ((Opens.map (idealRho G' I)).obj V) 0 c)

/-- Naturality of the degree-one fibre class. -/
lemma idealRFibreClass1_extRes {V' V : Opens (TopCat.of (idealW I))} (h : V' ≤ V) {z : idealW I} (hz : z ∈ V')
    (c : Ext.{0} (freeOpen ((Opens.map (idealRho G' I)).obj V)) (kX k (A ⧸ idealJ G' I)) 1) :
    idealRFibreClass1 k G' I V' hz (extRes ((Opens.map (idealRho G' I)).monotone h) c) =
      idealRFibreClass1 k G' I V (h hz) c := by
  have e1 : affPtConstExtEquivSucc k ((Opens.map (idealRho G' I)).obj V') 0
      (extRes ((Opens.map (idealRho G' I)).monotone h) c) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp (homOfLE ((Opens.map (idealRho G' I)).monotone h)))) (0 + 1)
        (affPtConstExtEquivSucc k ((Opens.map (idealRho G' I)).obj V) 0 c) :=
    affPtConstExtEquivSucc_natural k (homOfLE ((Opens.map (idealRho G' I)).monotone h)) 0 c
  exact (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (idealRho G' I) (Set.singleton_subset_iff.2 hz)))
    (0 + 1)) e1).trans (hmap_map_comp k _ _ _ _).symm

/-- **The fibre class of the transfer of `c` is the fibre class of `c`**, along the fibre homeomorphism. -/
lemma idealRFibreClass1_cTransfer (W : Opens (TopCat.of (Fin m → ℂ))) {z : idealW I} (hz : (idealIncl I) z ∈ W)
    (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj W)) (kX k A) 1) :
    idealRFibreClass1 k G' I ((Opens.map (idealIncl I)).obj W) (show z ∈ (Opens.map (idealIncl I)).obj W from hz)
        (idealRTransfer k G' I W c) =
      ConstCoh.Hmap k (TopCat.toSSet.map (idealFibreIso G' I z).hom) (0 + 1) (fibreClass k G' W hz c) := by
  unfold idealRFibreClass1 fibreClass idealRTransfer
  have e := affPtConstExtEquivSucc_pull k (qER (idealJ G' I)) ((Opens.map (curveSigma G')).obj W) 0 c
  have hc : dirIncl (idealRho G' I) (Set.singleton_subset_iff.2 (show z ∈ (Opens.map (idealIncl I)).obj W from hz)) ≫
      restrMap (qER (idealJ G' I)) ((Opens.map (curveSigma G')).obj W) =
      (idealFibreIso G' I z).hom ≫ dirIncl (curveSigma G') (Set.singleton_subset_iff.2 hz) := by
    ext x
    rfl
  exact (congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (idealRho G' I)
    (Set.singleton_subset_iff.2 (show z ∈ (Opens.map (idealIncl I)).obj W from hz)))) (0 + 1)) e).trans
    (Hmap_comp_eq k (0 + 1) _ _ _ _ hc _)

variable {k G' I}

set_option maxHeartbeats 1600000 in
/-- **Degree-one stalk bijectivity of the comparison on the Serre locus of the stratum.** -/
theorem idealROnePushStalk_bijective (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    {D : Set (idealW I)}
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D)))
    (z : idealW I) (hbasis : ∀ W' : Opens (TopCat.of (idealW I)), z ∈ W' → ∃ V' : Opens (TopCat.of (idealW I)),
      z ∈ V' ∧ V' ≤ W' ∧ (V' : Set (idealW I)) ⊆ D ∧ ContractibleSpace (V' : Set (idealW I))) :
    Function.Bijective (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (idealIncl I)
        (genR.{0} (idealRho G' I) (kX k (A ⧸ idealJ G' I))).obj z ∘
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((idealIncl I) z)).map (idealROnePush k G' I).hom) := by
  set Rρ := genR.{0} (idealRho G' I) (kX k (A ⧸ idealJ G' I)) with hRρ
  set Rσ := genR.{0} (curveSigma G') (kX k A) with hRσ
  have hfibinj : ∀ V' : Opens (TopCat.of (idealW I)), (V' : Set (idealW I)) ⊆ D →
      ContractibleSpace (V' : Set (idealW I)) → ∀ hz' : z ∈ V', Function.Injective (idealRFibreClass1 k G' I V' hz') :=
    fun V' hV'O hc hz' => by
      have : ContractibleSpace (V' : Set (idealW I)) := hc
      exact (serreOn_fibre_bijective' (idealRho G' I) k (0 + 1) hS (V' : Set (idealW I)) hV'O hz').1.comp
        (affPtConstExtEquivSucc k ((Opens.map (idealRho G' I)).obj V') 0).injective
  have hiso := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map (idealFibreIso G' I z).hom) (0 + 1)
  set T := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((idealIncl I) z)).map (idealROnePush k G' I).hom ≫
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (idealIncl I) Rρ.obj z with hT
  have hTgerm : ∀ (W : Opens (TopCat.of (Fin m → ℂ))) (hzW : (idealIncl I) z ∈ W) (s : Rσ.obj.obj (op W)),
      T (TopCat.Presheaf.germ Rσ.obj W ((idealIncl I) z) hzW s) =
        TopCat.Presheaf.germ Rρ.obj ((Opens.map (idealIncl I)).obj W) z hzW ((idealROnePush k G' I).hom.app (op W) s) :=
    fun W hzW s => pushStalk_germ_gen (idealIncl I) (idealROnePush k G' I) z W hzW s
  -- every germ of `R¹ σ_* k` at `i z` is the germ of a class
  have hclass : ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (X := TopCat.of (Fin m → ℂ)) Rσ.obj ((idealIncl I) z), ∃ (W : Opens (TopCat.of (Fin m → ℂ)))
      (hzW : (idealIncl I) z ∈ W) (c : Ext.{0} (freeOpen ((Opens.map (curveSigma G')).obj W)) (kX k A) 1),
      t = TopCat.Presheaf.germ Rσ.obj W ((idealIncl I) z) hzW (genClassToR (curveSigma G') (kX k A) W c) := by
    intro t
    obtain ⟨W, hzW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Rσ.obj t
    obtain ⟨W', hW'W, hzW', c, hc⟩ := genClassToR_locally_surjective (curveSigma G') (kX k A) W s ((idealIncl I) z) hzW
    refine ⟨W', hzW', c, ?_⟩
    rw [hc, TopCat.Presheaf.germ_res_apply]
  change Function.Bijective T
  constructor
  · -- injectivity
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨W, hzW, c, rfl⟩ := hclass t
    rw [hTgerm, idealROnePush_genClassToR] at ht
    set c' := idealRTransfer k G' I W c with hc'
    have ht' : TopCat.Presheaf.germ Rρ.obj ((Opens.map (idealIncl I)).obj W) z hzW
        (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) ((Opens.map (idealIncl I)).obj W) c') =
        TopCat.Presheaf.germ Rρ.obj ((Opens.map (idealIncl I)).obj W) z hzW 0 := by rw [map_zero]; exact ht
    obtain ⟨V0, hzV0, i0, j0, e0⟩ := TopCat.Presheaf.germ_eq Rρ.obj z hzW hzW _ _ ht'
    rw [map_zero] at e0
    have hV0 : genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V0
        (extRes ((Opens.map (idealRho G' I)).monotone (leOfHom i0)) c') = 0 := by
      rw [genClassToR_natural]
      exact e0
    obtain ⟨V1, hV1V0, hzV1, hc1⟩ :=
      genClassToR_locally_injective (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V0 _ hV0 z hzV0
    have h00 : idealRFibreClass1 k G' I V1 hzV1 0 = 0 := by
      unfold idealRFibreClass1
      rw [map_zero]
      exact map_zero _
    have hzero : idealRFibreClass1 k G' I ((Opens.map (idealIncl I)).obj W) hzW c' = 0 :=
      (idealRFibreClass1_extRes k G' I (leOfHom i0) hzV0 c').symm.trans
        ((idealRFibreClass1_extRes k G' I hV1V0 hzV1 _).symm.trans
          ((congrArg (idealRFibreClass1 k G' I V1 hzV1) hc1).trans h00))
    rw [hc', idealRFibreClass1_cTransfer k G' I W hzW c] at hzero
    have hf : fibreClass k G' W hzW c = 0 := hiso.1 (hzero.trans (map_zero _).symm)
    exact (germ_genClassToR_eq_zero_iff k hG' hH hcov W hzW c).2 hf
  · -- surjectivity
    intro g
    obtain ⟨U, hzU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq Rρ.obj g
    obtain ⟨U', hU'U, hzU', c'', hc''⟩ :=
      genClassToR_locally_surjective (idealRho G' I) (kX k (A ⧸ idealJ G' I)) U r z hzU
    obtain ⟨e', he'⟩ := hiso.2 (idealRFibreClass1 k G' I U' hzU' c'')
    obtain ⟨W, hzW, c, hc⟩ := fibreClass_surjective k hG' hH hcov ((idealIncl I) z) e'
    obtain ⟨V', hzV', hV'le, hV'O, hcon⟩ := hbasis (U' ⊓ (Opens.map (idealIncl I)).obj W) ⟨hzU', hzW⟩
    have hVU : V' ≤ U' := hV'le.trans inf_le_left
    have hVW : V' ≤ (Opens.map (idealIncl I)).obj W := hV'le.trans inf_le_right
    have heq : extRes ((Opens.map (idealRho G' I)).monotone hVW) (idealRTransfer k G' I W c) =
        extRes ((Opens.map (idealRho G' I)).monotone hVU) c'' := by
      apply hfibinj V' hV'O hcon hzV'
      exact (idealRFibreClass1_extRes k G' I hVW hzV' _).trans ((idealRFibreClass1_cTransfer k G' I W hzW c).trans
        ((congrArg (ConstCoh.Hmap k (TopCat.toSSet.map (idealFibreIso G' I z).hom) (0 + 1)) hc).trans
          (he'.trans (idealRFibreClass1_extRes k G' I hVU hzV' c'').symm)))
    refine ⟨TopCat.Presheaf.germ Rσ.obj W ((idealIncl I) z) hzW (genClassToR (curveSigma G') (kX k A) W c), ?_⟩
    refine (hTgerm W hzW _).trans ?_
    refine (congrArg (TopCat.Presheaf.germ Rρ.obj ((Opens.map (idealIncl I)).obj W) z hzW)
      (idealROnePush_genClassToR k G' I W c)).trans ?_
    refine (TopCat.Presheaf.germ_res_apply Rρ.obj (homOfLE hVW) z hzV' _).symm.trans ?_
    refine (congrArg (TopCat.Presheaf.germ Rρ.obj V' z hzV')
      (genClassToR_natural (idealRho G' I) (kX k (A ⧸ idealJ G' I)) hVW (idealRTransfer k G' I W c))).symm.trans ?_
    refine (congrArg (fun y => TopCat.Presheaf.germ Rρ.obj V' z hzV'
      (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V' y)) heq).trans ?_
    refine (congrArg (TopCat.Presheaf.germ Rρ.obj V' z hzV')
      (genClassToR_natural (idealRho G' I) (kX k (A ⧸ idealJ G' I)) hVU c'')).trans ?_
    refine (TopCat.Presheaf.germ_res_apply Rρ.obj (homOfLE hVU) z hzV' _).trans ?_
    refine (congrArg (TopCat.Presheaf.germ Rρ.obj U' z hzU') hc'').trans ?_
    exact TopCat.Presheaf.germ_res_apply Rρ.obj (homOfLE hU'U) z hzU' r

/-- **The degree-one stalk map of `i^*(R¹ σ_* k) ⟶ R¹ ρ_* k` is bijective on the Serre locus of the stratum.** -/
theorem idealROnePullStalk_bijective (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    {D : Set (idealW I)}
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D)))
    (z : idealW I) (hbasis : ∀ W' : Opens (TopCat.of (idealW I)), z ∈ W' → ∃ V' : Opens (TopCat.of (idealW I)),
      z ∈ V' ∧ V' ≤ W' ∧ (V' : Set (idealW I)) ⊆ D ∧ ContractibleSpace (V' : Set (idealW I))) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (idealROnePull k G' I).hom) :=
  (pullStalk_bijective_iff_gen (idealIncl I) (idealROnePush k G' I) z).2
    (idealROnePushStalk_bijective hG' hH hcov hS z hbasis)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
