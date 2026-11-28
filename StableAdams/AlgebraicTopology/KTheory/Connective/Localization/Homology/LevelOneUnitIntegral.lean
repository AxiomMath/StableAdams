module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZero
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.LevelOneUnit
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.Unit
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.Flat
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral localization of the level-one units, with integer coefficients

* **`sLocZu_of_RP`**: a map with `H_n(f; ℤ_(p))` an isomorphism has `H_n(f; ℤ)` (coefficients `ULift ℤ`) an
  `SP(p)`-localization;
* `eZ`, `cZ`, **`cZ_natural`**: the coefficient change `ULift ℤ ≅ ℤ` on homology, natural in maps;
* **`sLocZc_of_RP`**: the same conclusion with the integer coefficients `Zc` used by the criterion;
* **`sLoc_unitV_pU`**: for `A` with every rank fibre of `A(𝟏)` good, `H_q` of the corrected `𝒫_p` unit at level one
  is an `SP(p)`-localization with integer coefficients, in every degree.
-/

open CategoryTheory Limits Opposite Simplicial TensorProduct StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare
  StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.IntegralCoeff StableAdams.ArithmeticFractureSquare.FlatCoeff StableAdams.ArithmeticFractureSquare.SerreLocal
  StableAdams.ConnectiveComplexKTheory.HomologicalFibre

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

private theorem hasCoproductsModZ :
    ∀ J : Type, HasColimitsOfShape (Discrete J) (ModuleCat.{0} ℤ) := fun _ => inferInstance

attribute [local instance] hasCoproductsModZ

/-- **A `ℤ_(p)`-homology isomorphism is an integral `SP(p)`-localization** (coefficients `ULift ℤ`). -/
theorem sLocZu_of_RP {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (h : IsIso (SSet.homologyMap f (ModuleCat.of (RP.{0} p) (RP.{0} p)) n)) :
    (∀ a, (SSet.homologyMap f Zu n).hom a = 0 → ∃ s ∈ ArithmeticFracture.SP p, s • a = 0) ∧
      ∀ b, ∃ s ∈ ArithmeticFracture.SP p, ∃ a, s • b = (SSet.homologyMap f Zu n).hom a := by
  have := isIso_bAbs (RP.{0} p) X n
  have := isIso_bAbs (RP.{0} p) Y n
  have e := bAbs_naturality (RP.{0} p) f n
  have hT : IsIso ((tensR (RP.{0} p)).map (SSet.homologyMap f Zu n)) := by
    have h' : (tensR (RP.{0} p)).map (SSet.homologyMap f Zu n) =
        (bAbs (RP.{0} p) X n ≫ SSet.homologyMap f _ n) ≫ inv (bAbs (RP.{0} p) Y n) := by
      rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h']
    infer_instance
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 hT
  have h2 := lTensor_bijective_congr (B := LocalizationCalculus.R (ArithmeticFracture.SP p))
    (hB := OreLocalization.instModuleOfIsScalarTower) AddEquiv.ulift _ hb
  obtain ⟨hk, hs⟩ := torsion_of_lTensor (ArithmeticFracture.SP p) _ h2
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨s, hs', h⟩ := hk a ha
    exact ⟨s, hs', (int_smul_eq_zsmul _ s a).symm.trans h⟩
  · obtain ⟨s, hs', a, h⟩ := hs b
    exact ⟨s, hs', a, (int_smul_eq_zsmul _ s b).symm.trans h⟩

/-- The coefficient isomorphism `ULift ℤ ≅ ℤ`. -/
def eZ : Zu.{0} ≅ Zc := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso

/-- The induced isomorphism on homology. -/
def cZ (X : SSet.{0}) (n : ℕ) : X.homology Zu n ≅ X.homology Zc n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eZ).app X)

theorem cZ_natural {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f Zu n ≫ (cZ Y n).hom = (cZ X n).hom ≫ SSet.homologyMap f Zc n := by
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eZ.hom).naturality f

/-- **A `ℤ_(p)`-homology isomorphism is an integral `SP(p)`-localization** (integer coefficients `Zc`). -/
theorem sLocZc_of_RP {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ)
    (h : IsIso (SSet.homologyMap f (ModuleCat.of (RP.{0} p) (RP.{0} p)) n)) :
    (∀ a, (SSet.homologyMap f Zc n).hom a = 0 → ∃ s ∈ ArithmeticFracture.SP p, s • a = 0) ∧
      ∀ b, ∃ s ∈ ArithmeticFracture.SP p, ∃ a, s • b = (SSet.homologyMap f Zc n).hom a := by
  obtain ⟨hk, hs⟩ := sLocZu_of_RP p f n h
  let eX := (cZ X n).toLinearEquiv
  let eY := (cZ Y n).toLinearEquiv
  have hc : ∀ a, (SSet.homologyMap f Zc n).hom (eX a) = eY ((SSet.homologyMap f Zu n).hom a) := fun a =>
    (ConcreteCategory.congr_hom (cZ_natural f n) a).symm
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨s, hsS, h0⟩ := hk (eX.symm a) (by
      apply eY.injective
      rw [← hc, LinearEquiv.apply_symm_apply, ha, map_zero])
    refine ⟨s, hsS, ?_⟩
    have := congrArg eX h0
    rwa [map_zsmul, LinearEquiv.apply_symm_apply, map_zero] at this
  · obtain ⟨s, hsS, a, h0⟩ := hs (eY.symm b)
    refine ⟨s, hsS, eX a, ?_⟩
    rw [hc, ← h0, map_zsmul, LinearEquiv.apply_symm_apply]

/-- **The corrected `𝒫_p` unit at level one is an integral `SP(p)`-localization in every degree.** -/
theorem sLoc_unitV_pU {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}} (r : A ⟶ gammaSpace M)
    (hG : ∀ w, HasGoodFib (fib r (FinPt.of 1) w)) (q : ℕ) :
    (∀ a, (SSet.homologyMap (PtSSet.toSSet.map ((locUnitV r (varthetaNat p)).hom.app (FinPt.of 1))) Zc q).hom a = 0 →
        ∃ s ∈ ArithmeticFracture.SP p, s • a = 0) ∧
      ∀ b, ∃ s ∈ ArithmeticFracture.SP p, ∃ a, s • b =
        (SSet.homologyMap (PtSSet.toSSet.map ((locUnitV r (varthetaNat p)).hom.app (FinPt.of 1))) Zc q).hom a :=
  sLocZc_of_RP p _ q (isIso_homology_RP_unitV p r hG q)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
