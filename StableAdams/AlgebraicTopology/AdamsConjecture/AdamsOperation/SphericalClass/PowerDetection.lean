module

import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.Conjugation
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalAnalyticSectionPiTwo
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalCompletionUnit
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.AdamsHomologyScalar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare TauCeti
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SimpleRAcyclic TensorProduct StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology.Homotopy

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

/-- A nonzero additive detector on a subgroup of the rationals with values in a
characteristic-zero vector space is injective. The witness need not generate integrally. -/
theorem injective_of_nonzero_rankOne_detector {A M F : Type*} [AddCommGroup A] [AddCommGroup M]
    [Field F] [CharZero F] [Module F M] (e : A →+ ℚ) (he : Function.Injective e)
    (D : A →+ M) (g : A) (hg : D g ≠ 0) : Function.Injective D := by
  apply (injective_iff_map_eq_zero D).2
  intro a ha
  by_contra h
  have h' : e a ≠ 0 := fun z => h (he (z.trans e.map_zero.symm))
  let r := e g / e a
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hr : (r.num : ℚ) / r.den = e g / e a := Rat.num_div_den r
  have eq : r.den • g = r.num • a := by
    apply he
    rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul]
    linarith only [(div_eq_div_iff hden h').mp hr]
  have hz := congrArg D eq
  rw [map_nsmul, map_zsmul, ha, smul_zero, ← Nat.cast_smul_eq_nsmul F] at hz
  exact hg ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast r.den_ne_zero))

private theorem cubical_scalar_degree {X : Type u} [TopologicalSpace X] (f : C(X,X)) (d c : ℕ)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) d = c • 𝟙 _) :
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex (ULift.{u} ℚ)).map (TopCat.ofHom f)) d =
      c • 𝟙 _ := by
  let R := ULift.{u} ℚ
  let e := singularCubicalHomologyIso R (TopCat.of X) d
  apply (cancel_epi e.hom).1
  rw [← singularCubicalHomologyIso_hom_naturality]
  change HomologicalComplex.homologyMap ((singularChains R).map (TopCat.ofHom f)) d = c • 𝟙 _ at h
  rw [h]
  ext y
  exact map_nsmul e.hom.hom c y

/-- Transporting a spherical class along a path preserves its homology image. -/
theorem sphericalWitness_changeBasepoint {X : Type u} [TopologicalSpace X]
    {x y : X} (δ : Path x y) (n : ℕ) (w : HomotopyGroup (Fin (n+2)) X x) :
    HomotopyGroup.cubicalHurewiczHom (ULift.{u} ℚ) (n+1)
      (Additive.ofMul (basepointChange δ (n+2) w)) =
    HomotopyGroup.cubicalHurewiczHom (ULift.{u} ℚ) (n+1) (Additive.ofMul w) := by
  induction w using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, hL⟩ := exists_isPathLift δ γ
    rw [basepointChange_mk δ γ hL]
    exact ConnectedCover.cubicalHurewicz_pathEnd _ δ γ hL

/-- In all degrees at least two, a single nonzero rational spherical class
detects powers on a rank-one homotopy group, including transport along a return path. -/
theorem piEven_power_of_nonzero_hurewicz_generator {X : Type u} [TopologicalSpace X]
    (n : ℕ) (f : C(X,X)) (x : X) (δ : Path (f x) x) (c : ℕ)
    (e : Additive (HomotopyGroup (Fin (n+2)) X x) →+ ℚ) (he : Function.Injective e)
    (g : Additive (HomotopyGroup (Fin (n+2)) X x))
    (hg : HomotopyGroup.cubicalHurewiczHom (ULift.{u} ℚ) (n+1) g ≠ 0)
    (h : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (n+2) = c • 𝟙 _)
    (v : HomotopyGroup (Fin (n+2)) X x) :
    basepointChange δ (n+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ c := by
  let R := ULift.{u} ℚ
  let D := HomotopyGroup.cubicalHurewiczHom (x := x) R (n+1)
  apply Additive.ofMul.injective
  apply injective_of_nonzero_rankOne_detector (F := R) e he D g hg
  have hb (w : HomotopyGroup (Fin (n+2)) X (f x)) :
      D (Additive.ofMul (basepointChange δ (n+2) w)) =
        HomotopyGroup.cubicalHurewiczHom R (n+1) (Additive.ofMul w) :=
    sphericalWitness_changeBasepoint δ n w
  rw [hb]
  have hn := Killing.hurewiczR_naturality R (n := n) f (x := x) rfl (1 ⊗ₜ[ℤ] Additive.ofMul v)
  rw [cubical_scalar_degree f (n+2) c h] at hn
  have hh : hurewiczR R (f x) n (1 ⊗ₜ[ℤ] Additive.ofMul (HomotopyGroup.map f rfl v)) =
      c • hurewiczR R x n (1 ⊗ₜ[ℤ] Additive.ofMul v) := hn.symm
  rw [hurewiczR_tmul, hurewiczR_tmul, one_smul, one_smul] at hh
  rw [SimplyConnectedRComparison.map_eq_sffc01] at hh
  exact hh.trans (D.map_nsmul c (Additive.ofMul v)).symm

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

/-- For the actual rationalized analytic section the remaining input is a single
nonzero spherical class in a rank-one positive even homotopy group. -/
theorem markedHatAn_piEven_power_of_spherical_class (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hJ : J ≠ zv (FinPt.of 1)) (k : ℕ) :
    let A := psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
    let f := (rationalSourceSectionMap A 1 J (zeroRS 1)).hom
    ∀ x (δ : Path (f x) x) (e : Additive (HomotopyGroup (Fin (2*k+2)) _ x) →+ ℚ),
      Function.Injective e → ∀ g : Additive (HomotopyGroup (Fin (2*k+2)) _ x),
      HomotopyGroup.cubicalHurewiczHom (ULift.{1} ℚ) (2*k+1) g ≠ 0 →
      ∀ v : HomotopyGroup (Fin (2*k+2)) _ x,
        basepointChange δ (2*k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ (q ^ (k+1)) := by
  intro A f x δ e he g hg v
  apply piEven_power_of_nonzero_hurewicz_generator (2*k) f x δ _ e he g hg _ v
  apply homologyMap_nsmul_of_nH
  apply nH_singRealMap_nsmul
  have h := hatAn_marked_unary_zero_rational_nH_pow p hpq (k+1) J hJ
    (hatAn_marked_ratCompletionUnit_pos p q hpq 1 J (zeroRS 1) hJ)
  rw [show 2*k+2 = 2*(k+1) by omega]
  exact h

/-- A coordinate and a spherical class at one chosen analytic point suffice
for the power formula at every point and every return path. -/
theorem markedHatAn_piEven_power_of_one_spherical_class (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hJ : J ≠ zv (FinPt.of 1)) (k : ℕ) :
    let A := psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
    let f := (rationalSourceSectionMap A 1 J (zeroRS 1)).hom
    ∀ (b : rationalSourceRealization.obj (((hatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj (zeroRS 1))) (e : Additive (HomotopyGroup (Fin (2*k+2)) _ b) →+ ℚ), Function.Injective e →
      ∀ g : Additive (HomotopyGroup (Fin (2*k+2)) _ b),
      HomotopyGroup.cubicalHurewiczHom (ULift.{1} ℚ) (2*k+1) g ≠ 0 →
      ∀ x (δ : Path (f x) x) (v : HomotopyGroup (Fin (2*k+2)) _ x),
        basepointChange δ (2*k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ (q ^ (k+1)) := by
  intro A f b e he g hg x δ v
  let Z := rationalSourceRealization.obj (((hatAn p (wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj (zeroRS 1))
  let _ : SimplyConnectedSpace Z :=
    (markedHatAn_rationalSection_sc_piTwoTorsionFree p q hpq 1 J (zeroRS 1)).1
  let γ := PathConnectedSpace.somePath (X := Z) b x
  let t := (basepointChangeMulEquiv γ (2*k+2)).toAdditive
  apply markedHatAn_piEven_power_of_spherical_class p q hpq J hJ k x δ
    (e.comp t.symm.toAddMonoidHom) (he.comp t.symm.injective) (t g) _ v
  exact fun hz => hg ((sphericalWitness_changeBasepoint γ (2*k) g.toMul).symm.trans hz)

end StableAdams.RankOneFiberDegree
