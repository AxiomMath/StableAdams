module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Boundary
public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
public import Mathlib.Algebra.Category.Grp.Zero
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology of the canonical stage spheres, in every integer degree

For a commutative ring `A` and the native `HA`, `H_i(E; A) = π_i(HA ∧ QE)`
(`StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec.H`). For every `q : ℤ` and the canonical cofibrant sphere `sph q`
(`StableAdams.AlgebraicPermutativeCategories.CoefProduct.sph q = F_{n₀(q)} S^{s₀(q)+2}`):

* **`sphShiftEquiv`**: `H_i(sph q; K) ≃+ H_{i-q}(sph 0; K)` for every monoid `K`, through
  `hat : H_i(E; K) ≃ π_i([QK] ⊗ [QE])`, `sphIso q : S q ≅ [sph q]` in the monoidal stable homotopy
  category `H`, and the actual suspension isomorphisms `σ` along `θ q : S (q + 1) ≅ L ⊗ S q`; the integer
  induction runs in both directions, so all negative shifts are included;
* **`sph0UnitEquiv`**: `H_j(sph 0; K) ≃+ H_j(𝕊; K)` along the stable equivalence `sphereW : F₂S² ⟶ 𝕊`;
* **`unitHomology_subsingleton`**: `H_j(𝕊; A) = 0` for `j ≠ 0`, from `π_j HA = 0`
  (`coefficientTruePi_isZero`); **`unitHomologyEquiv`**: `H_0(𝕊; A) ≃+ A` (`uIso` and chart);
* **`sph_homology_subsingleton`**: `H_i(sph q; A) = 0` for `i ≠ q`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.GammaSpaceHomotopyTheory.Spectrum (stableN0 stableS0)

/-! ### The suspension isomorphism in `H`, additively -/

/-- The actual suspension `σ : π_i X → π_{i+1}(L ⊗ X)` as an additive equivalence. -/
def σE (i : ℤ) (X : Ho.H) : piH i X ≃+ piH (i + 1) (hoD.L ⊗ X) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (σ i) (fun a b => by
      obtain ⟨X0, rfl⟩ : ∃ X0, X = ob X0 := ⟨_, rfl⟩
      exact ext_add_right 1 i (i + 1) (by omega) _ X0 ιH a b))
    (σ_bijective i X)

/-- `π_i` of an isomorphism of `H`, additively. -/
def pE (i : ℤ) {Y Y' : Ho.H} (e : Y ≅ Y') : piH i Y ≃+ piH i Y' :=
  AddEquiv.ofBijective (pmap i e.hom) (pmap_iso_bijective i e)

/-- Change of degree along an equality. -/
def degE {i i' : ℤ} (h : i = i') (Y : Ho.H) : piH i Y ≃+ piH i' Y := by subst h; exact AddEquiv.refl _

/-- **One sphere step**: `π_{i+1}(M ⊗ S (q+1)) ≃+ π_i(M ⊗ S q)`, through `θ q` and `σ`. -/
def stepE (i q : ℤ) (M : Ho.H) : piH (i + 1) (M ⊗ hoD.S (q + 1)) ≃+ piH i (M ⊗ hoD.S q) :=
  (pE (i + 1) (whiskerLeftIso M (hoD.θ q) ≪≫ (α_ M hoD.L (hoD.S q)).symm ≪≫
      whiskerRightIso (β_ M hoD.L) (hoD.S q) ≪≫ α_ hoD.L M (hoD.S q))).trans (σE i (M ⊗ hoD.S q)).symm

/-- **The sphere-family shift in `H`, every `q : ℤ`**: `π_i(M ⊗ S q) ≃+ π_{i-q}(M ⊗ S 0)`. -/
theorem shift_nonempty (M : Ho.H) (q : ℤ) :
    ∀ i : ℤ, Nonempty (piH i (M ⊗ hoD.S q) ≃+ piH (i - q) (M ⊗ hoD.S 0)) := by
  induction q using Int.induction_on with
  | zero => exact fun i => ⟨degE (by omega) _⟩
  | succ q ih =>
    intro i
    obtain ⟨e⟩ := ih (i - 1)
    exact ⟨((degE (by omega : i = i - 1 + 1) _).trans (stepE (i - 1) q M)).trans
      (e.trans (degE (by omega) _))⟩
  | pred q ih =>
    intro i
    obtain ⟨e⟩ := ih (i + 1)
    have hq : -(q : ℤ) - 1 + 1 = -(q : ℤ) := by omega
    exact ⟨((stepE i (-(q : ℤ) - 1) M).symm.trans
      ((pE (i + 1) (whiskerLeftIso M (eqToIso (congrArg hoD.S hq)))).trans e)).trans (degE (by omega) _)⟩

/-! ### Homology of `sph q` against `sph 0` -/

variable (K : SymmetricSpectrum) [MonObj K]

/-- `hat`, additively: `H_i(E; K) ≃+ π_i([QK] ⊗ [QE])`. -/
def hatE (i : ℤ) (E : SymmetricSpectrum) : Hom.hom K i E ≃+ piH i (ob (Hom.Kq K) ⊗ ob (Hom.Kq E)) :=
  ((Hom.sc K i E).symm.trans (Φ0 i (Hom.CE K E)).symm).trans (pE i (μI (Hom.Kq K) (Hom.Kq E)).symm)

/-- The stage sphere as a cofibrant spectrum. -/
abbrev sphC (q : ℤ) : CofSp := Fc (stableN0 q) (sphK (stableS0 q + 2) (𝟙_ PointedSSet.{0}))

/-- `[Q(sph q)] ≅ S q` in `H`: the replacement arrow, then `sphIso q`. -/
def qsphIso (q : ℤ) : ob (Hom.Kq (sph q)) ≅ hoD.S q :=
  isoOfW (X := Hom.Kq (sph q)) (Y := sphC q) (cofRepπ.app (sph q)) (q_WOmega _) ≪≫ (sphIso q).symm

/-- **`H_i(sph q; K) ≃+ H_{i-q}(sph 0; K)`, every `q : ℤ`.** -/
theorem sphShiftEquiv (q i : ℤ) : Nonempty (Hom.hom K i (sph q) ≃+ Hom.hom K (i - q) (sph 0)) := by
  obtain ⟨e⟩ := shift_nonempty (ob (Hom.Kq K)) q i
  exact ⟨(((hatE K i (sph q)).trans (pE i (whiskerLeftIso _ (qsphIso q)))).trans e).trans
    ((pE (i - q) (whiskerLeftIso _ (qsphIso 0))).symm.trans (hatE K (i - q) (sph 0)).symm)⟩

/-- **`H_j(sph 0; K) ≃+ H_j(𝕊; K)`** along the stable equivalence `sphereW : F₂S² ⟶ 𝕊`. -/
def sph0UnitEquiv (j : ℤ) : Hom.hom K j (sph 0) ≃+ Hom.hom K j (𝟙_ SymmetricSpectrum) :=
  AddEquiv.ofBijective (Hom.hmapAdd K j sphereW)
    (Hom.trueGroups_bij _ (whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant _) (cofRep_cofibrant _) _
      (CofBdry.cofRep_map_WOmega sphereW sphereW_WOmega)) j)

/-! ### The unit, with coefficients in `HA` -/

variable (A : Type) [CommRing A]

/-- `H_j(𝕊; K) ≃+ π_j K` along `K ◁ q_𝟙` and the right unitor (as in `uIso`). -/
def unitTrueEquiv (j : ℤ) : Hom.hom K j (𝟙_ SymmetricSpectrum) ≃+ ((trueGroups j).obj K : Type) :=
  (AddEquiv.ofBijective ((trueGroups j).map (K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum))).hom
    (Hom.trueGroups_bij _ (whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant _) isCof_unit _ (q_WOmega _))
      j)).trans ((trueGroups j).mapIso (ρ_ K)).addCommGroupIsoToAddEquiv

/-- **`H_j(𝕊; A) = 0` for `j ≠ 0`.** -/
theorem unitHomology_subsingleton (j : ℤ) (hj : j ≠ 0) : Subsingleton (Spec.H A j (𝟙_ SymmetricSpectrum)) := by
  have hz := StableAdams.EilenbergMacLaneRingSpectrum.coefficientTruePi_isZero A j hj
  refine ⟨fun x y => (unitTrueEquiv (Spec.HA A) j).injective ?_⟩
  have : Subsingleton ((trueGroups j).obj (Spec.HA A) : Type) :=
    AddCommGrpCat.isZero_iff_subsingleton.1 hz
  exact Subsingleton.elim _ _

/-- **`H_0(𝕊; A) ≃+ A`**, `uIso` followed by the chart `Coef HA ≃+* A`. -/
def unitHomologyEquiv : Spec.H A 0 (𝟙_ SymmetricSpectrum) ≃+ A :=
  (Hom.uIso (Spec.HA A)).trans (StableAdams.EilenbergMacLanePiZero.coefficientRingEquiv A).toAddEquiv

/-- The unit class goes to `1 ∈ A`. -/
theorem unitHomologyEquiv_hunit : unitHomologyEquiv A (Hom.hunit (Spec.HA A)) = 1 := Spec.chart_hunit A

/-! ### The spheres -/

/-- **`H_i(sph q; A) = 0` for `i ≠ q`, every `q : ℤ`.** -/
theorem sph_homology_subsingleton (q i : ℤ) (h : i ≠ q) : Subsingleton (Spec.H A i (sph q)) := by
  obtain ⟨e⟩ := sphShiftEquiv (Spec.HA A) q i
  have := unitHomology_subsingleton A (i - q) (by omega)
  exact ⟨fun x y => e.injective ((sph0UnitEquiv (Spec.HA A) (i - q)).injective (Subsingleton.elim _ _))⟩

end StableAdams.PLocalPicardGroup.InvertibleSpectra
