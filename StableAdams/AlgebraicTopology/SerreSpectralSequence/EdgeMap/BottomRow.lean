module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.HomologyZero
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bottom-row edge of the Serre spectral sequence

* `filtration_id_eq_bot`, `rowConcentrated_id`: for the identity fibration of a simplicial set the
  base filtration of `N_*(Y)` is the skeletal filtration, so its spectral sequence is
  concentrated on the bottom row from page two;
* `serreProj R p`: the projection `X ⟶ B` as a filtered chain map from the Serre filtration of
  `p` to that of `𝟙 (Sing B)`; on chains it is `N(Sing p)`;
* `serreBottomRow_bijective`: when every vertex fibre has `H_0 = R` (for instance `B` path
  connected with one path-connected fibre, `isIso_εN_fibre`), the bottom-row comparison
  `E²_{n,0}(p) ⟶ E²_{n,0}(𝟙) ≅ H_n(B; R)` is an isomorphism;
* `serre_bottom_row`: then the map `H_n(X; R) ⟶ H_n(B; R)` induced by `p` has image the permanent
  part `E^∞_{n,0} ⊆ E²_{n,0} ≅ H_n(B; R)` and kernel `F_{n-1} H_n(X; R)`, whose graded pieces are
  the `E^∞_{a, n-a}` with fibre degree `n - a > 0`.
-/

open CategoryTheory Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSingularTransport

variable (R : Type u) [CommRing R]

/-! ### Generic: isomorphisms of complexes on concrete homology -/

lemma hcMap_bijective_of_isIso {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) [IsIso f]
    (n : ℕ) : Function.Bijective (hcMap f n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨hcMap (inv f) n, fun x => ?_, fun x => ?_⟩
  · rw [← LinearMap.comp_apply, ← hcMap_comp, IsIso.hom_inv_id, hcMap_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← hcMap_comp, IsIso.inv_hom_id, hcMap_id, LinearMap.id_apply]

/-! ### The identity fibration -/

section Identity

variable {Y : SSet.{u}}

/-- For the identity fibration the base filtration is the skeletal filtration of `N_*(Y)`:
`F_a N_m = 0` for `a < m`. -/
theorem filtration_id_eq_bot {a : ℤ} {m : ℕ} (h : a < m) : filtration (𝟙 Y) R a m = ⊥ := by
  rw [filtration_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, ⟨k, f, _, y, hk, hy⟩, rfl⟩
  exact (hx ⟨k, by omega, f, y.1, hy.symm⟩).elim

/-- **The spectral sequence of an identity fibration is concentrated on the bottom row from page
two.** -/
theorem rowConcentrated_id : RowConcentrated (baseFiltration (𝟙 Y) R) := by
  intro a m ham e
  refine E_eq_zero_succ (r := 0) (fun e => ?_) e
  rcases lt_or_gt_of_ne ham with h | h
  · obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
    have hx0 : x = 0 := by
      have h1 := hx.1
      change x ∈ filtration (𝟙 Y) R a m at h1
      rw [filtration_id_eq_bot R h] at h1
      exact h1
    subst hx0
    exact (mkE_eq_zero _ _ _).mpr (zero_mem _)
  · exact E_eq_zero_of_gt (baseFiltration_firstQuadrant _ R) h e

instance fibration_id : Fibration (𝟙 Y) := ⟨(fibrations SSet.{u}).id_mem Y⟩

end Identity

/-! ### Over the identity of the base: coefficientwise isomorphisms -/

section OverIdentity

variable {X X' Y : SSet.{u}} (q : X ⟶ Y) [Fibration q] (q' : X' ⟶ Y) [Fibration q']
  (φ : X ⟶ X') (w : φ ≫ q' = q ≫ 𝟙 Y)

open Classical in
omit [Fibration q] [Fibration q'] in
lemma twistedMapX_id_eq (b a : ℕ) :
    twistedMapX R b q q' φ (𝟙 Y) w a =
      DFinsupp.mapRange.linearMap (fun σ : Y.nonDegenerate a =>
        (coefMap R b q q' φ (𝟙 Y) w σ.1).hom) := by
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedMapX, DirectSum.toModule_lof,
    LinearMap.comp_apply]
  erw [gen_of_mem R b q' σ.1 σ.2]
  rw [DFinsupp.mapRange.linearMap_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  exact (DFinsupp.mapRange_single (f := fun σ : Y.nonDegenerate a =>
    (coefMap R b q q' φ (𝟙 Y) w σ.1).hom) (hf := fun _ => map_zero _)).symm

lemma twistedMapX_id_bijective (b a : ℕ)
    (hc : ∀ σ : Y.nonDegenerate a, Function.Bijective (coefMap R b q q' φ (𝟙 Y) w σ.1).hom) :
    Function.Bijective (twistedMapX R b q q' φ (𝟙 Y) w a) := by
  classical
  rw [twistedMapX_id_eq]
  exact (DFinsupp.mapRange.linearEquiv fun σ : Y.nonDegenerate a =>
    LinearEquiv.ofBijective _ (hc σ)).bijective

lemma isIso_twistedChainsMap_id (b : ℕ)
    (hc : ∀ (a : ℕ) (σ : Y.nonDegenerate a),
      Function.Bijective (coefMap R b q q' φ (𝟙 Y) w σ.1).hom) :
    IsIso (twistedChainsMap R b q q' φ (𝟙 Y) w) := by
  have : ∀ a, IsIso ((twistedChainsMap R b q q' φ (𝟙 Y) w).f a) := fun a => by
    change IsIso (ModuleCat.ofHom (twistedMapX R b q q' φ (𝟙 Y) w a))
    exact (LinearEquiv.ofBijective _ (twistedMapX_id_bijective R q q' φ w b a (hc a))).toModuleIso
      |>.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Second pages over the identity of the base**: if every coefficient map is bijective, the
induced map on `E²` is bijective. -/
lemma Emap_one_bijective_of_coef (a b : ℕ)
    (hc : ∀ (a : ℕ) (σ : Y.nonDegenerate a),
      Function.Bijective (coefMap R b q q' φ (𝟙 Y) w σ.1).hom) :
    Function.Bijective ((baseFilteredHom R q q' φ (𝟙 Y) w).Emap 1 a (a + b)) := by
  have := isIso_twistedChainsMap_id R q q' φ w b hc
  have e : (baseFilteredHom R q q' φ (𝟙 Y) w).Emap 1 a (a + b) =
      (secondPageEquiv R q' a b).symm.toLinearMap ∘ₗ
        hcMap (twistedChainsMap R b q q' φ (𝟙 Y) w) a ∘ₗ (secondPageEquiv R q a b).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.eq_symm_apply, secondPageEquiv_naturality]
  rw [e]
  exact (secondPageEquiv R q' a b).symm.bijective.comp
    ((hcMap_bijective_of_isIso R _ a).comp (secondPageEquiv R q a b).bijective)

end OverIdentity

/-! ### The projection of a fibration -/

variable {X B : TopCat.{u}} (p : X ⟶ B)

/-- The base filtration of `𝟙 (Sing B)`: the skeletal filtration of `N_*(Sing B; R)`. -/
abbrev baseSkFiltration (B : TopCat.{u}) : Filtration (singChains R B) :=
  baseFiltration (𝟙 (TopCat.toSSet.obj B)) R

lemma baseSkFiltration_firstQuadrant (B : TopCat.{u}) : FirstQuadrant (baseSkFiltration R B) :=
  baseFiltration_firstQuadrant _ R

/-- **The projection `p` as a filtered chain map** from the Serre filtration of `p` to the
skeletal filtration of `N_*(Sing B)`; on chains it is `N(Sing p)`. -/
def serreProj : FilteredHom (serreFiltration R p) (baseSkFiltration R B) :=
  baseFilteredHom R (TopCat.toSSet.map p) (𝟙 _) (TopCat.toSSet.map p) (𝟙 _) rfl

lemma serreProj_φ :
    (serreProj R p).φ = SSet.normalizedChainComplexMap (TopCat.toSSet.map p) (ModuleCat.of R R) :=
  rfl

/-- The bottom-row comparison `E²_{n,0}(p) ⟶ E²_{n,0}(𝟙) ≅ H_n(B; R)`. -/
abbrev serreBottomRowMap (n : ℕ) : E (serreFiltration R p) 1 (n : ℤ) n →ₗ[R] singH R B n :=
  (serreProj R p).bottomRowMap (baseSkFiltration_firstQuadrant R B) (rowConcentrated_id R) n

variable [Fibration (TopCat.toSSet.map p)]

/-- **If every vertex fibre has `H_0 = R`, the bottom row of `E²` is `H_*(B; R)`**: the
comparison `E²_{n,0}(p) ⟶ H_n(B; R)` is bijective. -/
theorem serreBottomRow_bijective
    (hF : ∀ y : (TopCat.toSSet.obj B) _⦋0⦌,
      IsIso (εN R (fibre (TopCat.toSSet.map p) y : SSet.{u}))) (n : ℕ) :
    Function.Bijective (serreBottomRowMap R p n) := by
  refine (rowEquiv (baseSkFiltration_firstQuadrant R B) (rowConcentrated_id R) n).bijective.comp ?_
  refine Emap_one_bijective_of_coef R (TopCat.toSSet.map p) (𝟙 _) (TopCat.toSSet.map p) rfl n 0
    fun a σ => ?_
  have := hF (vertex0 σ.1)
  exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_nH_zero R _)

/-- **The bottom-row edge** (`localization-serre-homology-filtration`). If every vertex fibre has
`H_0 = R`, the map `H_n(X; R) ⟶ H_n(B; R)` induced by `p` has image the permanent part
`E^∞_{n,0} ⊆ E²_{n,0} ≅ H_n(B; R)` and kernel `F_{n-1}H_n(X; R)`. -/
theorem serre_bottom_row_of_fibres
    (hF : ∀ y : (TopCat.toSSet.obj B) _⦋0⦌,
      IsIso (εN R (fibre (TopCat.toSSet.map p) y : SSet.{u}))) (n : ℕ) :
    Function.Bijective (serreBottomRowMap R p n) ∧
    LinearMap.range ((serreProj R p).Hmap n) =
      (permPart _ (serreFiltration_firstQuadrant R p) n).map (serreBottomRowMap R p n) ∧
    LinearMap.ker ((serreProj R p).Hmap n) = serreFH R p ((n : ℤ) - 1) n :=
  ⟨serreBottomRow_bijective R p hF n,
    (serreProj R p).rowConcentrated_range_ker' (serreFiltration_firstQuadrant R p)
      (baseSkFiltration_firstQuadrant R B) (rowConcentrated_id R) n
      (serreBottomRow_bijective R p hF n)⟩

/-- **The bottom-row edge for a path-connected base with a path-connected fibre.** The map
`p_* : H_n(X; R) ⟶ H_n(B; R)` (induced on chains by `N(Sing p)`) has image the permanent part of
`E²_{n,0} ≅ H_n(B; R)` and kernel `F_{n-1}H_n(X; R)`. -/
theorem serre_bottom_row [PathConnectedSpace B] (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (n : ℕ) :
    (serreProj R p).φ = SSet.normalizedChainComplexMap (TopCat.toSSet.map p) (ModuleCat.of R R) ∧
    Function.Bijective (serreBottomRowMap R p n) ∧
    LinearMap.range ((serreProj R p).Hmap n) =
      (permPart _ (serreFiltration_firstQuadrant R p) n).map (serreBottomRowMap R p n) ∧
    LinearMap.ker ((serreProj R p).Hmap n) = serreFH R p ((n : ℤ) - 1) n :=
  ⟨rfl, serre_bottom_row_of_fibres R p (fun y => isIso_εN_fibre R p b₀ y) n⟩

end StableAdams.ArithmeticFractureSquare.SerreSS
