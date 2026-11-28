module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChainsNaturality
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.LocalCoefficientHomology
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.TwistedChainsNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the second-page identification

For Kan fibrations `p : X ⟶ Y`, `p' : X' ⟶ Y'` and a commutative square `φ ≫ p' = p ≫ g`:

* `baseFilteredHom`: the normalized chain map of `φ` preserves the base filtrations, so it is a
  filtered chain map and induces maps `Emap` on all pages;
* `hcMap`: the map induced on the concrete homology `Hc` by a chain map;
* `firstPageTwisted_naturality`: `E¹_{a,a+b} ≅ C_a(Y; H_b(p))` carries `Emap` to `twistedMapX`;
* `secondPageEquiv_naturality`: `E²_{a,a+b} ≅ H_a(Y; H_b(p))` carries `Emap` to the map
  induced by the twisted chain map `twistedChainsMap`;
* `hcEquivHomology`: the concrete homology `Hc C n` is Mathlib's `C.homology n`, naturally.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.FieldDuality

/-! ### Concrete homology of a chain map -/

section HcMap

variable {R : Type u} [Ring R] {C D E' : ChainComplex (ModuleCat.{u} R) ℕ}

lemma chainMap_map_cycle (f : C ⟶ D) {n : ℕ} {x : C.X n} (hx : dO C n x = 0) :
    dO D n ((f.f n).hom x) = 0 := by
  rw [dO, chain_comm_apply f n (n - 1) x]
  exact (congrArg (f.f (n - 1)).hom hx).trans (map_zero _)

/-- The map `Hₙ(C) → Hₙ(D)` of concrete homologies induced by a chain map. -/
noncomputable def hcMap (f : C ⟶ D) (n : ℕ) : Hc C n →ₗ[R] Hc D n :=
  Submodule.mapQ _ _ (((f.f n).hom).restrict fun _ hx =>
      LinearMap.mem_ker.mpr (chainMap_map_cycle f (LinearMap.mem_ker.mp hx))) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨(f.f (n + 1)).hom y, (chain_comm_apply f (n + 1) n y).trans (congrArg _ hy)⟩)

lemma hcMap_hcls (f : C ⟶ D) {n : ℕ} (x : C.X n) (hx : dO C n x = 0) :
    hcMap f n (hcls x hx) = hcls ((f.f n).hom x) (chainMap_map_cycle f hx) := rfl

lemma hcMap_mk (f : C ⟶ D) {n : ℕ} (x : LinearMap.ker (dO C n)) :
    hcMap f n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(f.f n).hom x, LinearMap.mem_ker.mpr
        (chainMap_map_cycle f (LinearMap.mem_ker.mp x.2))⟩ := rfl

lemma hcMap_id (n : ℕ) : hcMap (𝟙 C) n = LinearMap.id := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

lemma hcMap_comp (f : C ⟶ D) (f' : D ⟶ E') (n : ℕ) :
    hcMap (f ≫ f') n = hcMap f' n ∘ₗ hcMap f n := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rfl

end HcMap

/-! ### Concrete homology is Mathlib's homology -/

section Mathlib

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)

/-- Cycles of the concrete homology as Mathlib cycles. -/
noncomputable def kerToCycles (n : ℕ) : ModuleCat.of R (LinearMap.ker (dO C n)) ⟶ C.cycles n :=
  C.liftCycles (ModuleCat.ofHom (LinearMap.ker (dO C n)).subtype) (n - 1) (down_next' n) (by
    ext x
    exact x.2)

lemma iCycles_kerToCycles (n : ℕ) (x : LinearMap.ker (dO C n)) :
    (C.iCycles n).hom ((kerToCycles C n).hom x) = x :=
  congrArg (fun φ : ModuleCat.of R (LinearMap.ker (dO C n)) ⟶ C.X n => φ.hom x)
    (C.liftCycles_i (ModuleCat.ofHom (LinearMap.ker (dO C n)).subtype) (n - 1) (down_next' n)
      (by ext x; exact x.2))

lemma ker_kerToCycles_homologyπ (n : ℕ) :
    LinearMap.ker (kerToCycles C n ≫ C.homologyπ n).hom =
      (LinearMap.range (dI C n)).comap (LinearMap.ker (dO C n)).subtype := by
  ext x
  rw [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply, homologyπ_eq_zero_iff',
    iCycles_kerToCycles]
  rfl

/-- **The concrete homology `Hc C n = ker d / im d` is Mathlib's `C.homology n`.** -/
noncomputable def hcEquivHomology (n : ℕ) : Hc C n ≃ₗ[R] C.homology n :=
  (Submodule.quotEquivOfEq _ _ (ker_kerToCycles_homologyπ C n).symm).trans
    ((kerToCycles C n ≫ C.homologyπ n).hom.quotKerEquivOfSurjective (by
      intro h
      obtain ⟨z, rfl⟩ := homologyπ_surjective' C n h
      have hz : dO C n ((C.iCycles n).hom z) = 0 := by
        have hd := congrArg (fun φ => ModuleCat.Hom.hom φ z) (C.iCycles_d n (n - 1))
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at hd
        exact hd
      refine ⟨⟨(C.iCycles n).hom z, hz⟩, ?_⟩
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      congr 1
      apply iCycles_injective'
      rw [iCycles_kerToCycles]))

lemma hcEquivHomology_mk (n : ℕ) (x : LinearMap.ker (dO C n)) :
    hcEquivHomology C n (Submodule.Quotient.mk x) =
      (C.homologyπ n).hom ((kerToCycles C n).hom x) := rfl

variable {C} {D : ChainComplex (ModuleCat.{u} R) ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- **`hcEquivHomology` is natural**: it carries `hcMap f` to Mathlib's `homologyMap f`. -/
theorem hcEquivHomology_naturality (f : C ⟶ D) (n : ℕ) (h : Hc C n) :
    hcEquivHomology D n (hcMap f n h) =
      (HomologicalComplex.homologyMap f n).hom (hcEquivHomology C n h) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [hcMap_mk, hcEquivHomology_mk, hcEquivHomology_mk]
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ ((kerToCycles C n).hom x))
    (HomologicalComplex.homologyπ_naturality f n)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
  rw [h1]
  congr 1
  apply iCycles_injective'
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ ((kerToCycles C n).hom x))
    (HomologicalComplex.cyclesMap_i f n)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h2
  rw [iCycles_kerToCycles, h2, iCycles_kerToCycles]

end Mathlib

variable (R : Type u) [CommRing R]

/-! ### The filtered chain map of a map of fibrations -/

section Natural

variable {X Y X' Y' : SSet.{u}} (p : X ⟶ Y) (p' : X' ⟶ Y') (φ : X ⟶ X') (g : Y ⟶ Y')
  (w : φ ≫ p' = p ≫ g)

/-- **A map of fibrations over a base map is a filtered chain map** of the base filtrations:
the normalized chain map of `φ`. -/
noncomputable def baseFilteredHom : FilteredHom (baseFiltration p R) (baseFiltration p' R) where
  φ := normalizedChainComplexMap φ (ModuleCat.of R R)
  mem a n x hx := map_mem_filtration_base R p p' φ g w a n x hx

lemma baseFilteredHom_φ :
    (baseFilteredHom R p p' φ g w).φ = normalizedChainComplexMap φ (ModuleCat.of R R) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma homologyEquiv_baseHRelMap (a n : ℕ) (y : HRel (baseFiltration p R) a ((a : ℤ) - 1) n) :
    homologyEquiv (baseFiltration p' R) a ((a : ℤ) - 1) n
        ((baseFilteredHom R p p' φ g w).HRelMap a ((a : ℤ) - 1) n y) =
      (HomologicalComplex.homologyMap (baseGrMap R p p' φ g w a) n).hom
        (homologyEquiv (baseFiltration p R) a ((a : ℤ) - 1) n y) := by
  obtain ⟨x, hx, rfl⟩ := hcl_surjective (baseFiltration p R) y
  rw [FilteredHom.HRelMap_hcl]
  simp only [homologyEquiv, LinearEquiv.ofBijective_apply]
  rw [toMathlibHomology_hcl, toMathlibHomology_hcl]
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ
    ((cycMap (baseFiltration p R) a ((a : ℤ) - 1) n).hom ⟨x, hx⟩))
    (HomologicalComplex.homologyπ_naturality (baseGrMap R p p' φ g w a) n)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
  rw [h]
  congr 1
  apply iCycles_injective'
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ
    ((cycMap (baseFiltration p R) a ((a : ℤ) - 1) n).hom ⟨x, hx⟩))
    (HomologicalComplex.cyclesMap_i (baseGrMap R p p' φ g w a) n)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h2
  rw [iCycles_cycMap, h2, iCycles_cycMap]
  rfl

/-- The map `baseGrHomologyMap` of the graded homology naturality is the map `HRelMap` induced by
the filtered chain map on `H(F_a/F_{a-1})`. -/
theorem baseGrHomologyMap_eq_HRelMap (a n : ℕ) :
    baseGrHomologyMap R p p' φ g w a n =
      (baseFilteredHom R p p' φ g w).HRelMap a ((a : ℤ) - 1) n := by
  refine LinearMap.ext fun (y : HRel (baseFiltration p R) a ((a : ℤ) - 1) n) => ?_
  exact (LinearEquiv.symm_apply_eq _).2 (homologyEquiv_baseHRelMap R p p' φ g w a n y).symm

variable [Fibration p] [Fibration p']

open Classical in
/-- **The first-page identification is natural**: `E¹_{a,a+b} ≅ C_a(Y; H_b(p; R))` carries the
map `Emap` induced by `φ` to the map of twisted chains. -/
theorem firstPageTwisted_naturality (a b : ℕ) (e : E (baseFiltration p R) 0 (a : ℤ) (a + b)) :
    firstPageTwisted R p' a b ((baseFilteredHom R p p' φ g w).Emap 0 a (a + b) e) =
      twistedMapX R b p p' φ g w a (firstPageTwisted R p a b e) := by
  change gradedHomologyEquiv p' R a b
      (firstPageEquiv (baseFiltration p' R) a (a + b)
        ((baseFilteredHom R p p' φ g w).Emap 0 a (a + b) e)) =
    twistedMapX R b p p' φ g w a (gradedHomologyEquiv p R a b
      (firstPageEquiv (baseFiltration p R) a (a + b) e))
  rw [FilteredHom.firstPageEquiv_natural, ← baseGrHomologyMap_eq_HRelMap]
  exact LinearMap.congr_fun (gradedHomologyEquiv_naturality_twisted R p p' φ g w a b) _

/-- **The second-page identification is natural**: `E²_{a,a+b} ≅ H_a(Y; H_b(p; R))` carries the
map `Emap` induced by `φ` on `E²` to the map induced on homology by the twisted chain map. -/
theorem secondPageEquiv_naturality (a b : ℕ) (x : E (baseFiltration p R) 1 (a : ℤ) (a + b)) :
    secondPageEquiv R p' a b ((baseFilteredHom R p p' φ g w).Emap 1 a (a + b) x) =
      hcMap (twistedChainsMap R b p p' φ g w) a (secondPageEquiv R p a b x) := by
  obtain ⟨y, hy, rfl⟩ := mkE_surjective _ x
  have key := firstPageTwisted_naturality R p p' φ g w a b
    (mkE _ y (Zr_anti _ (by omega) _ _ hy))
  exact congrArg Submodule.Quotient.mk (Subtype.ext key)

end Natural

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
