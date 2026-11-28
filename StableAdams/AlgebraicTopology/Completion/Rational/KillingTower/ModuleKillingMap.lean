module

public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Killing maps onto Eilenberg–Mac Lane modules

Over a field `K`:

* `homProj C k : C_k ⟶ H_k(C)`, a linear extension of `homologyπ` along `iCycles`; it kills the
  boundaries (`d_homProj`);
* `toShift C k : C ⟶ H_k(C)[k]`, the chain map with component `homProj` in degree `k`; it induces
  an isomorphism on `H_k` (`isIso_homologyMap_toShift`);
* **`dkKillMap G k : G ⟶ Γ(H_k(N G)[k])`** for a simplicial `K`-module `G`, the Dold–Kan adjoint of
  `toShift`; **`isIso_homologyMap_dkKillMap`**: it induces an isomorphism on `H_k`. The target
  `emModule (H_k(N G)) k` has Moore homology concentrated in degree `k` (`isZero_emHomology`).
-/

open CategoryTheory Limits AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SimplicialModel

variable {K : Type u} [Field K]

section Chain

variable (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)

lemma dk_iCycles_injective : Function.Injective (C.iCycles k).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- A left inverse of the inclusion of cycles. -/
def dkCycRetract : C.X k →ₗ[K] C.cycles k :=
  ((C.iCycles k).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (dk_iCycles_injective C k))).choose

lemma dkCycRetract_iCycles (z : C.cycles k) : dkCycRetract C k ((C.iCycles k).hom z) = z :=
  LinearMap.congr_fun ((C.iCycles k).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (dk_iCycles_injective C k))).choose_spec z

/-- A linear extension of `homologyπ` along `iCycles`. -/
def homProj : C.X k ⟶ C.homology k := ModuleCat.ofHom ((C.homologyπ k).hom ∘ₗ dkCycRetract C k)

lemma iCycles_homProj : C.iCycles k ≫ homProj C k = C.homologyπ k := by
  ext z
  change (C.homologyπ k).hom (dkCycRetract C k ((C.iCycles k).hom z)) = _
  rw [dkCycRetract_iCycles]

lemma d_homProj : C.d (k + 1) k ≫ homProj C k = 0 := by
  rw [← C.toCycles_i (k + 1) k, Category.assoc, iCycles_homProj, C.toCycles_comp_homologyπ]

/-- The chain map `C ⟶ H_k(C)[k]`. -/
def toShift : C ⟶ shiftV (C.homology k) k :=
  HomologicalComplex.mkHomToSingle (homProj C k) fun i hi => by
    obtain rfl : i = k + 1 := hi.symm
    exact d_homProj C k

lemma toShift_homology :
    HomologicalComplex.homologyMap (toShift C k) k ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) k (C.homology k)).hom =
        𝟙 _ := by
  rw [← cancel_epi (C.homologyπ k), HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc, toShift,
    HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    iCycles_homProj, Category.comp_id]

/-- **`toShift` is an isomorphism on `H_k`.** -/
theorem isIso_homologyMap_toShift :
    IsIso (HomologicalComplex.homologyMap (toShift C k) k) := by
  have h : HomologicalComplex.homologyMap (toShift C k) k =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) k (C.homology k)).inv := by
    rw [← Category.comp_id (HomologicalComplex.homologyMap (toShift C k) k), ← Iso.hom_inv_id
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) k (C.homology k)),
      ← Category.assoc, toShift_homology, Category.id_comp]
  rw [h]
  infer_instance

end Chain

section Simplicial

variable (G : SimplicialObject (ModuleCat.{u} K)) (k : ℕ)

/-- **The killing map** `G ⟶ Γ(H_k(N G)[k])`. -/
def dkKillMap : G ⟶ emModule ((moore G).homology k) k :=
  (CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction.homEquiv G _) (toShift (moore G) k)

lemma dkKillMap_counit : (normalizedMooreComplex (ModuleCat.{u} K)).map (dkKillMap G k) ≫
    CategoryTheory.Abelian.DoldKan.equivalence.counit.app (shiftV ((moore G).homology k) k) =
      toShift (moore G) k := by
  have := CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction.homEquiv_counit
    (X := G) (Y := shiftV ((moore G).homology k) k) (g := dkKillMap G k)
  exact this.symm.trans (Equiv.symm_apply_apply _ _)

/-- **The killing map is an isomorphism on `H_k`.** -/
theorem isIso_homologyMap_dkKillMap :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} K)).map (dkKillMap G k)) k) := by
  have e := dkKillMap_counit G k
  have hc : IsIso (HomologicalComplex.homologyMap
      (CategoryTheory.Abelian.DoldKan.equivalence.counit.app
        (shiftV ((moore G).homology k) k)) k) := inferInstance
  have h2 : IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} K)).map (dkKillMap G k) ≫
        CategoryTheory.Abelian.DoldKan.equivalence.counit.app
          (shiftV ((moore G).homology k) k)) k) := by
    rw [e]
    exact isIso_homologyMap_toShift _ k
  have h3 := (HomologicalComplex.homologyMap_comp
    ((normalizedMooreComplex (ModuleCat.{u} K)).map (dkKillMap G k))
    (CategoryTheory.Abelian.DoldKan.equivalence.counit.app (shiftV ((moore G).homology k) k)) k)
  have h4 : IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} K)).map (dkKillMap G k)) k ≫
        HomologicalComplex.homologyMap (CategoryTheory.Abelian.DoldKan.equivalence.counit.app
          (shiftV ((moore G).homology k) k)) k) := h3 ▸ h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc h4

end Simplicial

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
