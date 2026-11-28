module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Generator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generator values toward the left structure map of the `cotLevelIso` coordinates

* `lu_spec`, `whR_spec`: Topology `relπ_leftUnitor` and `relπ_whiskerRight`, restated in the monoidal
  structure of `SymmetricSpectrum` (the left unitor of `∧_𝕊` is the action `sm` on generators);
* `one_right` (Day calculus): the right unit law of `𝕊` on Day units; `act_one`: the action of the unit
  spectrum is the multiplication of `𝕊`; `unit_fz`, `ordCast0`;
* **`lam0_adj`**: `λ₀' = λ₀ ≫ (F₀S⁰ ≅ 𝕊)` on its generator is `t1 = toSmashPowOne C : C ⟶ C^{∧1} = 𝕊_1`
  (Topology `lam`/`structCoord`, `seqStructure_natural`, `adj0_homEquiv_freeZeroUnitIso`).

Toward `σ1 Z m = (t1 ▷ Z_m) ≫ actionAt Z 1 m` (`σ1` is the retained structure map of
`forgetSeq Z` up to the label cast `ordCast m`); that identification is not yet proved here.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SigmaStruct

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.SymStab RelSmash ModLim
open scoped DayFunctor

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

set_option maxHeartbeats 1000000 in
/-- Topology `relπ_leftUnitor`, stated in the monoidal structure of `SymmetricSpectrum`. -/
lemma lu_spec (M : SymmetricSpectrum) :
    relπ 𝕊 (𝟙_ SymmetricSpectrum) M ≫ (λ_ M).hom.hom = sm 𝕊 M.X := relπ_leftUnitor 𝕊 M

set_option maxHeartbeats 1000000 in
/-- Topology `relπ_whiskerRight`, stated in the monoidal structure of `SymmetricSpectrum`. -/
lemma whR_spec {E E' : SymmetricSpectrum} (f : E ⟶ E') (D : SymmetricSpectrum) :
    relπ 𝕊 E D ≫ (f ▷ D).hom = (f.hom ▷ D.X) ≫ relπ 𝕊 E' D := relπ_whiskerRight 𝕊 f D

/-- The right unit law of `𝕊` on Day units. -/
lemma one_right (x : FiniteBijection) {A : PointedSSet.{0}} (t : A ⟶ SymmetricSequence.sphere.functor.obj x) :
    (t ⊗ₘ s1) ≫ (DayFunctor.η 𝕊 𝕊).app (x, 𝟙_ FiniteBijection) ≫
        (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊).natTrans.app (x ⊗ 𝟙_ FiniteBijection) =
      (ρ_ A).hom ≫ t ≫ SymmetricSequence.sphere.functor.map (ρ_ x).inv := by
  have e1 := congrArg (fun φ => φ.natTrans.app (x ⊗ 𝟙_ FiniteBijection)) (MonObj.mul_one 𝕊)
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at e1
  have e2 := DayFunctor.η_app_comp_whiskerLeft_natTrans_app 𝕊 (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊)
    x (𝟙_ FiniteBijection)
  have e3 := DayFunctor.whiskerLeft_ν_comp_η_app_comp_rightUnitor_hom_natTrans_app 𝕊 x
  have key : SymmetricSequence.sphere.functor.obj x ◁ s1 ≫ (DayFunctor.η 𝕊 𝕊).app (x, 𝟙_ FiniteBijection) ≫
      (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊).natTrans.app (x ⊗ 𝟙_ FiniteBijection) =
      (ρ_ _).hom ≫ SymmetricSequence.sphere.functor.map (ρ_ x).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% e2, e1, e3]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, key, rightUnitor_naturality_assoc]

lemma act_one (p q : ℕ) :
    actionAt (𝟙_ SymmetricSpectrum) p q =
      (DayFunctor.η 𝕊 𝕊).app (𝔪 p, 𝔪 q) ≫ (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊).natTrans.app (𝔪 p ⊗ 𝔪 q) := rfl

lemma unit_fz :
    (freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0}) ≫ freeZeroUnitIso.hom.hom.natTrans.app (𝔪 0) = s1 := by
  have h := adj0_homEquiv_freeZeroUnitIso
  rw [Adjunction.homEquiv_unit, ev0_ε] at h
  exact h

lemma ordCast0 : (ρ_ (𝔪 1)).inv ≫ ordCast 0 = 𝟙 _ :=
  FiniteBijection.hom_ext fun _ => Subsingleton.elim _ _

lemma lam0_b :
    (toSmashPowOne C ⊗ₘ (freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0})) ≫
        (Sph 1 ◁ freeZeroUnitIso.hom.hom.natTrans.app (𝔪 0)) = toSmashPowOne C ⊗ₘ s1 :=
  (congrArg ((toSmashPowOne C ⊗ₘ (freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0})) ≫ ·)
    (id_tensorHom _ _).symm).trans ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _) unit_fz))

lemma lam0_c :
    (toSmashPowOne C ⊗ₘ s1) ≫ seqStructure (𝟙_ SymmetricSpectrum) 0 = (ρ_ C).hom ≫ toSmashPowOne C := by
  have hr := one_right (𝔪 1) (toSmashPowOne C)
  have e : (toSmashPowOne C ⊗ₘ s1) ≫ seqStructure (𝟙_ SymmetricSpectrum) 0 =
      ((toSmashPowOne C ⊗ₘ s1) ≫ (DayFunctor.η 𝕊 𝕊).app (𝔪 1, 𝟙_ FiniteBijection) ≫
        (MonObj.mul : 𝕊 ⊗ 𝕊 ⟶ 𝕊).natTrans.app (𝔪 1 ⊗ 𝟙_ FiniteBijection)) ≫
          SymmetricSequence.sphere.functor.map (ordCast 0) := (Category.assoc _ _ _).symm
  have f : ((ρ_ C).hom ≫ toSmashPowOne C ≫ SymmetricSequence.sphere.functor.map (ρ_ (𝔪 1)).inv) ≫
      SymmetricSequence.sphere.functor.map (ordCast 0) = (ρ_ C).hom ≫ toSmashPowOne C := by
    have hm : SymmetricSequence.sphere.functor.map (ρ_ (𝔪 1)).inv ≫
        SymmetricSequence.sphere.functor.map (ordCast 0) = 𝟙 _ :=
      (CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg _ ordCast0).trans
        (CategoryTheory.Functor.map_id _ _))
    rw [Category.assoc, Category.assoc, hm, Category.comp_id]
  exact e.trans ((congrArg (· ≫ SymmetricSequence.sphere.functor.map (ordCast 0)) hr).trans f)

/-- **`λ₀' : F_1C ⟶ 𝕊` on its generator is `t1 : C ⟶ C^{∧1}`.** -/
lemma lam0_adj :
    (freeSpectrumAdj (0 + 1)).homEquiv _ _ (lam 0 ≫ freeZeroUnitIso.hom) = toSmashPowOne C := by
  rw [Adjunction.homEquiv_naturality_right, lam, Equiv.apply_symm_apply, structCoord]
  have hs := seqStructure_natural freeZeroUnitIso.hom 0
  have ha : ((toSmashPowOne C ⊗ₘ (freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0})) ≫
      seqStructure ((freeSpectrum 0).obj (𝟙_ PointedSSet.{0})) 0) ≫
        freeZeroUnitIso.hom.hom.natTrans.app (𝔪 (0 + 1)) = (ρ_ C).hom ≫ toSmashPowOne C :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ seqStructure (𝟙_ SymmetricSpectrum) 0) lam0_b).trans lam0_c)))
  exact (Category.assoc _ _ _).trans ((congrArg ((ρ_ C).inv ≫ ·) ha).trans (Iso.inv_hom_id_assoc _ _))

end StableAdams.ConnectiveComplexKTheory.SymStab.SigmaStruct
