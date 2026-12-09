module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.Cofibrant
import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.SecondVariableShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.HomotopyGroupActionAdditive
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology of stably trivial cofibrant spectra, and the inclusion into the derived cofiber

* `cofRep_map_WOmega`: `cofRep` preserves stable equivalences;
* **`hom_isZero_of_weak`**: `H_i(X; K) = 0` for every cofibrant `X` with `X ⟶ 0` a stable equivalence
  (`zero_cof`, `whiskerLeft_WOmega_of_cof_arbitrary`, `isZero_trueGroups_zero`);
* `incl f = attachedBase (Qf) : QE' ⟶ C(Qf)`: for `f : E ⟶ E'`, the inclusion into the actual derived
  cofiber `C(Qf) = qcof f`;
* `σinv_zero`: the inverse shift `σinv` sends `0` to `0`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone
open scoped ZeroObject

attribute [local instance] stableModelStructure

variable (K : SymmetricSpectrum) [MonObj K]

omit [MonObj K] in
theorem cofRep_map_WOmega {X Y : SymmetricSpectrum} (w : X ⟶ Y) (hw : WOmega w) : WOmega (cofRep.map w) := by
  have h := cofRepπ.naturality w
  apply WOmega.of_postcomp _ (cofRepπ.app Y) (q_WOmega Y)
  rw [show cofRep.map w ≫ cofRepπ.app Y = cofRepπ.app X ≫ w from h]
  exact WOmega.comp_mem _ _ (q_WOmega X) hw

omit [MonObj K] in
theorem tg_zero_K (q : ℤ) : IsZero ((trueGroups q).obj (K ⊗ (0 : SymmetricSpectrum))) := by
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorLeft K) :=
    (ihom.adjunction K).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hI : IsZero (K ⊗ (0 : SymmetricSpectrum)) :=
    (IsInitial.isInitialObj (tensorLeft K) _ (isZero_zero SymmetricSpectrum).isInitial).isZero
  exact (isZero_trueGroups_zero q).of_iso ((trueGroups q).mapIso (hI.iso (isZero_zero _)))

omit [MonObj K] in
/-- `H_i(X; K) = 0` for every cofibrant `X` with `X ⟶ 0` a stable equivalence. -/
theorem hom_isZero_of_weak (q : ℤ) {X : SymmetricSpectrum} (_hX : genI.rlp.llp (initial.to X))
    (hw : WOmega (0 : X ⟶ (0 : SymmetricSpectrum))) : IsZero ((trueGroups q).obj (K ⊗ cofRep.obj X)) := by
  have h1 : WOmega (cofRep.map (0 : X ⟶ (0 : SymmetricSpectrum)) ≫ cofRepπ.app 0) :=
    WOmega.comp_mem _ _ (cofRep_map_WOmega _ hw) (q_WOmega _)
  have h2 : WOmega (K ◁ (cofRep.map (0 : X ⟶ (0 : SymmetricSpectrum)) ≫ cofRepπ.app 0)) :=
    whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant X) zero_cof _ h1
  have hb := Hom.trueGroups_bij _ h2 q
  have : IsIso ((trueGroups q).map (K ◁ (cofRep.map (0 : X ⟶ (0 : SymmetricSpectrum)) ≫ cofRepπ.app 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  exact (tg_zero_K K q).of_iso (asIso ((trueGroups q).map (K ◁ (cofRep.map (0 : X ⟶ (0 : SymmetricSpectrum)) ≫
    cofRepπ.app 0))))

/-- The inclusion `QE' ⟶ C(Qf)`. -/
abbrev incl {E E' : SymmetricSpectrum} (f : E ⟶ E') : cofRep.obj E' ⟶ qcof f :=
  attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (cofRep.map f)

/-- The zero spectrum as a cofibrant spectrum. -/
abbrev Z0 : CofSp := ⟨(0 : SymmetricSpectrum), zero_cof⟩

theorem σinv_zero (i : ℤ) (X : H) : σinv i X 0 = 0 := by
  have h0 : σ i (0 : piH i X) = 0 := by
    have := σ_zsmul i (0 : ℤ) (0 : piH i X)
    simpa using this
  rw [← h0, σinv_σ]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
