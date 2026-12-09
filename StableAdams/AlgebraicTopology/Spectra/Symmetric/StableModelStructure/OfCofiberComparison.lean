module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Retracts
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable model structure on symmetric spectra, from the cofiber comparison

Classes: cofibrations `genI.rlp.llp` (projective), fibrations `J.rlp`, weak equivalences `W_Ω`.

* Unconditionally: two-out-of-three and retracts for `W_Ω`, both functorial
  factorizations (small object argument for `I` and for `J`; `genI.rlp ≤ J.rlp ⊓ W_Ω`,
  `J.rlp.llp ≤ genI.rlp.llp ⊓ W_Ω`).
* `CofiberComparisonInput`: the single residual stable input of `R3`, namely that the cofiber comparison
  `E ⊔_{E ×_B *} * ⟶ B` (`cofiberComparison`) of every `J`-injective map lies in `W_Ω`. It is a named
  proposition, not assumed anywhere as true.
* **`rlp_genJ_inf_WOmega_eq`**: given it, `J.rlp ⊓ W_Ω = genI.rlp` (`R3`, arbitrary target, via
  `levelT_of_rlp_genJ_of_cofiberComparison`);
* **`llp_rlp_genJ_eq`**: given it, `J.rlp.llp = genI.rlp.llp ⊓ W_Ω` (retract argument);
* **`stableModel`**: given it, the stable model structure; only the two lifting axioms use the input.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- The residual stable input of `R3`: cofiber comparisons of `J`-injective maps are stable
equivalences. -/
def CofiberComparisonInput : Prop :=
  ∀ {E B : SymmetricSpectrum} (q : E ⟶ B), J.rlp q → WOmega (cofiberComparison q)

/-- Level weak maps are stable equivalences. -/
theorem WOmega_of_levelW {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : levelW f) : WOmega f :=
  fun Z hZ _ _ => injLevel_map_invariance Z hZ f hf

/-- `I`-injectives are `J`-injective stable equivalences. -/
theorem rlp_genI_le_rlp_genJ_inf_WOmega : genI.rlp ≤ J.rlp ⊓ WOmega := fun _ _ q hq =>
  ⟨rlp_genJ_of_levelT q ((rlp_genI_iff q).1 hq), WOmega_of_levelW ((levelF_levelW_iff q).2 ((rlp_genI_iff q).1 hq)).2⟩

/-- `J`-cofibrations are projective cofibrations and stable equivalences. -/
theorem llp_rlp_genJ_le_cof_inf_WOmega : J.rlp.llp ≤ genI.rlp.llp ⊓ WOmega := fun _ _ f hf =>
  ⟨llp_rlp_genJ_le_llp_rlp_genI f hf, llp_rlp_genJ_le_WOmega f hf⟩

/-- **`R3`**: given the cofiber comparison input, `J`-injective stable equivalences are exactly the
level trivial fibrations. -/
theorem rlp_genJ_inf_WOmega_eq (hFC : CofiberComparisonInput) : J.rlp ⊓ WOmega = genI.rlp :=
  le_antisymm (fun _ _ q ⟨hq, hw⟩ =>
    (rlp_genI_iff q).2 (levelT_of_rlp_genJ_of_cofiberComparison q hq hw (hFC q hq)))
    rlp_genI_le_rlp_genJ_inf_WOmega

/-- **Stable trivial cofibrations are the `J`-cofibrations** (given the input). -/
theorem llp_rlp_genJ_eq (hFC : CofiberComparisonInput) : J.rlp.llp = genI.rlp.llp ⊓ WOmega := by
  refine le_antisymm llp_rlp_genJ_le_cof_inf_WOmega ?_
  intro X Y f ⟨hc, hw⟩
  obtain ⟨Z, i, p, hfac, hiJ, -, hiW, hp⟩ := exists_J_factorization f
  have hpW : WOmega p := WOmega.of_precomp i p hiW (by rw [hfac]; exact hw)
  have hpI : genI.rlp p := (rlp_genJ_inf_WOmega_eq hFC).le _ ⟨hp, hpW⟩
  have := hc _ hpI
  exact J.rlp.llp.of_retract (RetractArrow.ofLeftLiftingProperty hfac) hiJ

/-! ### The model structure -/

/-- Stable weak equivalences (local instance for `stableModel`). -/
@[instance_reducible]
def stW : CategoryWithWeakEquivalences SymmetricSpectrum := ⟨WOmega⟩

/-- `J`-fibrations (local instance for `stableModel`). -/
@[instance_reducible]
def stF : CategoryWithFibrations SymmetricSpectrum := ⟨J.rlp⟩

/-- Projective cofibrations (local instance for `stableModel`). -/
@[instance_reducible]
def stC : CategoryWithCofibrations SymmetricSpectrum := ⟨genI.rlp.llp⟩

section

attribute [local instance] stW stF stC

lemma st_weakEquivalences_eq : weakEquivalences SymmetricSpectrum = WOmega := rfl
lemma st_fibrations_eq : fibrations SymmetricSpectrum = J.rlp := rfl
lemma st_cofibrations_eq : cofibrations SymmetricSpectrum = genI.rlp.llp := rfl

instance : HasFunctorialFactorization (cofibrations SymmetricSpectrum)
    (trivialFibrations SymmetricSpectrum) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData genI.rlp.llp genI.rlp).ofLE le_rfl
      rlp_genI_le_rlp_genJ_inf_WOmega⟩

instance : HasFunctorialFactorization (trivialCofibrations SymmetricSpectrum)
    (fibrations SymmetricSpectrum) where
  nonempty_functorialFactorizationData :=
    ⟨(functorialFactorizationData J.rlp.llp J.rlp).ofLE llp_rlp_genJ_le_cof_inf_WOmega le_rfl⟩

/-- **The stable model structure on symmetric spectra**, from the cofiber comparison input. -/
@[instance_reducible]
noncomputable def stableModel (hFC : CofiberComparisonInput) : ModelCategory SymmetricSpectrum where
  categoryWithFibrations := stF
  categoryWithCofibrations := stC
  categoryWithWeakEquivalences := stW
  cm2 := inferInstanceAs WOmega.HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs WOmega.IsStableUnderRetracts
  cm3b := inferInstanceAs (J.rlp).IsStableUnderRetracts
  cm3c := inferInstanceAs (genI.rlp.llp).IsStableUnderRetracts
  cm4a i p _ _ hp := by
    have e : trivialCofibrations SymmetricSpectrum = J.rlp.llp := (llp_rlp_genJ_eq hFC).symm
    have hi : J.rlp.llp i := e ▸ ⟨Cofibration.mem, WeakEquivalence.mem⟩
    exact hi _ hp.mem
  cm4b i p hi _ _ := by
    have e : trivialFibrations SymmetricSpectrum = genI.rlp := rlp_genJ_inf_WOmega_eq hFC
    have hp : genI.rlp p := e ▸ ⟨Fibration.mem, WeakEquivalence.mem⟩
    exact hi.mem _ hp

end

end

end StableAdams.ConnectiveComplexKTheory.SymStab
