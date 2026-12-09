module

public import StableAdams.AlgebraicTopology.RelativeCellComplex.SequentialColimitLifting
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.Fibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibrant replacement sequence of a sequence of symmetric spectra

For any sequence `D_0 ⟶ D_1 ⟶ ⋯` of symmetric spectra (transitions `fD i`), the replacement sequence of the
record `symmetric-filtered-fibrant-colimit-comparison`:

* `C_0 = jRep D_0` and `C_{i+1} = jRep (C_i ⊔_{D_i} D_{i+1})` (the functorial `J`-fibrant replacement), with
  `c_i : D_i ⟶ C_i` and transitions `g_i : C_i ⟶ C_{i+1}`, `fD i ≫ c_{i+1} = c_i ≫ g_i`;
* **`repC_rlp`**: every `C_i` is `J`-fibrant; **`repc_llp`**: every `c_i` is a `J`-cofibration (hence in `W_Ω`);
* **`repColim_llp`**: the map of colimits `colim D ⟶ colim C` is a `J`-cofibration (the relative latching maps
  are exactly the `jRep` units; `llp_colimMap_of_relLatching`), hence in `W_Ω`
  (**`repColim_WOmega`**);
* **`repColim_fibrant`**: `colim C` is `J`-fibrant (a filtered colimit of level-Kan `Ω`-spectra, cp-sealed
  `colimit_levelKan_omega`).

Starting with `C_0 = D_0` would not give fibrancy; the initial replacement is necessary.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FiltRep

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.RelCell

variable {dD : ℕ → SymmetricSpectrum} (fD : ∀ i, dD i ⟶ dD (i + 1))

/-- The stages `(C_i, c_i : D_i ⟶ C_i)`. -/
noncomputable def repStage : ∀ i, Σ C : SymmetricSpectrum, (dD i ⟶ C)
  | 0 => ⟨jRep.obj (dD 0), jRepη.app _⟩
  | i + 1 => ⟨jRep.obj (pushout (repStage i).2 (fD i)), pushout.inr _ _ ≫ jRepη.app _⟩

/-- `C_i`. -/
noncomputable def repC (i : ℕ) : SymmetricSpectrum := (repStage fD i).1

/-- `c_i : D_i ⟶ C_i`. -/
noncomputable def repc (i : ℕ) : dD i ⟶ repC fD i := (repStage fD i).2

/-- The transitions `g_i : C_i ⟶ C_{i+1}`. -/
noncomputable def repg (i : ℕ) : repC fD i ⟶ repC fD (i + 1) :=
  pushout.inl (repc fD i) (fD i) ≫ jRepη.app _

lemma repc_succ (i : ℕ) : repc fD (i + 1) = pushout.inr (repc fD i) (fD i) ≫ jRepη.app _ := rfl

theorem rep_comm (i : ℕ) : fD i ≫ repc fD (i + 1) = repc fD i ≫ repg fD i :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ jRepη.app (pushout (repc fD i) (fD i)))
    (pushout.condition (f := repc fD i) (g := fD i)).symm).trans (Category.assoc _ _ _))

/-- Every `C_i` is `J`-fibrant. -/
theorem repC_rlp : ∀ i, J.rlp (terminal.from (repC fD i))
  | 0 => jRep_rlp _
  | _ + 1 => jRep_rlp _

/-- Every `c_i` is a `J`-cofibration. -/
theorem repc_llp : ∀ i, J.rlp.llp (repc fD i)
  | 0 => jRepη_llp _
  | i + 1 => by
      rw [repc_succ]
      refine (J.rlp.llp).comp_mem _ _ ?_ (jRepη_llp _)
      exact (J.rlp.llp).of_isPushout (IsPushout.of_hasPushout (repc fD i) (fD i)).flip (repc_llp i)

/-- The relative latching maps are the `jRep` units. -/
theorem relLatch_rep (i : ℕ) : relLatch fD (repg fD) (repc fD) (rep_comm fD) i = jRepη.app _ := by
  apply pushout.hom_ext
  · rw [relLatch, pushout.inl_desc]; rfl
  · rw [relLatch, pushout.inr_desc]; rfl

/-- **`colim D ⟶ colim C` is a `J`-cofibration.** -/
theorem repColim_llp : J.rlp.llp (colimMap (seqMap fD (repg fD) (repc fD) (rep_comm fD))) :=
  llp_colimMap_of_relLatching fD (repg fD) (repc fD) (rep_comm fD) J.rlp (repc_llp fD 0)
    fun i => by rw [relLatch_rep]; exact jRepη_llp _

theorem repColim_WOmega : WOmega (colimMap (seqMap fD (repg fD) (repc fD) (rep_comm fD))) :=
  llp_rlp_genJ_le_WOmega _ (repColim_llp fD)

/-- **`colim C` is `J`-fibrant.** -/
theorem repColim_fibrant : J.rlp (terminal.from (colimit (Functor.ofSequence (repg fD)))) :=
  (rlp_genJ_terminal_iff_omega _).2 (colimit_levelKan_omega _ fun k =>
    (rlp_genJ_terminal_iff_omega _).1 (repC_rlp fD k))

end StableAdams.ConnectiveComplexKTheory.SymStab.FiltRep
