module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projective level model: free cofibrations and the unit

* `free_cof`, `free_trivCof`: `F_k i` is an `I`-cofibration for every based map `i` whose
  underlying map is a monomorphism, and a `J₀`-cofibration if it is moreover a weak equivalence.
* `free_isCofibrant`, `freeUnit_isCofibrant`, `unit_isCofibrant`: every free spectrum `F_k K`, the
  free sphere `F_0 S⁰` and the monoidal unit `𝟙_ SymmetricSpectrum = 𝕊` are projectively cofibrant.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory

namespace StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp

/-- **`F_k` of an underlying monomorphism is an `I`-cofibration.** -/
theorem free_cof (k : ℕ) {K L : PointedSSet.{0}} (i : K ⟶ L) (hi : Mono i.right) :
    genI.rlp.llp ((freeSpectrum k).map i) := by
  intro E F q hq
  rw [(freeSpectrumAdj k).hasLiftingProperty_iff]
  have hl : MorphismProperty.llp (ptLift I.rlp) i := by
    rw [llp_ptLift_iff, KanQuillen.llp_rlp_I]; exact hi
  exact hl _ ((rlp_genI_iff q).1 hq k)

/-- **`F_k` of an underlying trivial cofibration is a `J₀`-cofibration.** -/
theorem free_trivCof (k : ℕ) {K L : PointedSSet.{0}} (i : K ⟶ L) (hi : Mono i.right)
    (hw : SSetW.IsWeakEquivalence i.right) : genJ0.rlp.llp ((freeSpectrum k).map i) := by
  intro E F q hq
  rw [(freeSpectrumAdj k).hasLiftingProperty_iff]
  have hl : MorphismProperty.llp (ptLift J.rlp) i := by
    rw [llp_ptLift_iff]
    exact KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _ ⟨hi, hw⟩
  exact hl _ ((rlp_genJ0_iff q).1 hq k)

instance (k : ℕ) : (freeSpectrum k).IsLeftAdjoint := ⟨_, ⟨freeSpectrumAdj k⟩⟩

/-- The based point `Δ[0] ⟶ X` as a map out of the initial based simplicial set. -/
lemma initial_to_right_mono (X : PointedSSet.{0}) :
    Mono (Under.homMk X.hom (by simp) : Under.mk (𝟙 (Δ[0] : SSet.{0})) ⟶ X).right :=
  SSet.stdSimplex.isTerminalObj₀.mono_from _

/-- `F_k K` is cofibrant in the projective level model, for every based `K`. -/
theorem free_isCofibrant (k : ℕ) (K : PointedSSet.{0}) :
    letI := projLevelModel
    IsCofibrant ((freeSpectrum k).obj K) := by
  letI := projLevelModel
  rw [isCofibrant_iff]
  let i : Under.mk (𝟙 (Δ[0] : SSet.{0})) ⟶ K := Under.homMk K.hom (by simp)
  have hI : IsInitial ((freeSpectrum k).obj (Under.mk (𝟙 (Δ[0] : SSet.{0})))) :=
    IsInitial.isInitialObj (freeSpectrum k) _ Under.mkIdInitial
  have e : initial.to ((freeSpectrum k).obj K) = (initialIsoIsInitial hI).hom ≫
      (freeSpectrum k).map i := initial.hom_ext _ _
  rw [HomotopicalAlgebra.cofibration_iff, e]
  exact genI.rlp.llp.comp_mem _ _ (llp_of_isIso _ _)
    (free_cof k i (initial_to_right_mono K))

/-- **The free sphere `F_0 S⁰` is projectively cofibrant.** -/
theorem freeUnit_isCofibrant :
    letI := projLevelModel
    IsCofibrant ((freeSpectrum 0).obj (𝟙_ PointedSSet.{0})) :=
  free_isCofibrant 0 _

/-- `F_0 S⁰ ≅ 𝕊 = 𝟙_ SymmetricSpectrum`. -/
noncomputable def freeUnitIso : (freeSpectrum 0).obj (𝟙_ PointedSSet.{0}) ≅ 𝟙_ SymmetricSpectrum :=
  (freeModuleFunctor SymmetricSequence.sphere).mapIso unitSeqIso ≪≫
    ModLim.rtModUnitIso SymmetricSequence.sphere (Mod.regular SymmetricSequence.sphere)

/-- **The monoidal unit `𝕊` is projectively cofibrant.** -/
theorem unit_isCofibrant :
    letI := projLevelModel
    IsCofibrant (𝟙_ SymmetricSpectrum) := by
  letI := projLevelModel
  have h := freeUnit_isCofibrant
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff] at h ⊢
  have e : initial.to (𝟙_ SymmetricSpectrum) =
      initial.to ((freeSpectrum 0).obj (𝟙_ PointedSSet.{0})) ≫ freeUnitIso.hom :=
    initial.hom_ext _ _
  rw [e]
  exact genI.rlp.llp.comp_mem _ _ h (llp_of_isIso _ _)

end StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
