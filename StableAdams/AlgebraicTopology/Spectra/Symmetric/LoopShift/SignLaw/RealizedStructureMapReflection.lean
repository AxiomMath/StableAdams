module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.RealizedStructureMap
public import StableAdams.Topology.Homotopy.HomotopyGroup.SphereTranspositionReflection
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.CircleCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reflection symmetry of the retained realized structure maps of `U F₀K`

On the native levels `nativeLevel m K ≃ₜ C_t^{∧m} ∧ |K|` (Topology `genHomeo`):

* `R0 n`: the reflection of native circle coordinate `0` of level `n + 1`, i.e.
  `genZero ∘ (reflC 0 ∧ 1) ∘ genZero⁻¹`;
* **`realStruct_symm`**: reversing the retained loop coordinate of the realized structure map of `U F₀K`
  is that reflection:
  `nu (n+1) (realStruct n (e, 1 - u)) = R0 n (nu (n+1) (realStruct n (e, u)))`
  (`realStruct_native`, `circR_symm`, `insMap_refl`, Topology `nativeSeqStructure_gen`).
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RealStructSymm

open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp StableAdams.SectionedFibrationClassification.PointedSingularMapping
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounitSequential
open StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot
open StableAdams.ConnectiveComplexKTheory.SymStab.ReflSwap StableAdams.ConnectiveComplexKTheory.SymStab.CircR

variable (K : PointedSSet.{0})

/-- The reflection of native circle coordinate `0`, as a pointed map. -/
def reflHom (n : ℕ) : powObj Cir (Fin (n + 1)) ⟶ powObj Cir (Fin (n + 1)) :=
  ⟨reflC (0 : Fin (n + 1)), reflC_pt (0 : Fin (n + 1))⟩

/-- **The reflection of native coordinate `0` of level `n + 1`.** -/
def R0 (n : ℕ) (z : nativeLevel (n + 1) K) : nativeLevel (n + 1) K :=
  genHomeo (n + 1) (realObj K)
    (tensorHom' (reflHom n) (𝟙 (realObj K)) ((genHomeo (n + 1) (realObj K)).symm z))

lemma R0_genZero (n : ℕ) (s : powObj Cir (Fin (n + 1))) (a : realObj K) :
    R0 K n (genZero (n + 1) (realObj K) (sm s a)) =
      genZero (n + 1) (realObj K) (sm (reflC (0 : Fin (n + 1)) s) a) := by
  unfold R0
  rw [← genHomeo_apply, Homeomorph.symm_apply_apply]
  erw [tensorHom'_sm, genHomeo_apply]
  rfl

/-- **Reversing the retained loop coordinate is the native reflection `R0`.** -/
theorem realStruct_symm (n : ℕ) (e : |PtSSet.toSSet.obj ((EK K).E n)|) (u : unitInterval) :
    nu K (n + 1) ((EK K).realStruct n (e, unitInterval.symm u)) =
      R0 K n (nu K (n + 1) ((EK K).realStruct n (e, u))) := by
  rw [realStruct_native, realStruct_native, circR_symm]
  obtain ⟨z, hz⟩ := (genHomeo n (realObj K)).surjective (nu K n e)
  rw [← hz, genHomeo_apply]
  induction z using smash_ind with
  | h d a =>
    erw [nativeSeqStructure_gen, nativeSeqStructure_gen]
    change genZero (n + 1) (realObj K) (sm (insMap n (reflC 0 (circR u)) d) a) =
      R0 K n (genZero (n + 1) (realObj K) (sm (insMap n (circR u) d) a))
    erw [insMap_refl, R0_genZero]

end StableAdams.ConnectiveComplexKTheory.SymStab.RealStructSymm
