module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FinitelyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits

@[expose] public section


/-!
# The generating families `I` and `J₀` of symmetric spectra
-/

open CategoryTheory Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- `∂Δ[m]₊ → Δ[m]₊`. -/
noncomputable def bdryPlus (m : ℕ) : plus.obj (∂Δ[m] : SSet.{0}) ⟶ plus.obj Δ[m] :=
  plus.map ∂Δ[m].ι

/-- `Λ^a[m+1]₊ → Δ[m+1]₊`. -/
noncomputable def hornPlus (m : ℕ) (a : Fin (m + 2)) :
    plus.obj (SSet.horn.{0} (m + 1) a : SSet.{0}) ⟶ plus.obj Δ[m + 1] :=
  plus.map (SSet.horn.{0} (m + 1) a).ι

/-- The arrows of `I`, indexed by `(n, m)`. -/
noncomputable def arrI (p : ℕ × ℕ) :
    (freeSpectrum p.1).obj (plus.obj (∂Δ[p.2] : SSet.{0})) ⟶
      (freeSpectrum p.1).obj (plus.obj Δ[p.2]) :=
  (freeSpectrum p.1).map (bdryPlus p.2)

/-- The arrows of `J₀`, indexed by `(n, m, a)`. -/
noncomputable def arrJ0 (p : ℕ × Σ m : ℕ, Fin (m + 2)) :
    (freeSpectrum p.1).obj (plus.obj (SSet.horn.{0} (p.2.1 + 1) p.2.2 : SSet.{0})) ⟶
      (freeSpectrum p.1).obj (plus.obj Δ[p.2.1 + 1]) :=
  (freeSpectrum p.1).map (hornPlus p.2.1 p.2.2)

/-- `I = {F_n(∂Δ[m]₊ → Δ[m]₊)}`. -/
noncomputable def genI : MorphismProperty SymmetricSpectrum := ofHoms arrI

/-- `J₀ = {F_n(Λ^a[m]₊ → Δ[m]₊)}`. -/
noncomputable def genJ0 : MorphismProperty SymmetricSpectrum := ofHoms arrJ0

instance : IsSmall.{0} genI := isSmall_ofHoms _

instance : IsSmall.{0} genJ0 := isSmall_ofHoms _

/-- Sources and targets of `I` are finitely presentable. -/
theorem genI_isFinitelyPresentable {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : genI f) :
    IsFinitelyPresentable.{0} X ∧ IsFinitelyPresentable.{0} Y := by
  induction hf with
  | mk p => exact ⟨freeSpectrum_isFinitelyPresentable _ _, freeSpectrum_isFinitelyPresentable _ _⟩

/-- Sources and targets of `J₀` are finitely presentable. -/
theorem genJ0_isFinitelyPresentable {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : genJ0 f) :
    IsFinitelyPresentable.{0} X ∧ IsFinitelyPresentable.{0} Y := by
  induction hf with
  | mk p => exact ⟨freeSpectrum_isFinitelyPresentable _ _, freeSpectrum_isFinitelyPresentable _ _⟩

/-- A small family of arrows with finitely presentable sources is suitable for the small object
argument at `ℵ₀` in symmetric spectra. -/
theorem isCardinalForSmallObjectArgument_of_fp (P : MorphismProperty SymmetricSpectrum)
    [IsSmall.{0} P] (hP : ∀ {X Y : SymmetricSpectrum} {f : X ⟶ Y}, P f → IsFinitelyPresentable.{0} X) :
    P.IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := hP hi
    infer_instance

instance : genI.IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} :=
  isCardinalForSmallObjectArgument_of_fp _ fun hf => (genI_isFinitelyPresentable hf).1

instance : genJ0.IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} :=
  isCardinalForSmallObjectArgument_of_fp _ fun hf => (genJ0_isFinitelyPresentable hf).1

instance : HasSmallObjectArgument.{0} genI := ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance : HasSmallObjectArgument.{0} genJ0 :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

end StableAdams.SectionedFibrationClassification.SymSp
