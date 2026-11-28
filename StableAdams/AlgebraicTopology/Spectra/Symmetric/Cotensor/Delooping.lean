module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.PathFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.MappingSpacePathFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every injective `Ω`-spectrum is a based loop cotensor: `π₀ Map(P, Z)` from `π₁`

For an injective-fibrant level-Kan `Ω`-spectrum `Z`:

* `rIso Z : [F₁C, Z] ≅ [F₀C, [F₁S⁰, Z]]` (`freeFreeIso`, the left unitor and `IhomComp.phi`);
* `Y = [F₁S⁰, Z]` is `J`-fibrant (`rlp_J_ihom_of_cof`); `Ỹ` its injective replacement
  (`injLevel_replacement`) is an admissible test object (`deloopTarget_valid`);
* `deloopMap Z : Z ⟶ [F₀C, Ỹ]`, the composite `r_Z`, `rIso`, `[F₀C, Y ⟶ Ỹ]`, is a level weak
  equivalence between injective-fibrant spectra (`rMap_levelW`, `cot_levelW`);
* **`subsingleton_π₀_mapG_of_pi_one`**: if `π₁(Map(P, [F₀∂Δ[1], Ỹ]), *)` is trivial then
  `π₀ Map(P, Z)` is trivial (`subsingleton_π₀_map_cotCircle` and mapping-space invariance
  `injLevel_map_invariance_right`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath

noncomputable section

/-- `F₁S⁰`. -/
abbrev F1S0 : SymmetricSpectrum := (freeSpectrum 1).obj (𝟙_ PointedSSet.{0})

/-- `F₁S⁰ ∧ F₀C ≅ F₁C`. -/
def f1Iso : F1S0 ⊗ (freeSpectrum 0).obj PointedSSet.circle ≅ F1C :=
  freeFreeIso 1 0 (𝟙_ PointedSSet.{0}) PointedSSet.circle ≪≫
    (freeSpectrum 1).mapIso (λ_ PointedSSet.circle)

/-- `[F₁C, Z] ≅ [F₀C, [F₁S⁰, Z]]`. -/
def rIso (Z : SymmetricSpectrum) :
    (ihom F1C).obj Z ≅ (ihom ((freeSpectrum 0).obj PointedSSet.circle)).obj ((ihom F1S0).obj Z) :=
  (internalHom.mapIso f1Iso.op).app Z ≪≫
    (⟨IhomComp.phi F1S0 ((freeSpectrum 0).obj PointedSSet.circle) Z,
      IhomComp.psi F1S0 ((freeSpectrum 0).obj PointedSSet.circle) Z,
      IhomComp.phi_psi _ _ _, IhomComp.psi_phi _ _ _⟩ :
      (ihom ((freeSpectrum 0).obj PointedSSet.circle)).obj ((ihom F1S0).obj Z) ≅
        (ihom (F1S0 ⊗ (freeSpectrum 0).obj PointedSSet.circle)).obj Z).symm

/-- The `J`-fibrant shift `Y = [F₁S⁰, Z]`. -/
theorem shift_rlp {Z : SymmetricSpectrum} (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    J.rlp (terminal.from ((ihom F1S0).obj Z)) :=
  rlp_J_ihom_of_cof (free_cof_initial 1 _) ((rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩)

/-- The delooping data of an injective `Ω`-spectrum: an injective replacement of `[F₁S⁰, Z]`. -/
structure DeloopData (Z : SymmetricSpectrum) where
  Yt : SymmetricSpectrum
  ι : (ihom F1S0).obj Z ⟶ Yt
  mono : levelMono ι
  weak : levelW ι
  fib : injFib (terminal.from Yt)

theorem nonempty_deloopData (Z : SymmetricSpectrum) : Nonempty (DeloopData Z) := by
  obtain ⟨R, e, h1, h2, h3⟩ := injLevel_replacement ((ihom F1S0).obj Z)
  exact ⟨⟨R, e, h1, h2, h3⟩⟩

theorem deloopTarget_valid {Z : SymmetricSpectrum} (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z)
    (D : DeloopData Z) :
    IsInjectiveFibrant D.Yt ∧ IsLevelKan D.Yt ∧ IsOmegaSpectrum D.Yt := by
  have hY := (rlp_genJ_terminal_iff_omega _).1 (shift_rlp hK hΩ)
  have hYt : IsInjectiveFibrant D.Yt := D.fib
  refine ⟨hYt, hYt.isLevelKan, ?_⟩
  exact (isOmegaSpectrum_iff_of_levelW D.ι D.weak hY.1 hYt.isLevelKan).1 hY.2

/-- `Z ⟶ [F₀C, Ỹ]`. -/
def deloopMap (Z : SymmetricSpectrum) (D : DeloopData Z) :
    Z ⟶ (ihom ((freeSpectrum 0).obj PointedSSet.circle)).obj D.Yt :=
  rMap Z ≫ (rIso Z).hom ≫ (ihom ((freeSpectrum 0).obj PointedSSet.circle)).map D.ι

theorem deloopMap_levelW {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) (D : DeloopData Z) : levelW (deloopMap Z D) := by
  have hY := (rlp_genJ_terminal_iff_omega _).1 (shift_rlp hK hΩ)
  have hYt : IsInjectiveFibrant D.Yt := D.fib
  exact levelW_comp (rMap_levelW Z hZ hK hΩ) (levelW_comp (levelW_iso _)
    (cot_levelW 0 PointedSSet.circle D.ι hY.1 hYt.isLevelKan D.weak))

/-- **`π₀ Map(P, Z)` vanishes once `π₁(Map(P, [F₀∂Δ[1], Ỹ]), *)` does.** -/
theorem subsingleton_π₀_mapG_of_pi_one (P : SymmetricSpectrum) {Z : SymmetricSpectrum}
    (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) (D : DeloopData Z)
    [KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj D.Yt)).right]
    (h1 : ∀ x : KanCx.π ((MapG.obj (op P)).obj ((Gc.obj (op bd)).obj D.Yt)).right 1 (CofRed.bp _),
      x = 1) :
    Subsingleton ((MapG.obj (op P)).obj Z).right.π₀ := by
  have hYt : IsInjectiveFibrant D.Yt := D.fib
  have hS := subsingleton_π₀_map_cotCircle P hYt h1
  have hC : IsInjectiveFibrant ((Gc.obj (op PointedSSet.circle)).obj D.Yt) :=
    cot_isInjectiveFibrant _ hYt
  have hw := injLevel_map_invariance_right P hZ hC (deloopMap Z D) (deloopMap_levelW hZ hK hΩ D)
  have : KanComplex ((MapG.obj (op P)).obj Z).right := (injLevel_mapping_complex_kan P Z hZ).2
  have : KanComplex ((MapG.obj (op P)).obj ((Gc.obj (op PointedSSet.circle)).obj D.Yt)).right :=
    (injLevel_mapping_complex_kan P _ hC).2
  have hkw := (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hw)
  exact ⟨fun a b => hkw.1.1 (Subsingleton.elim _ _)⟩

end

end StableAdams.ConnectiveComplexKTheory.SymStab.Deloop
