module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomotopyCategory
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.AssemblyMap
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.Special
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Connected
import StableAdams.AlgebraicTopology.GammaSpace.Delooping.LevelOneUniverseZero
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-one bar statement, universe-general

For a special Γ-space `A` in any universe (`GammaSpace.{u}` / `SpecialGamma.{u}`):

* `Bar_isGrouplike`, `G1_isGrouplike`: `B_A` and `Ω̃ B_A` are grouplike;
* `asm_weak`: the assembly map is a weak homotopy equivalence for special `B` with path-connected
  `|B(𝟏)|` and special grouplike `Ω̃ B`;
* `nabla_aG_weak`: `∇(a)₁ : ∇A₁ → ∇(Ω̃B_A)₁` is a weak equivalence; `nabla_unit_one_weak`: so is
  `∇(u_A)₁`;
* **`nabla_unit_level_one`**: `NablaUnitLevelOne A` for every `A : SpecialGamma.{u}`.

The level-zero input is `GrouplikeOmegaSpectrum.realAdjoint_nabla_zero_weak`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 StableAdams.GammaSpaceHomotopyTheory.PtTop
  StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion hiding HM L
open StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor hiding Ho Qh precompHo H0c P0 phi precompPi0
open StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence
open StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

/-! ### Grouplikeness of `B_A` and `Ω̃ B_A` -/

/-- **`B_A` is grouplike** for special `A`. -/
theorem Bar_isGrouplike (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    IsGrouplike (spB (Bar A) (Bar_isSpecial A hA)) :=
  isGrouplike_of_connected _ (Bar_connected A)

/-- **`Ω̃ B_A` is grouplike** for special `A`. -/
theorem G1_isGrouplike (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    IsGrouplike (spB (G1 A) (G1_isSpecial A hA)) :=
  isGrouplike_of_W' (iotaSp A hA) (fun S => iotaG_weak A hA S) (GAs_isGrouplike A hA)

/-! ### The assembly map -/

/-- **The assembly map is a weak homotopy equivalence** for special `B` with path-connected
`|B(𝟏)|` and special grouplike `Ω̃B`. -/
theorem asm_weak (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (hc : Subsingleton (ZerothHomotopy |toSSet.obj (B.obj.obj (FinPt.of 1))|))
    (hO : (OmB B).IsSpecial)
    (hOg : SegalSpectrification.CoherentGamma.IsGrouplike (spB (OmB B) hO)) :
    IsWeakHomotopyEquivalence (asm B) := by
  have hBg : SegalSpectrification.CoherentGamma.IsGrouplike (spB B hB) :=
    isGrouplike_of_connected _ hc
  have hR : IsWeakHomotopyEquivalence ((OmB B).nabla.realAdjoint 0) :=
    realAdjoint_nabla_zero_weak (B := OmB B) hO hOg
  have hα : IsWeakHomotopyEquivalence (B.nabla.realAdjoint 0) :=
    realAdjoint_nabla_zero_weak (B := B) hB hBg
  have hζ : IsWeakHomotopyEquivalence (SSet.toTop.map (toSSet.map B.nablaZeroIso.inv)).hom :=
    SSetW.isWeakEquivalence_of_isIso _
  have hadj : IsWeakHomotopyEquivalence (adjB B) := hα.comp hζ
  have hε : IsWeakHomotopyEquivalence (epsO B) :=
    (KanQuillen.isWeakHomotopyEquivalence_counit _).comp
      (SSetW.isWeakEquivalence_of_isIso (toSSet.map (OmB B).nablaZeroIso.hom))
  have hP : IsWeakHomotopyEquivalence (pathPost (adjB B) (adjB_base B)) :=
    RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_pathPost _ _ (fun k => hadj.2 k _)
  have hRHS : IsWeakHomotopyEquivalence
      (flipC.comp ((pathPost (adjB B) (adjB_base B)).comp (epsO B))) :=
    flipC_weak.comp (hP.comp hε)
  rw [← asm_adjoint_eq] at hRHS
  have hloop := (IsWeakHomotopyEquivalence.comp_iff_right hR).1 hRHS
  have : Subsingleton (ZerothHomotopy |NO1 B|) := PositiveLevelStableEquivalence.nabla_connected (OmB B) 1 le_rfl
  have : Subsingleton (ZerothHomotopy (Path (b1 B) (b1 B))) :=
    subsingleton_zeroth_of_weak (adjB B) hadj
  exact PositiveLevelStableEquivalence.isWeakHomotopyEquivalence_of_pathPost (asm B) (asm_base B) hloop

/-! ### The level-one bar statement -/

/-- **`∇(a)₁ : ∇A₁ → ∇(Ω̃B_A)₁` is a weak equivalence** for special `A`. -/
theorem nabla_aG_weak (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    SSetW.IsWeakEquivalence (toSSet.map (GammaSpace.nablaLevelMap (aG A) 1)) := by
  have hasm := asm_weak (Bar A) (Bar_isSpecial A hA) (Bar_connected A) (G1_isSpecial A hA)
    (G1_isGrouplike A hA)
  have hR : IsWeakHomotopyEquivalence ((Bar A).nabla.realAdjoint 0) :=
    realAdjoint_nabla_zero_weak (B := Bar A) (Bar_isSpecial A hA) (Bar_isGrouplike A hA)
  have hnu : IsWeakHomotopyEquivalence (SSet.toTop.map (nuB A)).hom :=
    SSetW.isWeakEquivalence_of_isIso (nuB A)
  have hτ : IsWeakHomotopyEquivalence (SSet.toTop.map (tauB A)).hom :=
    SSetW.isWeakEquivalence_of_isIso (tauB A)
  have hP : IsWeakHomotopyEquivalence (pathPost (SSet.toTop.map (tauB A)).hom (tauB_base A)) :=
    RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_pathPost _ _ (fun k => hτ.2 k _)
  have hRHS : IsWeakHomotopyEquivalence
      ((pathPost (SSet.toTop.map (tauB A)).hom (tauB_base A)).comp (adjNu A)) :=
    hP.comp (hR.comp hnu)
  have heq : (asm (Bar A)).comp (SSet.toTop.map (toSSet.map (GammaSpace.nablaLevelMap (aG A) 1))).hom =
      (pathPost (SSet.toTop.map (tauB A)).hom (tauB_base A)).comp (adjNu A) := by
    ext z t
    exact asm_nabla_aG A z t
  rw [← heq] at hRHS
  exact (IsWeakHomotopyEquivalence.comp_iff_left hasm).1 hRHS

/-- **`∇(u_A)₁` is a weak equivalence** for special `A`. -/
theorem nabla_unit_one_weak (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    SSetW.IsWeakEquivalence (toSSet.map ((nablaFunctor.map (unitG A)).f 1)) := by
  rw [← aG_iotaG, Functor.map_comp, Spectrum.comp_f, Functor.map_comp]
  exact (nabla_aG_weak A hA).comp
    (nabla_isLevelWeakEquivalence (iotaG A) (iotaG_weak A hA) 1)

/-- **The level-one bar statement.** -/
theorem nabla_unit_level_one (A : SpecialGamma.{u}) : NablaUnitLevelOne A := by
  change SSetW.IsWeakEquivalence (toSSet.map
    ((nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))).f 1))
  have h := congrArg (fun φ => toSSet.map ((nablaFunctor.map φ).f 1))
    (DeloopingAssemblyMap.shiftNat_unitG_oneIso A.obj)
  simp only [Functor.map_comp, Spectrum.comp_f] at h
  have : IsIso (toSSet.map ((nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso A.obj).hom).f 1)) :=
    Iso.isIso_hom (toSSet.mapIso (ComponentMonoidGroupCompletion.nablaOneIso A.obj))
  have : IsIso (toSSet.map ((nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso (GAs A.obj)).hom).f 1)) :=
    Iso.isIso_hom (toSSet.mapIso (ComponentMonoidGroupCompletion.nablaOneIso (GAs A.obj)))
  have hr : SSetW.IsWeakEquivalence (toSSet.map ((nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso A.obj).hom).f 1) ≫
      toSSet.map ((nablaFunctor.map (unitG A.obj)).f 1)) :=
    (SSetW.isWeakEquivalence_of_isIso _).comp (nabla_unit_one_weak A.obj A.property)
  rw [← h] at hr
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) hr

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
