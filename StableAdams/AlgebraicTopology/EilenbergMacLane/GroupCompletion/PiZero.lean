module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.UnreducedComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.BottomHomologyIso
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduced chains and the realized level maps of `ℕ → ℤ`

* `redπ_naturality`, **`isIso_homologyMap_redπ`**: the projection of chains onto reduced chains is
  natural and an isomorphism on `H_j` for `j ≥ 2` (long exact sequence of the pair `(*, X)`);
* `natToIntTop n`: the realization of the level-`n` map `GammaSpace.nablaLevelMap natToInt n`
  induced by `ℕ → ℤ`; it preserves the realized base points (`natToIntTop_realBase`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.KGeom

section RedPi

variable (R : ModuleCat.{0} ℤ)

theorem redπ_naturality {X Y : PtSSet.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap (PtSSet.toSSet.map f) R ≫ redπ R Y = redπ R X ≫ redChainsMap R f := by
  change (AlgebraicTopology.alternatingFaceMapComplex _).map _ ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map _ =
    (AlgebraicTopology.alternatingFaceMapComplex _).map _ ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  refine NatTrans.ext (funext fun n => ?_)
  exact (π_ZT_map R (f.app n)).symm

theorem chainComplexπ_redChainsIsoPair (X : PtSSet.{0}) :
    (ptPair X).chainComplexπ R ≫ (redChainsIsoPair R X).hom = redπ R X :=
  IsColimit.comp_coconePointUniqueUpToIso_hom ((ptPair X).isColimitCokernelCoforkChainComplex R)
    (redCofork_isColimit R X) WalkingParallelPair.one

/-- **The projection onto reduced chains is an isomorphism on `H_j`, `j ≥ 2`.** -/
theorem isIso_homologyMap_redπ (X : PtSSet.{0}) (j : ℕ) (hj : 2 ≤ j) :
    IsIso (homologyMap (redπ R X) j) := by
  have hpt : ∀ i, 1 ≤ i → IsZero ((ptSSet.{0}).homology R i) := fun i hi =>
    ptSSet.isZero_homology_of_hasDimensionLT R i 1 hi
  have hmono : Mono ((ptPair X).homologyπ R j) :=
    ((ptPair X).homology_exact₂ R j).mono_g ((hpt j (by omega)).eq_of_src _ _)
  have hepi : Epi ((ptPair X).homologyπ R j) :=
    ((ptPair X).homology_exact₃ R j (j - 1) (by omega)).epi_f ((hpt (j - 1) (by omega)).eq_of_tgt _ _)
  have hπ : IsIso ((ptPair X).homologyπ R j) := isIso_of_mono_of_epi _
  have e : homologyMap (redπ R X) j =
      (ptPair X).homologyπ R j ≫ homologyMap (redChainsIsoPair R X).hom j := by
    rw [← homologyMap_comp]
    exact congrArg (fun f => homologyMap f j) (chainComplexπ_redChainsIsoPair R X).symm
  rw [e]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hπ inferInstance

end RedPi

theorem basedHomotopyGroupMap_eq_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*}
    (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) :
    (basedHomotopyGroupMap (N := N) g hg) = HomotopyGroup.map g hg := by
  funext a
  induction a using Quotient.inductionOn with | h p => exact rfl

/-- The realized level map of `natToInt`. -/
abbrev natToIntTop (n : ℕ) :
    C(SSet.toTop.obj (PtSSet.toSSet.obj (natGammaSpace.nablaLevel n)),
      SSet.toTop.obj (PtSSet.toSSet.obj ((MonoidGamma.gammaSpace ℤ).nablaLevel n))) :=
  (SSet.toTop.map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap natToInt n))).hom

theorem natToIntTop_realBase (n : ℕ) :
    natToIntTop n (PtSSet.realBase (natGammaSpace.nablaLevel n)) =
      PtSSet.realBase ((MonoidGamma.gammaSpace ℤ).nablaLevel n) :=
  Spectrum.realBase_naturality _

end StableAdams.ConnectiveComplexKTheory.HZ
