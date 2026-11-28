module

public import Mathlib.Algebra.Category.Grp.Colimits
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Naturality
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Iso
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.StageExcision
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.StageKernel
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.Whitehead
open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.FiberQuotientStableEquivalence

variable {P E T Q B : Spectrum.{u}}
  (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
  (j : E ⟶ Q) (c : T ⟶ Q) (r : Q ⟶ B)
  (hT : IsTerminal T) (hp : Spectrum.IsLevelFibration p)
  (hpb : IsPullback i t p b) (hpo : IsPushout i t j c) (hr : j ≫ r = p)

include hp hpb hpo hr hT in
theorem triangular_quotient_kernel_zero (q : ℤ)
    (x : ToType (colimit (triFunctor Q q))) (hx : colimMap (triNat r q) x = 0) : x = 0 := by
  haveI : ∀ n, Mono (PtSSet.toSSet.map (i.f n)) := fiber_level_mono i t p b hT hpb
  obtain ⟨n, m, hv, y, rfl⟩ := rep_valid Q q x
  have hy : colimit.ι (triFunctor B q) (vT hv) (triMap r q n m y) = 0 :=
    (colimMap_ι_apply (triNat r q) (vT hv) y).symm.trans hx
  obtain ⟨n', m', hv', hle, h0⟩ := zero_valid B q hv (triMap r q n m y) hy
  let y' := triTrans Q q (p := vT hv) (p' := vT hv') hle y
  have hy' : triMap r q n' m' y' = 0 := by
    have he := congrArg (fun g : triG Q q n m ⟶ triG B q n' m' ↦ g y)
      (triTrans_natural r q (p := vT hv) (p' := vT hv') hle)
    exact he.trans h0
  obtain ⟨a, ha⟩ := stageCollapse_surjective_valid i t j c hT hpo.w hpo q n' m' hv' y'
  have hz : stageCollapse i t p b hT hpb.w n' (triDeg q m') (m' - n') a = 0 := by
    have hc := stageCollapse_comparison i t j c hT hpo.w p b r hpb hr
      n' (triDeg q m') (m' - n') a
    change triMap r q n' m'
      (stageCollapse i t j c hT hpo.w n' (triDeg q m') (m' - n') a) =
        stageCollapse i t p b hT hpb.w n' (triDeg q m') (m' - n') a at hc
    exact hc.symm.trans ((congrArg (triMap r q n' m') ha).trans hy')
  have hk := stage_kernel_colim_zero i t j c hT hpo.w p b hpb hp q n' m'
    (Vq_sub_T hv').1.1 (Vq_sub_T hv').1.2 a hz
  rw [ha] at hk
  exact (colim_move (triFunctor Q q) (show vT hv ≤ vT hv' from hle) y).trans hk

include hp hpb hpo hr hT in
theorem sequential_quotient_injective (q : ℤ) :
    Function.Injective (stableHomotopyGroupMap r q) := by
  apply (injective_iff_map_eq_zero (stableHomotopyGroupMap r q).hom).2
  intro x hx
  let y := (triColimIso Q q).inv x
  have hy : (triColimIso Q q).hom y = x := by
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id (triColimIso Q q)) x
  have hz : (triColimIso B q).hom (colimMap (triNat r q) y) = 0 := by
    have he := ConcreteCategory.congr_hom (triColimIso_natural q r) y
    exact he.symm.trans ((congrArg (stableHomotopyGroupMap r q) hy).trans hx)
  have hz' : colimMap (triNat r q) y = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (triColimIso B q).hom).1
    exact hz.trans (map_zero (triColimIso B q).hom.hom).symm
  have hy0 := triangular_quotient_kernel_zero i t p b j c r hT hp hpb hpo hr q y hz'
  exact hy.symm.trans ((congrArg (triColimIso Q q).hom hy0).trans
    (map_zero (triColimIso Q q).hom.hom))

end StableAdams.FiberQuotientStableEquivalence
