module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Suspension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeSuspension
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.RealizedStructureAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SequentialMappingCone.SuspendedRealization
open PtSSet ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead

def swapHomeomorph {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) : TopSmash a b ≃ₜ TopSmash b a where
  toFun := TopSmash.swap
  invFun := TopSmash.swap
  left_inv z := by obtain ⟨⟨x,y⟩,rfl⟩ := Quot.exists_rep z; rfl
  right_inv z := by obtain ⟨⟨x,y⟩,rfl⟩ := Quot.exists_rep z; rfl
  continuous_toFun := TopSmash.continuous_swap
  continuous_invFun := TopSmash.continuous_swap

def leftHomeomorph (K : PtSSet.{u}) : Susp (realBase K) ≃ₜ |toSSet.obj (smash ptCircle K)| :=
  (homeomorph K).trans ((realizationSmashHomeo K ptCircle).trans
    ((swapHomeomorph _ _).trans (realizationSmashHomeo ptCircle K).symm))

theorem leftHomeomorph_mk (K : PtSSet.{u}) (t : I) (x : |toSSet.obj K|) :
    leftHomeomorph K (Susp.mk (realBase K) (show KSpace (I × _) from (t,x))) =
      (realizationSmashHomeo ptCircle K).symm
        (TopSmash.mk (show KSpace (_ × _) from (CircleRealization.edge t,x))) := by
  simp only [leftHomeomorph, Homeomorph.trans_apply, homeomorph_mk,
    Homeomorph.apply_symm_apply]
  rfl

theorem original_structure (E : Spectrum.{u}) (n : ℕ) (z : Susp (realBase (E.E n))) :
    SSet.toTop.map (toSSet.map (E.σ n)) (leftHomeomorph (E.E n) z) =
      TriangularSuspensionDiagram.realSigma E n z := by
  obtain ⟨p,rfl⟩ := Susp.mk_surjective _ z
  let t := (show I × _ from p).1
  let x := (show I × _ from p).2
  change SSet.toTop.map (toSSet.map (E.σ n))
    (leftHomeomorph (E.E n) (Susp.mk _ (show KSpace (I × _) from (t,x)))) = _
  rw [leftHomeomorph_mk]
  change _ = E.realAdjoint n x t
  rw [OmegaSpectrumReplacement.realAdjoint_eq_realized_structure]
  congr 3

end StableAdams.SequentialMappingCone.SuspendedRealization
