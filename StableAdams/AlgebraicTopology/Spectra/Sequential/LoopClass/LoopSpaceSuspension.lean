module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory Simplicial
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum

def suspensionLoops (E : Spectrum.{u}) (n r : ℕ) :
    C(Ω^ (Fin r) (|toSSet.obj (E.E n)|) (E.rb n),
      Ω^ (Fin (r+1)) (|toSSet.obj (E.E (n+1))|) (E.rb (n+1))) :=
  ⟨E.suspLoop n r, by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (E.realStruct n).continuous.comp
      ((continuous_eval.comp (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_pi fun j => (continuous_apply j.castSucc).comp continuous_snd))).prodMk
        ((continuous_apply (Fin.last r)).comp continuous_snd))⟩

theorem suspensionLoops_const (E : Spectrum.{u}) (n r : ℕ) :
    suspensionLoops E n r GenLoop.const = GenLoop.const := by
  apply GenLoop.ext
  intro t
  exact E.realStruct_base n _

end StableAdams.MappingTorusLoopClass
