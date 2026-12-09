module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

namespace StableAdams.DisjointBasepointAdjunction

def plusAdj : plus.{0} ⊣ toSSet.{0} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => plusEquiv
      homEquiv_naturality_left_symm := fun _ _ => by
        apply NatTrans.ext
        funext m
        apply Pointed.Hom.ext
        funext o
        cases o <;> rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end StableAdams.DisjointBasepointAdjunction
