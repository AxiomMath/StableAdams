module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.OrderedAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι : Type}

def indexedPointedMap {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i) :
    (l : List ι) → orderedTensor (l.map A) ⟶ orderedTensor (l.map B) :=
  List.rec (motive := fun l ↦ orderedTensor (l.map A) ⟶ orderedTensor (l.map B))
    (𝟙 _) (fun i _ h ↦ smashMap (f i) h)

end StableAdams.EvenPicardSpectrum.MayRectification
