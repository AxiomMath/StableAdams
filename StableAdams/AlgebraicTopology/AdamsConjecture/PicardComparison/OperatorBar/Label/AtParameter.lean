module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberRanks
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.InversePair

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

def nativeMayLabelAtParameter {q t : ℕ} (β : ⦋t⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1))
    (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) :
    C(simplexParameter t, SM X (mayOperatorBarFiberRanks X s i j).sum) :=
  let f : C(simplexParameter q, SM X (mayOperatorBarFiberRanks X s i j).sum) :=
    (mayOperatorBarFiberRanks_sum X s i j).symm ▸ mayOperatorBarFiberLabel X s i j
  f.comp ⟨_, stdSimplex.continuous_map β.toOrderHom⟩

private theorem continuousLabel_retag_apply {q a b : ℕ} (e : a = b)
    (f : C(simplexParameter q, SM X a)) (z : simplexParameter q) :
    (show C(simplexParameter q, SM X b) from e ▸ f) z =
      mcast (P := selfEqDiscreteFixedSmash X) e (f z) := by
  subst b
  rfl

theorem nativeMayLabelAtParameter_read {q t : ℕ} (β : ⦋t⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1))
    (j : Fin (ULift.down (mayOperatorBarTagAt X s i)).n) (z : simplexParameter t) :
    nativeMayLabelAtParameter X β s i j z =
      mcast (P := selfEqDiscreteFixedSmash X) (mayOperatorBarFiberRanks_sum X s i j).symm
        (mayOperatorBarFiberLabel X s i j (stdSimplex.map β.toOrderHom z)) :=
  continuousLabel_retag_apply X (mayOperatorBarFiberRanks_sum X s i j).symm
    (mayOperatorBarFiberLabel X s i j) (stdSimplex.map β.toOrderHom z)

end StableAdams.EvenPicardSpectrum.MayRectification
