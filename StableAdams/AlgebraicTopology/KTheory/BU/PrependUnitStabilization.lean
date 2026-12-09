module

public import StableAdams.AlgebraicTopology.KTheory.BU.ConnectingMapStabilization
import StableAdams.AlgebraicTopology.KTheory.BU.FrameFibrationConnectingMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classifier stabilization on homotopy groups is frame-fibre stabilization

**`bijective_pi_sInf_iff_fibre`**: `s∞` is bijective on `π_{k+1}(G∞(n), b)` iff the induced map of
`q∞`-fibres (`fiberMapOver` of the stabilization square, fibres `≅ U(n)`, `U(n+1)`) is bijective on
`π_k`. This uses the compatibility `fibBoundary_stab` and the bijectivity of the connecting maps.
-/

noncomputable section

open Set Topology Function StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Classifier stabilization on `π_{k+1}` is bijective iff frame-fibre stabilization on `π_k` is.** -/
theorem bijective_pi_sInf_iff_fibre {n : ℕ} {b : Ginf n} (e : fiber (qInfC n) b) (k : ℕ) :
    Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 1)) (x := b) (sInfGC n) rfl) ↔
      Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (x := e)
        (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b) rfl) := by
  have hsq : fibBoundary isSerreFibration_qInf (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b e) k ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 1)) (x := b) (sInfGC n) rfl =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (x := e) (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b) rfl ∘
        fibBoundary isSerreFibration_qInf e k :=
    funext fun g => fibBoundary_stab e k g
  rw [← Bijective.of_comp_iff' (bijective_fibBoundary_qInf (n + 1) k _) _, hsq]
  exact Bijective.of_comp_iff _ (bijective_fibBoundary_qInf n k e)

end StableAdams.ConnectiveComplexKTheory.KGeom
