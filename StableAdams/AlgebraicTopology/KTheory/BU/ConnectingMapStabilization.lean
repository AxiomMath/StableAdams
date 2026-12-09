module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.ChangeOfBaseComparison
public import StableAdams.Topology.Grassmannian.InfiniteLocalTriviality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stabilization is compatible with the connecting maps of `q∞`

* `sFinfC`, `sInfGC`, `qInf_sFinf_square`: the stabilization square `q∞ ∘ sF∞ = s∞ ∘ q∞` as an equation of
  continuous maps (`qInf_sFinf`);
* **`fibBoundary_stab`**: `∂_{n+1} ∘ (s∞)_* = (sF∞|fibre)_* ∘ ∂_n` on `π_{k+1}(G∞(n), b)` for every `n` and `k`.
  This is the base-change naturality `StableAdams.ArithmeticFractureSquare.Serre.fibBoundary_over` applied to the stabilization
  square. Under the connecting maps, which are bijections by `bijective_fibBoundary_qInf`, stabilization of the classifiers corresponds to
  stabilization of the frame fibres. The fibres are `U(n)` and `U(n+1)`, and by `actInf_sFinf` the
  fibre map is equivariant along `sU : U(n) → U(n+1)`.
-/

noncomputable section

open Set Function StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n : ℕ}

/-- Frame stabilization as a bundled map. -/
def sFinfC (n : ℕ) : C(Finf n, Finf (n + 1)) := ⟨sFinf, continuous_sFinf⟩

/-- Classifier stabilization as a bundled map. -/
def sInfGC (n : ℕ) : C(Ginf n, Ginf (n + 1)) := ⟨sInf, continuous_sInf⟩

/-- **The stabilization square** `q∞ ∘ sF∞ = s∞ ∘ q∞`. -/
theorem qInf_sFinf_square (n : ℕ) : (qInfC (n + 1)).comp (sFinfC n) = (sInfGC n).comp (qInfC n) :=
  ContinuousMap.ext qInf_sFinf

/-- **Stabilization commutes with the connecting maps of `q∞`.** -/
theorem fibBoundary_stab {b : Ginf n} (e : fiber (qInfC n) b) (k : ℕ) (g : HomotopyGroup (Fin (k + 1)) (Ginf n) b) :
    fibBoundary isSerreFibration_qInf (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b e) k
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (sInfGC n) rfl g) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) b) rfl
        (fibBoundary isSerreFibration_qInf e k g) :=
  fibBoundary_over (sFinfC n) (sInfGC n) (qInf_sFinf_square n) isSerreFibration_qInf isSerreFibration_qInf e k g

end StableAdams.ConnectiveComplexKTheory.KGeom
