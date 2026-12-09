module

public import StableAdams.AlgebraicTopology.KTheory.BU.ConnectingMapStabilization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BU.GrassmannianSimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical orbit trivialization of the fibres of `q∞`; stabilization is `sU`

For an infinite frame `V : F∞(n)`:

* `prCoord_actInf_self`: `Vᴴ (V u) = u`;
* **`orbitHomeo V : U(n) ≃ₜ q∞⁻¹(q∞ V)`**, `u ↦ V u`, with continuous inverse `W ↦ Vᴴ W` (`prCoord`). This is
  a canonical homeomorphism, depending only on the base frame and on no chart;
* **`fiberMapOver_orbit`**: the stabilization of fibres (`fiberMapOver` of the stabilization square) carries
  `orbitHomeo V u` to `orbitHomeo (sF∞ V) (sU n u)`. Under the orbit trivializations, fibre stabilization is the
  unitary stabilization `sU : U(n) → U(n+1)`.

Combined with the other results on `q∞`: `π_{k+2}(G∞(n)) ≅ π_{k+1}(U(n))`, and classifier stabilization on `π_{k+2}` corresponds to
`sU` on `π_{k+1}` (the fibre map is `sU` under these homeomorphisms).
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n : ℕ}

/-- `Vᴴ (V u) = u`. -/
theorem prCoord_actInf_self (V : Finf n) (u : UG (Fin n)) : prCoord V.1 (actInf V u).1 = u := by
  obtain ⟨N, W, rfl⟩ := Union.exists_stg _ V
  rw [actInf_stg]
  change prCoord (padF n N W) (padF n N (act W u)) = _
  rw [prCoord_pad]
  change W.1ᴴ * (W.1 * (u : Matrix (Fin n) (Fin n) ℂ)) = u
  rw [← Matrix.mul_assoc, W.2, Matrix.one_mul]

theorem prCoord_padF_eq_sum {N : ℕ} (W : Frame n N) (g : ℕ → Fin n → ℂ) (a b : Fin n) :
    prCoord (padF n N W) g a b = ∑ i ∈ Finset.range N, star (padF n N W i a) * g i b := by
  rw [prCoord, tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp only [Finset.mem_range, not_lt] at hi
    simp [padF, not_lt.2 hi])]

theorem continuous_val_Finf : Continuous (fun W : Finf n => W.1) :=
  Union.continuous_of_stg _ fun N => continuous_padF n N

/-- `W ↦ Vᴴ W` is continuous. -/
theorem continuous_prCoord (V : Finf n) : Continuous fun W : Finf n => prCoord V.1 W.1 := by
  obtain ⟨N, V', rfl⟩ := Union.exists_stg _ V
  refine continuous_pi fun a => continuous_pi fun b => ?_
  change Continuous fun W : Finf n => prCoord (padF n N V') W.1 a b
  simp_rw [prCoord_padF_eq_sum]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((continuous_apply b).comp (continuous_apply i)).comp continuous_val_Finf)

theorem prCoord_mem_of_fiber (V : Finf n) (W : fiber (qInfC n) (qInfC n V)) :
    prCoord V.1 W.1.1 ∈ UG (Fin n) := by
  obtain ⟨u, hu⟩ := exists_actInf_of_qInf_eq V W.1 W.2.symm
  rw [← hu, prCoord_actInf_self]
  exact u.2

/-- **The canonical orbit homeomorphism `U(n) ≃ₜ q∞⁻¹(q∞ V)`.** -/
def orbitHomeo (V : Finf n) : UG (Fin n) ≃ₜ fiber (qInfC n) (qInfC n V) where
  toFun u := ⟨actInf V u, qInf_actInf V u⟩
  invFun W := ⟨prCoord V.1 W.1.1, prCoord_mem_of_fiber V W⟩
  left_inv u := Subtype.ext (prCoord_actInf_self V u)
  right_inv W := by
    obtain ⟨u, hu⟩ := exists_actInf_of_qInf_eq V W.1 W.2.symm
    apply Subtype.ext
    change actInf V ⟨prCoord V.1 W.1.1, _⟩ = W.1
    have e : (⟨prCoord V.1 W.1.1, prCoord_mem_of_fiber V W⟩ : UG (Fin n)) = u :=
      Subtype.ext (by
        change prCoord V.1 W.1.1 = (u : Matrix (Fin n) (Fin n) ℂ)
        rw [← hu]; exact prCoord_actInf_self V u)
    rw [e, hu]
  continuous_toFun := (continuous_actInf.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := ((continuous_prCoord V).comp (continuous_subtype_val)).subtype_mk _

theorem orbitHomeo_apply (V : Finf n) (u : UG (Fin n)) : (orbitHomeo V u).1 = actInf V u := rfl

/-- **Under the orbit trivializations, fibre stabilization is `sU`.** -/
theorem fiberMapOver_orbit (V : Finf n) (u : UG (Fin n)) :
    (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) (qInfC n V) (orbitHomeo V u)).1 =
      (orbitHomeo (sFinfC n V) (sU n u)).1 :=
  actInf_sFinf V u

end StableAdams.ConnectiveComplexKTheory.KGeom
