module

public import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
public import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.SphereOrbitFibration
import StableAdams.Topology.VectorBundle.Tautological.InfiniteDirectSum
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Stability
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable range of unitary and classifier stabilization

* `reHomeo e : U(ι) ≃ₜ U(κ)`, reindexing along `e : ι ≃ κ` (`reU`);
* `stabHomeo i₀ : U(κ) ≃ₜ Stab(e_{i₀})`, `stabEquiv` with both continuity proofs;
* `fibStabHomeo i₀ : Stab(e_{i₀}) ≃ₜ orbP⁻¹(e_{i₀})`, the stabilizer as the fibre of the fibration `orbP`;
* `sUC_eq_comp`: `sU = (fibre inclusion) ∘ fibStabHomeo ∘ stabHomeo ∘ reHomeo (kap0 n)` as continuous maps;
* **`bijective_pi_sU`**: `sU : U(n) → U(n+1)` is bijective on `π_k` at every point for `k < 2n` (the
  stabilizer inclusion, the rest homeomorphisms);
* **`bijective_pi_sInf_stable`**: classifier stabilization `s∞ : G∞(n) → G∞(n+1)` is bijective on `π_{k+1}` at every
  point for `k < 2n` (`bijective_pi_sInf_iff_sU`, surjectivity of `q∞`).
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- Reindexing a unitary group along an equivalence is a homeomorphism. -/
def reHomeo {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    UG ι ≃ₜ UG κ where
  toFun := reU e
  invFun := reU e.symm
  left_inv u := Subtype.ext (by
    ext a b
    simp [reU_coe])
  right_inv u := Subtype.ext (by
    ext a b
    simp [reU_coe])
  continuous_toFun := continuous_reU e
  continuous_invFun := continuous_reU e.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- The stabilizer identification as a homeomorphism. -/
def stabHomeo : UG (Kap i₀) ≃ₜ sphereStab i₀ where
  toEquiv := (stabEquiv i₀).toEquiv
  continuous_toFun := continuous_stabEquiv i₀
  continuous_invFun := continuous_stabEquiv_symm i₀

/-- The stabilizer is the fibre of the orbit map over `e_{i₀}`. -/
def fibStabHomeo : sphereStab i₀ ≃ₜ fiber (orbP i₀) (basePt i₀) where
  toFun g := ⟨g.1, Subtype.ext g.2⟩
  invFun x := ⟨x.1, congrArg Subtype.val x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

theorem sUC_eq_comp (n : ℕ) :
    sUC n = (fiberIncl (orbP (0 : Fin (n + 1))) (basePt 0)).comp
      ((fibStabHomeo (0 : Fin (n + 1)) : C(sphereStab (0 : Fin (n + 1)), _)).comp
        ((stabHomeo (0 : Fin (n + 1)) : C(UG (Kap (0 : Fin (n + 1))), _)).comp
          (reHomeo (kap0 n) : C(UG (Fin n), UG (Kap (0 : Fin (n + 1))))))) :=
  rfl

/-- **`sU : U(n) → U(n+1)` is bijective on `π_k` for `k < 2n`.** -/
theorem bijective_pi_sU (n k : ℕ) (hk : k < 2 * n) (u : UG (Fin n)) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (sUC n) u) := by
  rw [bijective_iff_of_eq (sUC_eq_comp n), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp,
    StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp]
  have h1 := bijective_pi_sphereStab_incl (0 : Fin (n + 1)) n (Fintype.card_fin _) hk
    (fibStabHomeo (0 : Fin (n + 1)) (stabHomeo (0 : Fin (n + 1)) (reHomeo (kap0 n) u)))
  rw [sffc_map_eq] at h1
  exact h1.comp ((bijective_pi_homeo _ _).comp ((bijective_pi_homeo _ _).comp (bijective_pi_homeo _ _)))

/-- **Classifier stabilization is bijective on `π_{k+1}` for `k < 2n`.** -/
theorem bijective_pi_sInf_stable (n k : ℕ) (hk : k < 2 * n) (b : Ginf n) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (sInfGC n) b) := by
  obtain ⟨V, rfl⟩ := qInf_surjective (n := n) b
  exact (bijective_pi_sInf_iff_sU V k).2 (bijective_pi_sU n k hk 1)

end StableAdams.ConnectiveComplexKTheory.KGeom
