module

public import StableAdams.Topology.Grassmannian.InfiniteFiberOrbit
import StableAdams.AlgebraicTopology.KTheory.BU.PrependUnitStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classifier stabilization on `π_{k+1}` is unitary stabilization `sU` on `π_k`

* `sffc_map_eq`: `StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl` is `StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap f`;
* `bijective_iff_of_eq`: equal maps induce maps with the same bijectivity on homotopy groups;
* `sUC n : C(U(n), U(n+1))` and `stabFibreHomeo V`, the orbit trivialization at `sF∞ V` transported to the fibre
  over `s∞ (q∞ V)`;
* **`fiberMapOver_comp_orbit`**: `(fibre stabilization) ∘ orbitHomeo V = stabFibreHomeo V ∘ sU`, as continuous maps;
* **`bijective_pi_sInf_iff_sU`**: for every frame `V : F∞(n)` and every `k`, the classifier stabilization
  `s∞ : G∞(n) → G∞(n+1)` is bijective on `π_{k+1}` at `q∞ V` iff `sU : U(n) → U(n+1)` is bijective on `π_k` at `1`.
  This assembles `bijective_pi_sInf_iff_fibre` with the orbit trivialization.
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.ConnectiveComplexKTheory.KGeom

theorem sffc_map_eq {N X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) (x := x) f rfl = StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N f x :=
  funext fun a => Quotient.inductionOn a fun _ => rfl

theorem bijective_iff_of_eq {N X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : C(X, Y)} (h : A = B)
    (x : X) : Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N A x) ↔ Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N B x) := by
  subst h; rfl

/-- **A homeomorphism is bijective on every homotopy group** (every `N`, including `Fin 0`). -/
theorem bijective_pi_homeo {N X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N (e : C(X, Y)) x) := by
  have hid : ∀ {Z : Type} [TopologicalSpace Z] (A : C(Z, Z)) (hA : A = ContinuousMap.id Z) (z : Z),
      Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N A z) := fun A hA z => by
    rw [bijective_iff_of_eq hA, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_id]; exact bijective_id
  have key : ∀ y : Y, Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N (e : C(X, Y)) (e.symm y)) := fun y => by
    have h1 := hid ((e.symm : C(Y, X)).comp (e : C(X, Y))) (ContinuousMap.ext e.symm_apply_apply) (e.symm y)
    have h2 := hid ((e : C(X, Y)).comp (e.symm : C(Y, X))) (ContinuousMap.ext e.apply_symm_apply) y
    rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at h1 h2
    exact ⟨h1.injective.of_comp, h2.surjective.of_comp⟩
  have h := key (e x)
  rwa [e.symm_apply_apply] at h

/-- Unitary stabilization as a continuous map. -/
def sUC (n : ℕ) : C(UG (Fin n), UG (Fin (n + 1))) := ⟨sU n, continuous_sU n⟩

variable {n : ℕ}

/-- The orbit trivialization at `sF∞ V`, as a homeomorphism onto the fibre over `s∞ (q∞ V)`. -/
def stabFibreHomeo (V : Finf n) : UG (Fin (n + 1)) ≃ₜ fiber (qInfC (n + 1)) (sInfGC n (qInfC n V)) :=
  (orbitHomeo (sFinfC n V)).trans (Homeomorph.setCongr (congrArg (fiber (qInfC (n + 1))) (qInf_sFinf V)))

/-- **Fibre stabilization is `sU` under the orbit trivializations**, as an equation of continuous maps. -/
theorem fiberMapOver_comp_orbit (V : Finf n) :
    (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) (qInfC n V)).comp
        (orbitHomeo V : C(UG (Fin n), fiber (qInfC n) (qInfC n V))) =
      (stabFibreHomeo V : C(UG (Fin (n + 1)), fiber (qInfC (n + 1)) (sInfGC n (qInfC n V)))).comp (sUC n) :=
  ContinuousMap.ext fun u => Subtype.ext (fiberMapOver_orbit V u)

/-- **Classifier stabilization on `π_{k+1}` ⇔ unitary stabilization `sU` on `π_k`.** -/
theorem bijective_pi_sInf_iff_sU (V : Finf n) (k : ℕ) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (sInfGC n) (qInfC n V)) ↔
      Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (sUC n) 1) := by
  have h1 := bijective_pi_sInf_iff_fibre (orbitHomeo V 1) k
  rw [sffc_map_eq, sffc_map_eq] at h1
  rw [h1, ← Bijective.of_comp_iff _ (bijective_pi_homeo (N := Fin k) (orbitHomeo V) 1)]
  have hc := (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp (Fin k)
    (fiberMapOver (sFinfC n) (sInfGC n) (qInf_sFinf_square n) (qInfC n V))
    (orbitHomeo V : C(UG (Fin n), fiber (qInfC n) (qInfC n V))) 1).symm
  have hd := StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp (Fin k)
    (stabFibreHomeo V : C(UG (Fin (n + 1)), fiber (qInfC (n + 1)) (sInfGC n (qInfC n V)))) (sUC n) 1
  refine (Iff.of_eq (congrArg Bijective hc)).trans ((bijective_iff_of_eq (fiberMapOver_comp_orbit V) 1).trans ?_)
  rw [hd]
  exact Bijective.of_comp_iff' (bijective_pi_homeo (stabFibreHomeo V) _) _

end StableAdams.ConnectiveComplexKTheory.KGeom
