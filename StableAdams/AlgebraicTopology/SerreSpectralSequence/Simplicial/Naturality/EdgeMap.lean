module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.ExactCoupleHom
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.EdgeMap.Transgression
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

/-!
# Naturality of the edge maps, `κ` and the transgression

Let `φ : ExactCouple.Hom C.toExactCouple C'.toExactCouple` be a morphism of filtered couples (the
same as `FilteredCouple.Hom C C'`).  The edge maps, `κ` and the transgression are natural with
respect to the induced maps `φ.E2map p q : C.E2 p q ⟶ C'.E2 p q`
on `E²` and `φ.fD`, `φ.fH` on the abutment:

* `fibLift_comm`, `fibLiftAt_comm`: `E²_{0,q} ⟶ D 2 q`;

* `edgeBase_comm`: `fH ≫ edgeBase' = edgeBase ≫ E2map`;
* `kappa_comm`, `transPhi_comm`: the connecting map `κ` and `transPhi`;
* `transgression_comm`: `E2map ≫ τ' = τ ≫ E2map` for the transgression `τ` of both couples.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.ExactCouple.Hom

open CategoryTheory Limits StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

variable {R : Type u} [Ring R] {C C' : FilteredCouple R}
  (φ : ExactCouple.Hom C.toExactCouple C'.toExactCouple)

/-- Naturality of the injection `fibLift : E²_{0,q} ⟶ H_q(F₂)`. -/
theorem fibLift_comm (q : ℕ) :
    φ.E2map 0 q ≫ C'.fibLift q = C.fibLift q ≫ φ.fD 2 (0 + q) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun e => ?_)
  obtain ⟨x, rfl⟩ := C.exists_cycleClass_eq q e
  show C'.fibLift q (φ.E2map 0 q (cycleClass (C.E2cx 0 q) ⟨C.j 0 (0 + q) x, C.g_E2cx_zero q _⟩)) =
    φ.fD 2 (0 + q) (C.fibLift q (cycleClass (C.E2cx 0 q) ⟨C.j 0 (0 + q) x, C.g_E2cx_zero q _⟩))
  rw [φ.E2map_cycleClass, C.fibLift_cycleClass]
  have : cycleClass (C'.E2cx 0 q)
        ⟨φ.fE 0 (0 + q) (C.j 0 (0 + q) x), φ.fE_mem_ker 0 q (C.g_E2cx_zero q _)⟩ =
      cycleClass (C'.E2cx 0 q) ⟨C'.j 0 (0 + q) (φ.fD 1 (0 + q) x), C'.g_E2cx_zero q _⟩ :=
    cycleClass_congr _ (φ.fE_j 0 (0 + q) x)
  rw [this, C'.fibLift_cycleClass, φ.fD_tr]

/-- Naturality of `fibLiftAt`, read in an equal total degree `M`. -/
theorem fibLiftAt_comm (q M : ℕ) (hM : 0 + q = M) :
    φ.E2map 0 q ≫ C'.fibLiftAt q M hM = C.fibLiftAt q M hM ≫ φ.fD 2 M := by
  subst hM
  exact φ.fibLift_comm q

/-- **Naturality of the base edge map**: `H_p ⟶ E²_{p,0}`. -/
theorem edgeBase_comm (p : ℕ) :
    φ.fH p ≫ C'.edgeBase p = C.edgeBase p ≫ φ.E2map p 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun h => ?_)
  obtain ⟨x, rfl⟩ := C.ι_surj p (p + 1) le_rfl h
  show C'.edgeBase p (φ.fH p (C.ι (p + 1) p x)) = φ.E2map p 0 (C.edgeBase p (C.ι (p + 1) p x))
  rw [φ.fH_ι, C'.edgeBase_apply, C.edgeBase_apply]
  show C'.edgeBaseAux p (φ.fD (p + 1) p x) = φ.E2map p 0 (C.edgeBaseAux p x)
  show cycleClass (C'.E2cx p 0) ⟨C'.j p (p + 0) (φ.fD (p + 1) p x), _⟩ =
    φ.E2map p 0 (cycleClass (C.E2cx p 0) ⟨C.j p (p + 0) x, _⟩)
  rw [φ.E2map_cycleClass]
  exact (cycleClass_congr _ (φ.fE_j p (p + 0) x)).symm

/-- Naturality of the connecting map `κ : E²_{P+1,0} ⟶ H_P(F_{P+1})`. -/
theorem kappa_comm (P : ℕ) :
    φ.E2map (P + 1) 0 ≫ C'.kappa P = C.kappa P ≫ φ.fD (P + 1) P := by
  refine homology_hom_ext (C.E2cx (P + 1) 0) (fun z => ?_)
  show C'.kappa P (φ.E2map (P + 1) 0 (cycleClass (C.E2cx (P + 1) 0) z)) =
    φ.fD (P + 1) P (C.kappa P (cycleClass (C.E2cx (P + 1) 0) z))
  rw [φ.E2map_cycleClass, C'.kappa_cycleClass, C.kappa_cycleClass]
  exact (φ.fD_k _ _ _ _ _).symm

/-- Naturality of `transPhi : E²_{0,n+1} ⟶ H_{n+1}(F_{n+2})`. -/
theorem transPhi_comm (n : ℕ) :
    φ.E2map 0 (n + 1) ≫ C'.transPhi n = C.transPhi n ≫ φ.fD (n + 1 + 1) (n + 1) := by
  unfold FilteredCouple.transPhi
  rw [← Category.assoc, φ.fibLiftAt_comm, Category.assoc, Category.assoc, φ.tr_comm]

/-- **Naturality of the transgression** `E²_{n+2,0} ⟶ E²_{0,n+1}`: for both couples satisfying the
vanishing hypotheses of `FilteredCouple.transgression`, `E2map ≫ τ' = τ ≫ E2map`. -/
theorem transgression_comm (n : ℕ)
    (hV : ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 → IsZero (C.E2 p s))
    (hV' : ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b → IsZero (C.E2 a b))
    (hW : ∀ p s, p + s = n + 1 + 1 → 2 ≤ p → p ≤ n + 1 → IsZero (C'.E2 p s))
    (hW' : ∀ a b, a + b = n + 1 → 1 ≤ a → 1 ≤ b → IsZero (C'.E2 a b)) :
    φ.E2map (n + 1 + 1) 0 ≫ C'.transgression n hW hW' =
      C.transgression n hV hV' ≫ φ.E2map 0 (n + 1) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply C'.transPhi_injective n hW
  show C'.transPhi n (C'.transgression n hW hW' (φ.E2map (n + 1 + 1) 0 x)) =
    C'.transPhi n (φ.E2map 0 (n + 1) (C.transgression n hV hV' x))
  have h1 := C'.transPhi_transgression n hW hW' (φ.E2map (n + 1 + 1) 0 x)
  have h2 : C'.transPhi n (φ.E2map 0 (n + 1) (C.transgression n hV hV' x)) =
      φ.fD (n + 1 + 1) (n + 1) (C.transPhi n (C.transgression n hV hV' x)) :=
    congrArg (fun f : C.E2 0 (n + 1) ⟶ C'.D (n + 1 + 1) (n + 1) => f (C.transgression n hV hV' x))
      (φ.transPhi_comm n)
  have h3 : C'.kappa (n + 1) (φ.E2map (n + 1 + 1) 0 x) =
      φ.fD (n + 1 + 1) (n + 1) (C.kappa (n + 1) x) :=
    congrArg (fun f : C.E2 (n + 1 + 1) 0 ⟶ C'.D (n + 1 + 1) (n + 1) => f x) (φ.kappa_comm (n + 1))
  rw [h1, h2, C.transPhi_transgression n hV hV' x, h3]

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.ExactCouple.Hom
