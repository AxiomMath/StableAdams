module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Real coordinates of complex affine space and the radial retraction
-/

open Topology Metric

namespace StableAdams.AlgebraicPermutativeCategories

/-- `E_m`, the real Euclidean coordinate space. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The real/imaginary coordinate homeomorphism `χ_i : ℂ^i ≃ E_{2i}`; coordinate `2a` is the
real part and `2a+1` the imaginary part of the `a`-th complex coordinate. -/
noncomputable def complexCoord (i : ℕ) : (Fin i → ℂ) ≃ₜ E (2 * i) :=
  (Homeomorph.piCongrRight fun _ => Complex.equivRealProdCLM.toHomeomorph.trans
      (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ).symm).trans
    ((Homeomorph.piCurry (X := Fin i) (Y := Fin 2) (Z := ℝ)).symm.trans
      ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) (finProdFinEquiv.trans
        (finCongr (mul_comm i 2)))).trans
        (EuclideanSpace.equiv (Fin (2 * i)) ℝ).toHomeomorph.symm))

lemma complexCoord_apply (i : ℕ) (x : Fin i → ℂ) (a : Fin i) (b : Fin 2) :
    complexCoord i x (finCongr (mul_comm i 2) (finProdFinEquiv (a, b))) =
      ![(x a).re, (x a).im] b := by
  rw [show (finCongr (mul_comm i 2)) (finProdFinEquiv (a, b)) =
    (finProdFinEquiv.trans (finCongr (mul_comm i 2))) (a, b) from rfl]
  change (Equiv.piCongrLeft (fun _ => ℝ) (finProdFinEquiv.trans (finCongr (mul_comm i 2)))
    _ ((finProdFinEquiv.trans (finCongr (mul_comm i 2))) (a, b))) = _
  rw [Equiv.piCongrLeft_apply_apply]
  fin_cases b <;> rfl

/-- `χ_i` is real-linear. -/
lemma complexCoord_smul (i : ℕ) (r : ℝ) (x : Fin i → ℂ) :
    complexCoord i ((r : ℂ) • x) = r • complexCoord i x := by
  apply (EuclideanSpace.equiv (Fin (2 * i)) ℝ).injective
  funext k
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr (mul_comm i 2))).surjective k
  have h1 := complexCoord_apply i ((r : ℂ) • x) a b
  have h2 := complexCoord_apply i x a b
  simp only [Equiv.trans_apply] at h1 h2 ⊢
  change complexCoord i ((r : ℂ) • x) _ = r * complexCoord i x _
  rw [h1, h2]
  fin_cases b <;> simp

lemma complexCoord_zero (i : ℕ) : complexCoord i 0 = 0 := by
  simpa using complexCoord_smul i 0 0

lemma complexCoord_eq_zero_iff (i : ℕ) (x : Fin i → ℂ) : complexCoord i x = 0 ↔ x = 0 := by
  rw [← complexCoord_zero i]
  exact (complexCoord i).injective.eq_iff


theorem finite_complex_euclidean_coordinate_model (i : ℕ) :
    complexCoord i 0 = 0 ∧
    (∃ e : ({0}ᶜ : Set (Fin i → ℂ)) ≃ₜ ({0}ᶜ : Set (E (2 * i))),
      ∀ x, (e x : E (2 * i)) = complexCoord i x) ∧
    (∀ (r : ℝ) x, complexCoord i ((r : ℂ) • x) = r • complexCoord i x) ∧
    ∀ (s : ℝ) x, complexCoord i (((1 - s : ℝ) : ℂ) • x) = (1 - s) • complexCoord i x := by
  refine ⟨complexCoord_zero i, ⟨(complexCoord i).subtype (p := fun x => x ∈ ({0}ᶜ : Set _))
    (q := fun y => y ∈ ({0}ᶜ : Set _)) (fun x => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rw [complexCoord_eq_zero_iff]), fun x => rfl⟩,
    complexCoord_smul i, fun s x => complexCoord_smul i _ x⟩

section radial

variable {m : ℕ}

/-- The radial homotopy `H(s,x) = ((1-s) + s/‖x‖) x` on punctured Euclidean space. -/
noncomputable def radialHomotopy (s : unitInterval) (x : ({0}ᶜ : Set (E m))) :
    ({0}ᶜ : Set (E m)) :=
  ⟨((1 - (s : ℝ)) + (s : ℝ) / ‖(x : E m)‖) • (x : E m), by
    have hx : (x : E m) ≠ 0 := x.2
    have hn : 0 < ‖(x : E m)‖ := norm_pos_iff.mpr hx
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hc : 0 < (1 - (s : ℝ)) + (s : ℝ) / ‖(x : E m)‖ := by
      rcases eq_or_lt_of_le hs1 with h | h
      · rw [h]; simp [hn]
      · have : 0 < 1 - (s : ℝ) := by linarith
        positivity
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_zero, not_or]
    exact ⟨hc.ne', hx⟩⟩

lemma continuous_radialHomotopy :
    Continuous fun p : unitInterval × ({0}ᶜ : Set (E m)) => radialHomotopy p.1 p.2 := by
  apply Continuous.subtype_mk
  have hs : Continuous fun p : unitInterval × ({0}ᶜ : Set (E m)) => ((p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun p : unitInterval × ({0}ᶜ : Set (E m)) => ((p.2 : E m)) :=
    continuous_subtype_val.comp continuous_snd
  refine ((continuous_const.sub hs).add (hs.div hx.norm fun p => ?_)).smul hx
  exact norm_ne_zero_iff.mpr p.2.2

/-- The inclusion of the unit sphere into
punctured `E_m` has the retraction `x/‖x‖` and the strong deformation retraction `H`. -/
theorem punctured_euclidean_radial_retraction (hm : 0 < m) :
    (∀ x : ({0}ᶜ : Set (E m)), ‖(x : E m)‖⁻¹ • (x : E m) ∈ sphere (0 : E m) 1) ∧
    Continuous (fun p : unitInterval × ({0}ᶜ : Set (E m)) => radialHomotopy p.1 p.2) ∧
    (∀ x : ({0}ᶜ : Set (E m)), radialHomotopy 0 x = x) ∧
    (∀ x : ({0}ᶜ : Set (E m)), (radialHomotopy 1 x : E m) = ‖(x : E m)‖⁻¹ • (x : E m)) ∧
    (∀ (s : unitInterval) (x : ({0}ᶜ : Set (E m))), ‖(x : E m)‖ = 1 → radialHomotopy s x = x) ∧
    (sphere (0 : E m) 1).Nonempty := by
  refine ⟨fun x => ?_, continuous_radialHomotopy, fun x => ?_, fun x => ?_, fun s x hx => ?_, ?_⟩
  · have : (x : E m) ≠ 0 := x.2
    simp [norm_smul, this]
  · apply Subtype.ext; simp [radialHomotopy]
  · simp [radialHomotopy, div_eq_inv_mul]
  · apply Subtype.ext; simp [radialHomotopy, hx]
  · refine ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩

end radial

end StableAdams.AlgebraicPermutativeCategories
