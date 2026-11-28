module

public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The `s`-fold loop power acts by `s`-th powers on homotopy groups of loop spaces

For a based space `(Y, y)` and `s : ℕ`:

* `powPath s γ = γ ⬝ (γ ⬝ (⋯ ⬝ refl))`, continuous in `γ` (`powPathC s`), fixing the constant loop;
* `ptTrans p q`: the pointwise loop concatenation of two generalized loops in `Ω Y`;
  **`loopShiftHomeo_ptTrans`**: under the one-step loop shift it is concatenation in the *new* last
  coordinate;
* **`loopShift_hgMap_powPath`**: under the one-step loop shift `π_{n+1}(Ω Y) ≃* π_{n+2}(Y)`, the map
  induced by `powPath s` is `x ↦ x ^ s`. No group-homomorphism claim is made on `π₁`.
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

/-- The `s`-fold power of a based loop. -/
def powPath (y : Y) : ℕ → Path y y → Path y y
  | 0, _ => Path.refl y
  | s + 1, γ => γ.trans (powPath y s γ)

lemma continuous_powPath (y : Y) : ∀ s, Continuous (powPath y s)
  | 0 => continuous_const
  | s + 1 => continuous_id.path_trans (continuous_powPath y s)

/-- `powPath s` as a continuous self-map of `Ω Y`. -/
def powPathC (y : Y) (s : ℕ) : C(Path y y, Path y y) := ⟨powPath y s, continuous_powPath y s⟩

lemma powPath_refl (y : Y) : ∀ s, powPathC y s (Path.refl y) = Path.refl y
  | 0 => rfl
  | s + 1 => by
    change (Path.refl y).trans (powPath y s (Path.refl y)) = Path.refl y
    rw [show powPath y s (Path.refl y) = Path.refl y from powPath_refl y s, Path.refl_trans_refl]

/-- Pointwise concatenation of generalized loops in `Ω Y`. -/
def ptTrans {N : Type*} (p q : Ω^ N (Path y y) (Path.refl y)) : Ω^ N (Path y y) (Path.refl y) :=
  ⟨⟨fun t => (p t).trans (q t), (p.1.continuous).path_trans q.1.continuous⟩, fun t ht => by
    change (p t).trans (q t) = Path.refl y
    rw [GenLoop.boundary p t ht, GenLoop.boundary q t ht, Path.refl_trans_refl]⟩

lemma genLoopPost_powPath_succ {N : Type*} (s : ℕ) (p : Ω^ N (Path y y) (Path.refl y)) :
    genLoopPost (powPathC y (s + 1)) (powPath_refl y (s + 1)) p =
      ptTrans p (genLoopPost (powPathC y s) (powPath_refl y s) p) := by
  ext t; rfl

lemma genLoopPost_powPath_zero {N : Type*} (p : Ω^ N (Path y y) (Path.refl y)) :
    genLoopPost (powPathC y 0) (powPath_refl y 0) p = GenLoop.const := by
  ext t; rfl

/-- **Pointwise concatenation is concatenation in the shifted coordinate.** -/
lemma loopShiftHomeo_ptTrans (n : ℕ) (p q : Ω^ (Fin (n + 1)) (Path y y) (Path.refl y)) :
    loopShiftHomeo n y (ptTrans p q) =
      GenLoop.transAt (Fin.last (n + 1)) (loopShiftHomeo n y p) (loopShiftHomeo n y q) := by
  ext t
  rw [loopShiftHomeo_apply]
  change ((p _).trans (q _)) _ = (if (t (Fin.last (n + 1)) : ℝ) ≤ 1 / 2 then _ else _)
  have hc : ∀ (v : I), (fun i : Fin (n + 1) => Function.update t (Fin.last (n + 1)) v
      (Fin.castSucc i)) = fun i => t (Fin.castSucc i) := fun v => funext fun i =>
    Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  rw [Path.trans_apply]
  split_ifs with h
  · rw [loopShiftHomeo_apply, hc, Function.update_self]
    congr 1
    ext; rw [Set.projIcc_of_mem]
  · rw [loopShiftHomeo_apply, hc, Function.update_self]
    congr 1
    have h1 := (t (Fin.last (n + 1))).2.2
    ext; rw [Set.projIcc_of_mem]

/-- **The `s`-fold loop power induces `x ↦ x ^ s`** under the one-step loop shift. -/
theorem loopShift_hgMap_powPath (n s : ℕ)
    (a : HomotopyGroup (Fin (n + 1)) (Path y y) (Path.refl y)) :
    loopShiftMulEquiv n y (hgMap (powPathC y s) (powPath_refl y s) a) =
      (loopShiftMulEquiv n y a) ^ s := by
  induction a using Quotient.inductionOn with
  | h p =>
    change loopShiftMulEquiv n y (hgMap _ _ (hgMk p)) = (loopShiftMulEquiv n y (hgMk p)) ^ s
    induction s with
    | zero =>
      rw [pow_zero, hgMap_mk, genLoopPost_powPath_zero]
      exact (loopShiftMulEquiv n y).map_one
    | succ s ih =>
      rw [hgMap_mk, genLoopPost_powPath_succ, pow_succ, ← ih, hgMap_mk]
      change hgMk (loopShiftHomeo n y _) = hgMk (loopShiftHomeo n y _) * hgMk (loopShiftHomeo n y p)
      rw [loopShiftHomeo_ptTrans]
      exact (HomotopyGroup.mul_spec (i := Fin.last (n + 1))).symm

end

end StableAdams.ConnectiveComplexKTheory.SymStab
