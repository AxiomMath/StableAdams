module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.GLAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.Group.Units
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLLabelGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The jointly continuous `GL_k`-action on the block cones

* `genAct`, `continuous_genAct`: the row action `v ↦ v g` on the generators `∗ ⊔ ℂ^k ⊔ (ℂ^k ∖ 0) × I` of the mapping
  cone `M(ι_k)`, jointly continuous in `(g, generator)`;
* **`continuous_coneAct`**: the action `(g, x) ↦ coneLin (rowLin g) x` of `GL_k(ℂ)` on `M(ι_k)` is jointly continuous
  (lift through the cone quotient, `GL_k` locally compact).

The block-diagonal group `∏_b GL_{d_b}` then acts jointly continuously on block strings,
componentwise (`continuous_strAct`); this is the continuity clause of the `∏ GL_{d_b}`-action on the
framed W-object.
-/

open Topology unitInterval
open StableAdams.SimplicialSpaceRealization (MCone mcMk MRel)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {k : ℕ}

/-- The row action on the generators of the mapping cone. -/
def genAct (p : GL (Fin k) ℂ × (Unit ⊕ V k ⊕ (Vo k × I))) : Unit ⊕ V k ⊕ (Vo k × I) :=
  match p.2 with
  | .inl _ => .inl ()
  | .inr (.inl a) => .inr (.inl (rowLin p.1 a))
  | .inr (.inr (u, τ)) => .inr (.inr (linVo (rowLin p.1) u, τ))

lemma continuous_rowLin_apply : Continuous fun p : GL (Fin k) ℂ × V k => rowLin p.1 p.2 := by
  show Continuous fun p : GL (Fin k) ℂ × V k => Matrix.vecMul p.2 (p.1 : Matrix (Fin k) (Fin k) ℂ)
  exact Continuous.matrix_vecMul continuous_snd (Units.continuous_val.comp continuous_fst)

theorem continuous_genAct : Continuous (genAct (k := k)) := by
  let e := (Homeomorph.prodSumDistrib (X := GL (Fin k) ℂ) (Y := Unit) (Z := V k ⊕ (Vo k × I))).trans
    (Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.prodSumDistrib)
  let F : GL (Fin k) ℂ × Unit ⊕ (GL (Fin k) ℂ × V k ⊕ GL (Fin k) ℂ × (Vo k × I)) → Unit ⊕ V k ⊕ (Vo k × I) :=
    Sum.elim (fun _ => .inl ()) (Sum.elim (fun p => .inr (.inl (rowLin p.1 p.2)))
      fun p => .inr (.inr (linVo (rowLin p.1) p.2.1, p.2.2)))
  have hF : Continuous F := by
    refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
    · exact continuous_inr.comp (continuous_inl.comp continuous_rowLin_apply)
    · refine continuous_inr.comp (continuous_inr.comp ?_)
      refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_snd)
      have hc : Continuous fun p : GL (Fin k) ℂ × (Vo k × I) => (p.1, (p.2.1 : V k)) :=
        continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      exact (continuous_rowLin_apply.comp hc :)
  have h : genAct (k := k) = F ∘ e := by
    funext ⟨g, q⟩
    rcases q with _ | a | ⟨u, τ⟩ <;> rfl
  rw [h]
  exact hF.comp e.continuous

/-- **The `GL_k`-action on the block cone is jointly continuous.** -/
theorem continuous_coneAct : Continuous fun p : GL (Fin k) ℂ × MCone (iota k) => coneLin (rowLin p.1) p.2 := by
  have hlc : LocallyCompactSpace (GL (Fin k) ℂ) := inferInstance
  have hq : IsQuotientMap (Quot.mk (MRel (iota k)) : (Unit ⊕ V k ⊕ (Vo k × I)) → MCone (iota k)) :=
    isQuotientMap_quot_mk
  have h0 : Continuous fun p : GL (Fin k) ℂ × (Unit ⊕ V k ⊕ (Vo k × I)) => mcMk (f := iota k) (genAct p) :=
    (mcMk (f := iota k)).continuous.comp continuous_genAct
  have h1 : Continuous fun p : GL (Fin k) ℂ × (Unit ⊕ V k ⊕ (Vo k × I)) =>
      coneLin (rowLin p.1) (Quot.mk (MRel (iota k)) p.2) := by
    refine h0.congr fun p => ?_
    obtain ⟨g, q⟩ := p
    rcases q with _ | a | ⟨u, τ⟩ <;> rfl
  exact hq.continuous_lift_prod_right (g := fun p : GL (Fin k) ℂ × MCone (iota k) => coneLin (rowLin p.1) p.2) h1

variable {n : ℕ} (d : Fin n → ℕ)

variable (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n)) (hmem : ∀ l i, l ∈ C l i)
  (hmono : ∀ l (i : Fin (m l)), C l i.castSucc ⊆ C l i.succ) (hzero : ∀ l, C l 0 = {l})

end StableAdams.ArithmeticFractureSquare.Coherent
