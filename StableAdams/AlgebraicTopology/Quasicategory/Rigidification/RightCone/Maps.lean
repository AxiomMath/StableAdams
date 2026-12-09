module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.GadgetBar
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.SimplexCategoryBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint maps between right cones

* `rc_endpt_eq_rcF`: every endpoint-preserving map `Rᵐ ⟶ Rⁿ` is `rcF α` for an ordinal map
  `α : [m] → [n]`; `rcF_injective`: `α` is unique.
* **`rcSelfIso`**: `Map^R_{Rⁿ}(r0, r1) ≅ Δ[n]`; hence `wcontr_rmap_rc`: the right mapping space of a
  right cone between its two vertices is weakly contractible.
* `hatR_injective`; **`dE` is fully faithful** (`dE_full`, `dE_faithful`): the right-cone functor
  `Δ ↓ Map^R_E(x, y) ⥤ (𝒢 ↓ E)_{x,y}` is an isomorphism onto the full subcategory of right cones.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
open StableAdams.SectionedFibrationClassification.MappingSpace (RMap cst ini fin)

variable {m n : ℕ}

/-! ### Classification of endpoint maps -/

lemma rcF_top (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (rcF.{u} α).app _ (topR m) = ts (extT α) (extT_last α) :=
  ts_eq (Category.id_comp _) _ _

lemma extT_injective : Function.Injective (extT (n' := m) (n := n)) := by
  intro α α' h
  ext t : 3
  have := congrArg (fun g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ => g.toOrderHom t.castSucc) h
  simp only [extT_castSucc] at this
  exact Fin.castSucc_injective _ this

/-- **`rcF` is injective.** -/
lemma rcF_injective : Function.Injective (rcF.{u} (n' := m) (n := n)) := by
  intro α α' h
  have := congrArg (fun f : RC.{u} m ⟶ RC.{u} n => f.app _ (topR m)) h
  rw [rcF_top, rcF_top] at this
  exact extT_injective (ts_inj this)

lemma map_ini_ts {k : ℕ} (β : ⦋k + 1⦌ ⟶ ⦋n + 1⦌) (hβ)
    (h : (RC.{u} n).map (ini k).op (ts β hβ) = bp n k) :
    (ini k ≫ β).toOrderHom (Fin.last k) ≠ Fin.last (n + 1) := by
  intro hc
  rw [map_ts_pos _ _ _ hc] at h
  exact ts_ne_bp _ _ h

/-- **Every endpoint-preserving map `Rᵐ ⟶ Rⁿ` is `rcF α`.** -/
theorem rc_endpt_eq_rcF (f : RC.{u} m ⟶ RC.{u} n) (h0 : f.app _ (r0 m) = r0 n)
    (h1 : f.app _ (r1 m) = r1 n) : ∃ α : ⦋m⦌ ⟶ ⦋n⦌, f = rcF α := by
  obtain ⟨hi, hf⟩ := top_mem f h0 h1
  rcases cases_simplex (f.app _ (topR m)) with h | ⟨β, hβ, h⟩
  · exfalso
    rw [h] at hf
    exact r0_ne_r1 hf
  · rw [h] at hi
    obtain ⟨α, hα⟩ := factor_ini (ini m ≫ β) (map_ini_ts β hβ hi)
    refine ⟨α, rc_hom_ext (h0.trans (rcF_r0 α).symm) ?_⟩
    rw [h, rcF_top]
    refine ts_eq ?_ _ _
    ext t : 3
    induction t using Fin.lastCases with
    | last => exact hβ.trans (extT_last α).symm
    | cast t =>
      rw [extT_castSucc]
      have := congrArg (fun g : ⦋m⦌ ⟶ ⦋n + 1⦌ => g.toOrderHom t) hα
      change β.toOrderHom ((Fin.last _).succAbove t) =
        (Fin.last _).succAbove (α.toOrderHom t) at this
      rwa [Fin.succAbove_last, Fin.succAbove_last] at this

/-! ### `hat` is injective; `Map^R_{Rⁿ}(r0, r1) ≅ Δ[n]` -/

section Hat

variable {E : SSet.{u}} {x y : E _⦋0⦌}

lemma hatR_injective : Function.Injective (hatR (E := E) (x := x) (y := y) (n := n)) := by
  intro σ σ' h
  exact rmEquiv.injective (Subtype.ext h)

@[simp] lemma hatR_symm (f : {f : RC.{u} n ⟶ E // f.app _ (r0 n) = x ∧ f.app _ (r1 n) = y}) :
    hatR (rmEquiv.symm f) = f.1 :=
  congrArg Subtype.val (rmEquiv.apply_symm_apply f)

end Hat

/-- The `k`-simplex of `Map^R_{Rⁿ}(r0, r1)` of an ordinal map `[k] → [n]`. -/
noncomputable def rcPt {k : ℕ} (α : ⦋k⦌ ⟶ ⦋n⦌) : (MR (RC.{u} n) (r0 n) (r1 n)) _⦋k⦌ :=
  rmEquiv.symm ⟨rcF α, rcF_r0 α, rcF_r1 α⟩

lemma hatR_rcPt {k : ℕ} (α : ⦋k⦌ ⟶ ⦋n⦌) : hatR (rcPt.{u} α) = rcF α := hatR_symm _

/-- `Δ[n] ⟶ Map^R_{Rⁿ}(r0, r1)`. -/
noncomputable def rcSelfHom (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ MR (RC.{u} n) (r0 n) (r1 n) where
  app U := ↾fun α => rcPt (SSet.stdSimplex.objEquiv.{u} α)
  naturality U V θ := by
    ext α
    apply hatR_injective
    change hatR (rcPt (SSet.stdSimplex.objEquiv.{u} ((Δ[n] : SSet.{u}).map θ α))) =
      hatR ((MR (RC.{u} n) (r0 n) (r1 n)).map θ.unop.op (rcPt (SSet.stdSimplex.objEquiv.{u} α)))
    rw [hatR_map, hatR_rcPt, hatR_rcPt, ← rcF_comp]
    rfl

lemma rcSelfHom_bijective (U : SimplexCategoryᵒᵖ) :
    Function.Bijective ((rcSelfHom.{u} n).app U) := by
  refine ⟨fun α α' h => ?_, fun σ => ?_⟩
  · have h' := congrArg hatR h
    change hatR (rcPt _) = hatR (rcPt _) at h'
    rw [hatR_rcPt, hatR_rcPt] at h'
    exact SSet.stdSimplex.objEquiv.{u}.injective (rcF_injective h')
  · obtain ⟨α, hα⟩ := rc_endpt_eq_rcF (hatR σ) (hatR_r0 σ) (hatR_r1 σ)
    refine ⟨SSet.stdSimplex.objEquiv.{u}.symm α, hatR_injective ?_⟩
    change hatR (rcPt (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm α))) = _
    rw [Equiv.apply_symm_apply, hatR_rcPt, hα]

instance isIso_rcSelfHom : IsIso (rcSelfHom.{u} n) := by
  have : ∀ U, IsIso ((rcSelfHom.{u} n).app U) := fun U =>
    (isIso_iff_bijective _).2 (rcSelfHom_bijective U)
  exact NatIso.isIso_of_isIso_app _

/-- **`Map^R_{Rⁿ}(r0, r1) ≅ Δ[n]`.** -/
noncomputable def rcSelfIso (n : ℕ) : MR (RC.{u} n) (r0 n) (r1 n) ≅ (Δ[n] : SSet.{u}) :=
  (asIso (rcSelfHom.{u} n)).symm

/-- **The right mapping space of a right cone is weakly contractible.** -/
theorem wcontr_rmap_rc (n : ℕ) : WContr (MR (RC.{u} n) (r0 n) (r1 n)) :=
  (weak_iff_of_weak_source _ (SSetW.isWeakEquivalence_of_isIso (rcSelfIso.{u} n).hom)).2
    (wcontr_std n)

/-! ### `d_E` is fully faithful -/

section DE

variable (E : SSet.{u}) (x y : E _⦋0⦌)

instance dE_faithful : (dE E x y).Faithful where
  map_injective {_ _} _ _ h := sx_hom_ext (rcF_injective (congrArg Subtype.val h))

lemma dE_preimage_mem {a b : SxO (MR E x y)} (g : (dE E x y).obj a ⟶ (dE E x y).obj b)
    (α : ⦋a.n⦌ ⟶ ⦋b.n⦌) (hα : g.1 = rcF α) : (MR E x y).map α.op b.σ = a.σ := by
  apply hatR_injective
  rw [hatR_map, ← hα]
  exact g.2.2.2

instance dE_full : (dE E x y).Full where
  map_surjective {a b} g := by
    obtain ⟨α, hα⟩ := rc_endpt_eq_rcF g.1 g.2.1 g.2.2.1
    exact ⟨⟨⟨α⟩, dE_preimage_mem E x y g α hα⟩, gHom_ext hα.symm⟩

end DE

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
