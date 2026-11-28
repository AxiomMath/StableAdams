module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The canonical identifications `C_{/∅} = C` and `J_q(Δ[m]) = Δ[q + 1 + m]`
-/

open CategoryTheory Simplicial Opposite SimplexCategory

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex Finset

variable {q r m : ℕ}

/-- **`J_q(Δ[m]) = Δ[q + 1 + m]`**, and more generally `Δ[r] ⋆ Δ[m]` is the full simplex. -/
lemma join_top_top : join (⊤ : (Δ[r] : SSet.{u}).Subcomplex) (⊤ : (Δ[m] : SSet.{u}).Subcomplex) = ⊤ := by
  ext U x
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact ⟨le_top, le_top⟩

/-- The join with the empty complex is the prefix face. -/
lemma join_bot (A : (Δ[r] : SSet.{u}).Subcomplex) {U : SimplexCategoryᵒᵖ}
    (x : (join A (⊥ : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}).obj U) (k : Fin (U.unop.len + 1)) :
    ((objEquiv x.1).toOrderHom k).val < r + 1 := by
  by_contra hk
  have h : face (sufSet (objEquiv x.1)) ≤ face.{u} (∅ : Finset (Fin (m + 1))) := by
    rw [face_empty]; exact x.2.2
  rw [face_le_face_iff] at h
  have hlt : ((objEquiv x.1).toOrderHom k).val < r + 1 + m + 1 := ((objEquiv x.1).toOrderHom k).2
  have : (⟨((objEquiv x.1).toOrderHom k).val - (r + 1), by omega⟩ : Fin (m + 1)) ∈ sufSet (objEquiv x.1) :=
    (mem_sufSet _ _).2 ⟨k, Fin.ext (by simp only [suf]; omega)⟩
  exact Finset.notMem_empty _ (h this)

lemma preIncl_bijective (U : SimplexCategoryᵒᵖ) :
    Function.Bijective ((preIncl (q := q) (⊥ : (Δ[m] : SSet.{u}).Subcomplex)).app U) := by
  refine ⟨fun y y' h => ?_, fun x => ?_⟩
  · have e := congrArg (fun z : (J q (⊥ : (Δ[m] : SSet.{u}).Subcomplex)).obj U => objEquiv z.1) h
    change objEquiv y ≫ preHom m = objEquiv y' ≫ preHom m at e
    apply objEquiv.injective
    ext k : 3
    have := congrArg (fun z => (z.toOrderHom k).val) e
    exact Fin.ext this
  · let yf : Fin (U.unop.len + 1) →o Fin (q + 1) :=
      ⟨fun k => ⟨((objEquiv x.1).toOrderHom k).val, join_bot ⊤ x k⟩, fun k k' hkk' =>
        (objEquiv x.1).toOrderHom.monotone hkk'⟩
    refine ⟨objEquiv.symm (Hom.mk yf), Subtype.ext (objEquiv.injective ?_)⟩
    ext k : 3
    rfl

instance isIso_preIncl_bot : IsIso (preIncl (q := q) (⊥ : (Δ[m] : SSet.{u}).Subcomplex)) := by
  have : ∀ U, IsIso ((preIncl (q := q) (⊥ : (Δ[m] : SSet.{u}).Subcomplex)).app U) := fun U =>
    (isIso_iff_bijective _).2 (preIncl_bijective U)
  exact NatIso.isIso_of_isIso_app _

/-- **`C_{/∅} = C`**: prefix restriction is an isomorphism for the empty suffix. -/
instance isIso_sliceProj_bot {C : SSet.{u}} (τ : ((⊥ : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C) :
    IsIso (sliceProj ⊥ τ) := by
  have : ∀ U, IsIso ((sliceProj ⊥ τ).app U) := fun U => by
    refine (isIso_iff_bijective _).2 ⟨fun f g h => ?_, fun c => ?_⟩
    · apply Subtype.ext
      have e : preIncl ⊥ ≫ f.1 = preIncl ⊥ ≫ g.1 := yonedaEquiv.injective h
      exact (cancel_epi _).1 e
    · refine ⟨⟨inv (preIncl ⊥) ≫ yonedaEquiv.symm c, Subsingleton.elim _ _⟩, ?_⟩
      change yonedaEquiv (preIncl ⊥ ≫ inv (preIncl ⊥) ≫ yonedaEquiv.symm c) = c
      rw [IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app _

end OrdJoin

end StableAdams.SectionedFibrationClassification
