module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainEnrichedFunctor
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The cosimplicial identities for `F[•]` and the naturality of `θ`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v

open SSet

section Natural

variable {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)

lemma uMax_image {i j : Fin (m + 1)} (S : Set (Fin (m + 1))) (hi : i ∈ S) (hSi : ∀ s ∈ S, i ≤ s)
    (r : Gap (α.toOrderHom i) (α.toOrderHom j)) (S' : Set (Fin (n + 1)))
    (hS' : ∀ s, s ∈ S' ↔ ∃ t ∈ S, α.toOrderHom t = s) (hi' : α.toOrderHom i ∈ S') :
    uMax S' hi' r = α.toOrderHom (uMax S hi (ell α r)) := by
  obtain ⟨hu1, hu2, hu3⟩ := uMax_spec S hi (ell α r)
  refine uMax_eq _ _ r _ ((hS' _).2 ⟨_, hu1, rfl⟩) ?_ ?_
  · rcases (hSi _ hu1).lt_or_eq with hlt | heq
    · by_contra hc
      have := (ell_spec α r).2 _ hlt (le_trans hu2.le (ell α r).2.2) (not_lt.1 hc)
      exact absurd hu2 (not_lt.2 this)
    · rw [← heq]; exact r.2.1
  · intro s hs hsr
    obtain ⟨t, ht, rfl⟩ := (hS' s).1 hs
    have htl : t < (ell α r).1 := by
      by_contra hc
      exact absurd (le_trans (ell_spec α r).1 (α.toOrderHom.monotone (not_lt.1 hc))) (not_le.2 hsr)
    exact α.toOrderHom.monotone (hu3 t ht htl)

/-- **`θ` is cosimplicial**: `F(α) θ_m = θ_n T(α)`. -/
theorem theta_natural :
    (theta.{v} m).comp SSet.{v} (fOp.{v} α) =
      (SimplicialThickening.functor α.toOrderHom.uliftMap).comp SSet.{v} (theta.{v} n) := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun a b => ?_
  change ((theta.{v} m).comp SSet.{v} (fOp.{v} α)).map a b ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => homT_ext fun r => ?_)
  obtain ⟨⟨q⟩⟩ := U
  change (SSet.stdSimplex.map α).app _ (stdSimplex.objEquiv.symm _) = stdSimplex.objEquiv.symm _
  refine objEquiv_symm_congr fun v => ?_
  refine (uMax_image α (pathSet (x.obj v)) (pathSet_left (x.obj v)) (fun s hs => (x.obj v).left_le _ hs) r _
    (fun s => ?_) (pathSet_left _)).symm
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨t.down, ht, congrArg ULift.down e⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ULift.up t, ht, rfl⟩

end Natural

end FreeChain

end StableAdams.SectionedFibrationClassification
