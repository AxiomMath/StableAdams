module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.TrivialPlane
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionPi0
import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquivConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree zero: `π₀(T) ≃ ℤ` by virtual rank, and `H₀(T)` as the free module on components

* **`joined_of_vrank_eq`**: two points of the telescope with the same virtual rank are joined by a path;
* **`pi0T : ZerothHomotopy T ≃ ℤ`** by virtual rank (`pi0T_mk`);
* `h0T : H₀(Sing T; ℤ) ≅ ∐_ℤ ℤ`, from the Mathlib `homology₀Iso` and `zerothHomotopyEquiv`,
  reindexed along `pi0T`.
-/

open CategoryTheory Limits Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

theorem vrank_eq_of_joined {z w : Tel} (h : Joined z w) : vrank z = vrank w := by
  obtain ⟨γ⟩ := h
  have := PreconnectedSpace.constant inferInstance (continuous_vrank.comp γ.continuous) (x := 0) (y := 1)
  simpa only [Function.comp_apply, Path.source, Path.target] using this

/-- **Same virtual rank ⇒ joined.** -/
theorem joined_of_vrank_eq {z w : Tel} (h : vrank z = vrank w) : Joined z w := by
  obtain ⟨k, p, rfl⟩ := Union.exists_stg padT z
  obtain ⟨k', p', rfl⟩ := Union.exists_stg padT w
  have e1 : stgT k p = stgT (k + k') (shiftT^[k'] p) := (stgT_shIt k p k').symm
  have e2 : stgT k' p' = stgT (k + k') (shiftT^[k] p') := by
    rw [Nat.add_comm]; exact (stgT_shIt k' p' k).symm
  change vrank (stgT k p) = vrank (stgT k' p') at h
  change Joined (stgT k p) (stgT k' p')
  rw [e1, e2] at h ⊢
  rw [vrank_stgT, vrank_stgT] at h
  have hr : (shiftT^[k'] p).1 = (shiftT^[k] p').1 := by exact_mod_cast (sub_left_inj.1 h)
  exact (joined_sigma_of_fst hr).map (Union.continuous_stg padT (k + k'))

/-- The standard point of virtual rank `d`. -/
def vrankPtT (d : ℤ) : Tel := stgT (-d).toNat ⟨d.toNat, trivPlane d.toNat⟩

theorem vrank_vrankPtT (d : ℤ) : vrank (vrankPtT d) = d := by
  rw [vrankPtT, vrank_stgT]
  show ((d.toNat : ℕ) : ℤ) - ((-d).toNat : ℕ) = d
  omega

/-- **`π₀(T) ≃ ℤ`, by virtual rank.** -/
noncomputable def pi0T : ZerothHomotopy Tel ≃ ℤ where
  toFun := Quotient.lift vrank fun _ _ h => vrank_eq_of_joined h
  invFun d := ZerothHomotopy.mk (vrankPtT d)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h z => exact Quotient.sound (joined_of_vrank_eq (vrank_vrankPtT (vrank z)))
  right_inv d := vrank_vrankPtT d

theorem pi0T_mk (z : Tel) : pi0T (ZerothHomotopy.mk z) = vrank z := rfl

/-- `H₀(Sing T; ℤ) ≅ ∐_ℤ ℤ`. -/
noncomputable def h0T :
    (TopCat.toSSet.obj (TopCat.of Tel)).homology (ModuleCat.of ℤ ℤ) 0 ≅ ∐ fun _ : ℤ => ModuleCat.of ℤ ℤ :=
  (TopCat.toSSet.obj (TopCat.of Tel)).homology₀Iso (ModuleCat.of ℤ ℤ) ≪≫
    Sigma.reindex ((TopCat.zerothHomotopyEquiv (X := TopCat.of Tel)).symm.trans pi0T)
      (fun _ : ℤ => ModuleCat.of ℤ ℤ)

end StableAdams.ConnectiveComplexKTheory.KGeom
