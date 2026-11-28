module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.NormalizerAction
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.Reindexing
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.BlockPermutation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block permutations as the symmetries of the sphere products, through the `N`-actions
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {n : ℕ}

/-- The `B`-point `(σ, 1)` of `N_n`. -/
noncomputable def NPermPt (σ : Equiv.Perm (Fin n)) : B ⟶ NSch B n :=
  (torOne (B := B) (n := n)).left ≫
    Sigma.ι (fun _ : Equiv.Perm (Fin n) => (torOpens B n : Scheme.{0})) σ

lemma NPermPt_str (σ : Equiv.Perm (Fin n)) : NPermPt (B := B) σ ≫ NStr B n = 𝟙 B := by
  rw [NPermPt, Category.assoc, ι_NStr, torOne_str]

lemma NPermPt_one : NPermPt (B := B) (n := n) 1 = (NOne (B := B) (n := n)).left := rfl

variable {K : SplitSimplicial B} (A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str) {m : ℕ}
  {s : SimplexCategory} {T : Scheme.{0}}

/-- The action of `N_{m+1}` by the permutation point `(σ, 1)`, in degree `s`. -/
noncomputable def NActPerm (m : ℕ) (s : SimplexCategory) (σ : Equiv.Perm (Fin (m + 1))) :
    B ⨿ (K.smashPow m).obj' s ⟶ B ⨿ (K.smashPow m).obj' s :=
  pullback.lift (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ NPermPt σ)
    (by rw [Category.id_comp, Category.assoc, NPermPt_str, Category.comp_id]) ≫ NActPow A m s

/-- The permutation point `(σ, 1)` acts by the coordinate reindexing `powRe σ`. -/
theorem NActPerm_eq (σ : Equiv.Perm (Fin (m + 1))) : NActPerm A m s σ = powRe K s σ := by
  have e : pullback.lift (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ NPermPt σ)
      (by rw [Category.id_comp, Category.assoc, NPermPt_str, Category.comp_id]) =
      pullback.lift (𝟙 _) ((splitStr ((K.smashPow m).p s) ≫ (torOne (B := B) (n := m + 1)).left) ≫
        Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens B (m + 1) : Scheme.{0})) σ)
        (by rw [Category.id_comp, Category.assoc, ι_NStr, Category.assoc, torOne_str,
          Category.comp_id]) :=
    liftEqG rfl (Category.assoc _ _ _).symm _
  rw [NActPerm, e,
    NActPow_pt σ (𝟙 _) (splitStr ((K.smashPow m).p s) ≫ (torOne (B := B) (n := m + 1)).left)
      (by rw [Category.id_comp, Category.assoc, torOne_str, Category.comp_id]),
    A.powAct_unit σ (Γ := torTuple B m) _ _ _ fun j => by
      rw [torTuple_γ, Category.assoc, torOne_torGL_left, Category.assoc,
        ← Category.assoc _ (torStr _ _), torOne_str, Category.id_comp],
    Category.id_comp]

end StableAdams.AlgebraicPermutativeCategories
