module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.NormalizerAction
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.ConcatenationCoordinates
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block equivariance of the products `τ` and `ε` for the monomial groups
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {i j : ℕ} {T : Scheme.{0}}

/-- Torus concatenation on generalized points, indexed by `Fin (i+j+2)`. -/
noncomputable def torCatPt {T : Over B} (a : T ⟶ TorOver B (i + 1)) (b : T ⟶ TorOver B (j + 1)) :
    T ⟶ TorOver B (i + j + 1 + 1) :=
  (torEquiv T).symm (catFun (torEquiv T a) (torEquiv T b))

lemma torCatPt_torGL {T : Over B} (a : T ⟶ TorOver B (i + 1)) (b : T ⟶ TorOver B (j + 1))
    (k : Fin (i + j + 1 + 1)) :
    torCatPt a b ≫ torGL k = catFun (fun r => a ≫ torGL r) (fun r => b ≫ torGL r) k := by
  apply (glEquiv _).injective
  rw [torGL_points, torCatPt, Equiv.apply_symm_apply]
  by_cases hk : k.val < i + 1
  · rw [catFun_lt _ _ _ hk, catFun_lt _ _ _ hk, torGL_points]
  · rw [catFun_ge _ _ _ hk, catFun_ge _ _ _ hk, torGL_points]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

variable {B : Scheme.{0}} {i j : ℕ}

/-- `catFun` is `Fin.append` reindexed along `(i+1)+(j+1) = i+j+2`. -/
lemma catFun_eq_append {α : Type*} (a : Fin (i + 1) → α) (b : Fin (j + 1) → α) :
    catFun a b = Fin.append a b ∘ (finCongr catIdx).symm := by
  funext k
  by_cases hk : k.val < i + 1
  · rw [catFun_lt _ _ _ hk, Function.comp_apply]
    have e : (finCongr catIdx).symm k = Fin.castAdd (j + 1) ⟨k, hk⟩ := Fin.ext rfl
    rw [e, Fin.append_left]
  · rw [catFun_ge _ _ _ hk, Function.comp_apply]
    have e : (finCongr catIdx).symm k = Fin.natAdd (i + 1) ⟨k - (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e, Fin.append_right]

/-- The block map used for `τ` and `ε` is the block homomorphism `NBlock` on each component
`(σ, τ)`, reindexed along `(i+1)+(j+1) = i+j+2`: the permutation is `Equiv.Perm.blockSum₂ σ τ`
conjugated by
`finCongr`, and the torus part is `torConcat` with the same reindexing. -/
theorem torCatPt_eq_torConcat {T : Over B} (a : T ⟶ TorOver B (i + 1)) (b : T ⟶ TorOver B (j + 1)) :
    torEquiv T (torCatPt a b) = torEquiv T (lift a b ≫ torConcat) ∘ (finCongr catIdx).symm := by
  rw [torCatPt, Equiv.apply_symm_apply, torConcat, torEquiv_comp_symm, catFun_eq_append]
  funext k
  simp only [Function.comp_apply]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) ((finCongr catIdx).symm k)
  · rw [Fin.append_left, Fin.append_left]
    have := congrFun (torEquiv_comp (lift a b) (fst (TorOver B (i + 1)) (TorOver B (j + 1)))) r
    rw [lift_fst] at this
    exact this
  · rw [Fin.append_right, Fin.append_right]
    have := congrFun (torEquiv_comp (lift a b) (snd (TorOver B (i + 1)) (TorOver B (j + 1)))) r
    rw [lift_snd] at this
    exact this

lemma catPerm_eq (σ : Equiv.Perm (Fin (i + 1))) (τ : Equiv.Perm (Fin (j + 1))) :
    catPerm σ τ = (finCongr catIdx).permCongr (Equiv.Perm.blockSum₂ σ τ) := rfl

end StableAdams.AlgebraicPermutativeCategories
