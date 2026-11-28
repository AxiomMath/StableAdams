module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.ConcatenationNaturality
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.FiberPower
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smash powers of morphisms on points, and naturality of the coordinate reindexings

The smash power `φ^{∧(n+1)}` of a morphism of split simplicial
objects acts on complement points coordinatewise, collapsing to the basepoint as soon as one
coordinate does; consequently it commutes with every coordinate reindexing along a surjection, so in
particular with the block-swap symmetry maps.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K L : SplitSimplicial B} (φ : Hom K L) {s : SimplexCategory} {T : C}

lemma smashPowHom_hom_succ (n : ℕ) : ((smashPowHom φ (n + 1)).app s).hom =
    smashMap ((smashPowHom φ n).app s) (φ.app s) := rfl

/-- The smash power of a morphism on a complement point all of whose coordinates survive. -/
theorem powHom_survive : ∀ (n : ℕ) (x : T ⟶ (K.smashPow n).obj' s) (z : Fin (n + 1) → (T ⟶ L.obj' s))
    (hz : ∀ j, x ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom = z j ≫ coprod.inr),
    x ≫ coprod.inr ≫ ((smashPowHom φ n).app s).hom =
      liftN (x ≫ (K.smashPow n).p s) n z (fun j => by
        have := hz j =≫ splitStr (L.p s)
        simp only [Category.assoc, SplitHom.comm, inr_splitStr, prj_p] at this
        exact this.symm) ≫ coprod.inr
  | 0, x, z, hz => (congrArg (x ≫ ·) (Category.id_comp _)).symm.trans (hz 0)
  | n + 1, x, z, hz => by
    rw [smashPowHom_hom_succ]
    erw [inr_smashMap_pt]
    have ih := powHom_survive n (x ≫ pullback.fst _ _) (fun i => z i.castSucc) (fun i => by
      have := hz i.castSucc
      rw [prj_castSucc] at this
      exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Category.assoc _ _ _).symm).trans this))
    have hl := hz (Fin.last _)
    rw [prj_last] at hl
    refine (lift_smashQ_of_inr _ _ _ _ _ ((Category.assoc _ _ _).symm.trans ih) hl).trans ?_
    congr 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact (liftN_indep _ _ _ _).trans (pullback.lift_fst _ _ _).symm
    · rw [pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).symm

/-- The smash power of a morphism on a complement point with a collapsing coordinate. -/
theorem powHom_collapse : ∀ (n : ℕ) (x : T ⟶ (K.smashPow n).obj' s) (j : Fin (n + 1)) (c : T ⟶ B)
    (hc : x ≫ K.prj s n j ≫ coprod.inr ≫ (φ.app s).hom = c ≫ coprod.inl),
    x ≫ coprod.inr ≫ ((smashPowHom φ n).app s).hom = c ≫ coprod.inl
  | 0, x, j, c, hc => by
    rw [Subsingleton.elim (α := Fin 1) j 0] at hc
    exact (congrArg (x ≫ ·) (Category.id_comp _)).symm.trans hc
  | n + 1, x, j, c, hc => by
    rw [smashPowHom_hom_succ]
    erw [inr_smashMap_pt]
    induction j using Fin.lastCases with
    | last =>
      rw [prj_last] at hc
      exact lift_smashQ_of_right _ _ _ c hc
    | cast i =>
      rw [prj_castSucc] at hc
      have ih := powHom_collapse n (x ≫ pullback.fst _ _) i c
        ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Category.assoc _ _ _).symm).trans hc))
      exact lift_smashQ_of_left _ _ _ c ((Category.assoc _ _ _).symm.trans ih)

variable {m n : ℕ}

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
