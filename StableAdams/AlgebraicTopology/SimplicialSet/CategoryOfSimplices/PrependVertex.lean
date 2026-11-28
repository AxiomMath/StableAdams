module

public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMap
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMapOnChains
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {K : SSet.{u}} {B : Type u} [SmallCategory B] (π : K ⟶ nerve B)

private theorem arrowOfIndices {n : ℕ} (d : ComposableArrows B n)
    {a b a' b' : Fin (n + 1)} (h : a ≤ b) (h' : a' ≤ b')
    (ha : a = a') (hb : b = b') :
    Arrow.mk (d.map (homOfLE h)) = Arrow.mk (d.map (homOfLE h')) := by
  subst a'
  subst b'
  rfl

theorem firstTag_arrow {s t : simplexCategoryOf K} (f : s ⟶ t) :
    Arrow.mk ((firstTag π).map f) = Arrow.mk
      ((π.app s.objDown.1 s.objDown.2).map
        (homOfLE (Fin.zero_le (f.down.hom.unop.toOrderHom 0)))) := by
  let c := ComposableArrows.mk₁ f
  let d := π.app s.objDown.1 s.objDown.2
  have h := congrArg (fun a : ComposableArrows B 1 => Arrow.mk a.hom) (firstTag_onChain π c)
  have le := (firstIndices c).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  change Arrow.mk ((firstTag π).map f) = Arrow.mk (d.map (homOfLE le)) at h
  exact h.trans (arrowOfIndices d le _ (firstIndices_zero c) (firstIndices_edge f))

def prependZero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    { toFun := Fin.cases 0 θ.toOrderHom
      monotone' := by
        intro a b h
        induction a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a =>
          induction b using Fin.cases with
          | zero => exact False.elim ((not_le_of_gt a.succ_pos) h)
          | succ b => exact θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h) }

def extendZero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := Fin.cases 0 (fun i => (θ.toOrderHom i).succ)
      monotone' := by
        intro a b h
        induction a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a =>
          induction b using Fin.cases with
          | zero => exact False.elim ((not_le_of_gt a.succ_pos) h)
          | succ b => exact Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)) }

theorem succ_prependZero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.δ 0 ≫ prependZero θ = θ := by
  ext i
  rfl

theorem extendZero_prependZero {l m n : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    extendZero φ ≫ prependZero θ = prependZero (φ ≫ θ) := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

open Limits

end StableAdams.EvenPicardSpectrum.MayRectification
