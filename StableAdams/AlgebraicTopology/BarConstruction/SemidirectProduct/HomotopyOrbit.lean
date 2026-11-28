module

public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.Nerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy orbits of a semidirect product acting on a set

For groups `T`, `K`, `φ : K →* MulAut T` and a right action `A` of `T ⋊ K` on a set `X`, the nerve
`X_{h(T ⋊ K)}` (`ptNerve A`) is the diagonal action nerve of `K` acting on the homotopy-orbit nerve
`X_{hT}` of the restricted action (`semiActX`, `(x, t) · σ = (x · σ, φ σ⁻¹ ∘ t)`): `semiFwdX`,
`(x, n_k) ↦ ((x, (φ(g_1⋯g_{k-1}) n_k)_k), (g_k)_k)`, is an isomorphism (`isIso_semiFwdX`). For `X` a point
this is `semiFwd`.
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {T K : Type} [Group T] [Group K] (φ : K →* MulAut T) {X : Type} (A : RightActData X (T ⋊[φ] K))

/-- The restriction of an action of `T ⋊ K` to `T`. -/
def resT : RightActData X T where
  act x t := A.act x (SemidirectProduct.inl t)
  act_one x := by rw [map_one, A.act_one]
  act_mul x s t := by rw [A.act_mul, map_mul]

lemma act_mk (x : X) (l : T) (r : K) :
    A.act x ⟨l, r⟩ = A.act ((resT φ A).act x l) (SemidirectProduct.inr r) := by
  change _ = A.act (A.act x _) _
  rw [A.act_mul]
  congr 1
  exact (SemidirectProduct.inl_left_mul_inr_right (⟨l, r⟩ : T ⋊[φ] K)).symm

lemma inr_mul_inl (σ : K) (t : T) :
    (SemidirectProduct.inr σ : T ⋊[φ] K) * SemidirectProduct.inl (φ σ⁻¹ t) =
      SemidirectProduct.inl t * SemidirectProduct.inr σ := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
    simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, one_mul, map_one, mul_one, map_inv]
    exact MulAut.apply_inv_self _ _ _
  · simp

/-- **`K` acting on the homotopy-orbit nerve `X_{hT}`.** -/
def semiActX : SimpActData (ptNerve (resT φ A)) K where
  act _ :=
    { act := fun p σ => (A.act p.1 (SemidirectProduct.inr σ), fun k => φ σ⁻¹ (p.2 k))
      act_one := fun p => Prod.ext (by rw [map_one, A.act_one]) (funext fun k => by simp)
      act_mul := fun p σ τ => Prod.ext (by rw [A.act_mul, map_mul])
        (funext fun k => by simp [mul_inv_rev, MulAut.mul_apply]) }
  equivariant α p σ := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · change A.act (A.act p.1 (SemidirectProduct.inr σ))
          (SemidirectProduct.inl (prefixProd (fun j => φ σ⁻¹ (p.2 j)) (α.unop.toOrderHom 0))) =
        A.act (A.act p.1 (SemidirectProduct.inl (prefixProd p.2 (α.unop.toOrderHom 0)))) (SemidirectProduct.inr σ)
      rw [A.act_mul, A.act_mul, ← prefixProd_aut, inr_mul_inl]
    · change (prefixProd (fun j => φ σ⁻¹ (p.2 j)) _)⁻¹ * prefixProd (fun j => φ σ⁻¹ (p.2 j)) _ =
        φ σ⁻¹ ((prefixProd p.2 _)⁻¹ * prefixProd p.2 _)
      rw [← prefixProd_aut, ← prefixProd_aut, map_mul, MulEquiv.map_inv (φ σ⁻¹)]

/-- **The semidirect homotopy-orbit comparison** `X_{h(T ⋊ K)} → (X_{hT})_{hK}`. -/
def semiFwdX : ptNerve A ⟶ ptDiag (semiActX φ A) where
  app s := TypeCat.ofHom fun p => ((p.1, tws p.2), rts p.2)
  naturality {s t} α := by
    ext p : 3
    obtain ⟨x, n⟩ := p
    have h := ConcreteCategory.congr_hom ((semiFwd φ).naturality α)
      ((PUnit.unit, n) : (ptDiag (trivData (T ⋊[φ] K))).obj s)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change A.act x (prefixProd n (α.unop.toOrderHom 0)) =
        A.act ((resT φ A).act x (prefixProd (tws n) (α.unop.toOrderHom 0)))
          (SemidirectProduct.inr (prefixProd (rts n) (α.unop.toOrderHom 0)))
      rw [← act_mk, ← prefixProd_left, ← prefixProd_right]
    · exact congrArg (fun z => z.1.2) h
    · exact (congrArg Prod.snd h :)

instance isIso_semiFwdX : IsIso (semiFwdX φ A) := by
  have : ∀ s, IsIso ((semiFwdX φ A).app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' h => ?_, fun q => ⟨(q.1.1, untw φ q.1.2 q.2), ?_⟩⟩
    · obtain ⟨x, n⟩ := p
      obtain ⟨x', n'⟩ := p'
      have h0 : x = x' := congrArg (fun z => z.1.1) h
      have h1 : tws n = tws n' := congrArg (fun z => z.1.2) h
      have h2 : rts n = rts n' := congrArg Prod.snd h
      refine Prod.ext h0 ?_
      change n = n'
      rw [← untw_tws φ n, ← untw_tws φ n', h1, h2]
    · obtain ⟨⟨x, t⟩, g⟩ := q
      change ((x, tws (untw φ t g)), rts (untw φ t g)) = ((x, t), g)
      rw [tws_untw, rts_untw]
  exact NatIso.isIso_of_isIso_app _

end StableAdams.ArithmeticFractureSquare.PointNerve
