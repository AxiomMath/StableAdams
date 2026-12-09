module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SphereFactorSplitting
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of a semidirect product as a homotopy-orbit nerve

For groups `T`, `K` and `φ : K →* MulAut T`, the nerve `B(T ⋊ K)` (`ptDiag (trivData (T ⋊[φ] K))`) is the
diagonal action nerve of `K` acting on `B T` by automorphisms (`semiAct`): the comparison `semiFwd`,
`(n_k, g_k) ↦ ((φ(g_1⋯g_{k-1}) n_k)_k, (g_k)_k)`, is an isomorphism (`isIso_semiFwd`).
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {T K : Type} [Group T] [Group K] (φ : K →* MulAut T)

lemma prefixProd_aut (f : MulAut T) {r : ℕ} (t : Fin r → T) (m : Fin (r + 1)) :
    f (prefixProd t m) = prefixProd (fun k => f (t k)) m :=
  prefixProd_map f.toMonoidHom t m

/-- **`K` acting on `B T` by automorphisms** (on the right, through `σ ↦ φ σ⁻¹`). -/
def semiAct : SimpActData (ptDiag (trivData T)) K where
  act _ :=
    { act := fun x σ => (x.1, fun k => φ σ⁻¹ (x.2 k))
      act_one := fun x => Prod.ext rfl (funext fun k => by simp)
      act_mul := fun x σ τ => Prod.ext rfl (funext fun k => by simp [mul_inv_rev, MulAut.mul_apply]) }
  equivariant α x σ := by
    refine Prod.ext rfl (funext fun k => ?_)
    change (prefixProd (fun j => φ σ⁻¹ (x.2 j)) _)⁻¹ * prefixProd (fun j => φ σ⁻¹ (x.2 j)) _ =
      φ σ⁻¹ ((prefixProd x.2 _)⁻¹ * prefixProd x.2 _)
    rw [← prefixProd_aut, ← prefixProd_aut, map_mul, MulEquiv.map_inv (φ σ⁻¹)]

variable {φ}

/-- The right parts of a string in `T ⋊ K`. -/
abbrev rts {r : ℕ} (x : Fin r → T ⋊[φ] K) : Fin r → K := fun k => (x k).right

/-- The twisted left parts `t_k = φ(g_1⋯g_{k-1}) n_k`. -/
abbrev tws {r : ℕ} (x : Fin r → T ⋊[φ] K) : Fin r → T := fun k => φ (prefixProd (rts x) k.castSucc) (x k).left

lemma prefixProd_right {r : ℕ} (x : Fin r → T ⋊[φ] K) (m : Fin (r + 1)) :
    (prefixProd x m).right = prefixProd (rts x) m :=
  prefixProd_map (SemidirectProduct.rightHom) x m

lemma prefixProd_left {r : ℕ} (x : Fin r → T ⋊[φ] K) (m : Fin (r + 1)) :
    (prefixProd x m).left = prefixProd (tws x) m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [prefixProd_succ, prefixProd_succ, SemidirectProduct.mul_left, ih, prefixProd_right]

lemma diff_left {r : ℕ} (x : Fin r → T ⋊[φ] K) (a b : Fin (r + 1)) :
    ((prefixProd x a)⁻¹ * prefixProd x b).left =
      φ (prefixProd (rts x) a)⁻¹ ((prefixProd (tws x) a)⁻¹ * prefixProd (tws x) b) := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right, prefixProd_right,
    prefixProd_left, prefixProd_left, map_mul]

lemma prefixProd_diff {H : Type} [Group H] {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (g : Fin r → H) (m : Fin (q + 1)) :
    prefixProd (fun j : Fin q => (prefixProd g (α.toOrderHom j.castSucc))⁻¹ * prefixProd g (α.toOrderHom j.succ)) m =
      (prefixProd g (α.toOrderHom 0))⁻¹ * prefixProd g (α.toOrderHom m) := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, ih]; group

variable (φ)

/-- **The semidirect nerve comparison.** -/
def semiFwd : ptDiag (trivData (T ⋊[φ] K)) ⟶ ptDiag (semiAct (T := T) φ) where
  app s := TypeCat.ofHom fun p => ((p.1, tws p.2), rts p.2)
  naturality {s t} α := by
    ext p : 3
    obtain ⟨u, x⟩ := p
    refine Prod.ext (Prod.ext rfl (funext fun k => ?_)) (funext fun k => ?_)
    · change φ (prefixProd (fun j => ((prefixProd x (α.unop.toOrderHom j.castSucc))⁻¹ *
          prefixProd x (α.unop.toOrderHom j.succ)).right) k.castSucc)
          (((prefixProd x (α.unop.toOrderHom k.castSucc))⁻¹ * prefixProd x (α.unop.toOrderHom k.succ)).left) =
        φ (prefixProd (rts x) (α.unop.toOrderHom 0))⁻¹
          ((prefixProd (tws x) (α.unop.toOrderHom k.castSucc))⁻¹ * prefixProd (tws x) (α.unop.toOrderHom k.succ))
      have hr : (fun j : Fin t.unop.len => ((prefixProd x (α.unop.toOrderHom j.castSucc))⁻¹ *
          prefixProd x (α.unop.toOrderHom j.succ)).right) = fun j =>
          (prefixProd (rts x) (α.unop.toOrderHom j.castSucc))⁻¹ * prefixProd (rts x) (α.unop.toOrderHom j.succ) := by
        funext j
        rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, prefixProd_right, prefixProd_right]
      rw [hr, prefixProd_diff, diff_left, map_mul, map_inv, MulAut.mul_apply]
      simp
    · change ((prefixProd x _)⁻¹ * prefixProd x _).right = (prefixProd (rts x) _)⁻¹ * prefixProd (rts x) _
      rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, prefixProd_right, prefixProd_right]

/-- The inverse of the twist. -/
def untw {r : ℕ} (t : Fin r → T) (g : Fin r → K) : Fin r → T ⋊[φ] K :=
  fun k => ⟨(φ (prefixProd g k.castSucc))⁻¹ (t k), g k⟩

lemma rts_untw {r : ℕ} (t : Fin r → T) (g : Fin r → K) : rts (untw φ t g) = g := rfl

lemma tws_untw {r : ℕ} (t : Fin r → T) (g : Fin r → K) : tws (untw φ t g) = t := by
  funext k
  change φ (prefixProd g k.castSucc) ((φ (prefixProd g k.castSucc))⁻¹ (t k)) = t k
  exact MulAut.apply_inv_self _ _ _

lemma untw_tws {r : ℕ} (x : Fin r → T ⋊[φ] K) : untw φ (tws x) (rts x) = x := by
  funext k
  refine SemidirectProduct.ext ?_ rfl
  change (φ (prefixProd (rts x) k.castSucc))⁻¹ (φ (prefixProd (rts x) k.castSucc) (x k).left) = (x k).left
  exact MulAut.inv_apply_self _ _ _

/-- **`B(T ⋊ K)` is the homotopy-orbit nerve of `K` acting on `B T`.** -/
instance isIso_semiFwd : IsIso (semiFwd φ) := by
  have : ∀ s, IsIso ((semiFwd φ).app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' h => ?_, fun q => ⟨(q.1.1, untw φ q.1.2 q.2), ?_⟩⟩
    · obtain ⟨u, x⟩ := p
      obtain ⟨u', x'⟩ := p'
      have h1 : tws x = tws x' := congrArg (fun z => z.1.2) h
      have h2 : rts x = rts x' := congrArg Prod.snd h
      refine Prod.ext (Subsingleton.elim _ _) ?_
      change x = x'
      rw [← untw_tws φ x, ← untw_tws φ x', h1, h2]
    · obtain ⟨⟨u, t⟩, g⟩ := q
      change ((u, tws (untw φ t g)), rts (untw φ t g)) = ((u, t), g)
      rw [tws_untw, rts_untw]
  exact NatIso.isIso_of_isIso_app _

end StableAdams.ArithmeticFractureSquare.PointNerve
