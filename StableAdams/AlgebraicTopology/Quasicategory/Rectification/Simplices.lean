module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplices of `L_B E (b) = E ×_{N B} N(B/b)`

An `n`-simplex of `L_B E (b)` is a pair `(e, β)` with `e ∈ E_n` and `β : p(e)_n → b`
(`ofPair`, `exists_ofPair`, `ofPair_injective`). Restriction along `θ : [m] → [n]` sends `(e, β)` to
`(θ^* e, β ∘ p(e_{θ(m)} → e_n))` (`map_ofPair`).
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B] {b : B}

/-- The chain `k ↦ (x_k → x_n → b)` in `B/b`. -/
def overChain {n : ℕ} (x : ComposableArrows B n) (β : x.obj (Fin.last n) ⟶ b) : ComposableArrows (Over b) n where
  obj k := Over.mk (x.map (homOfLE (Fin.le_last k)) ≫ β)
  map {k k'} f := Over.homMk (x.map f) (by
    change x.map f ≫ x.map _ ≫ β = x.map _ ≫ β
    rw [← Category.assoc, ← x.map_comp]; rfl)
  map_id k := by ext; simp
  map_comp f g := by ext; simp

lemma overChain_forget {n : ℕ} (x : ComposableArrows B n) (β : x.obj (Fin.last n) ⟶ b) :
    overChain x β ⋙ Over.forget b = x := rfl

lemma over_eq_mk (X : Over b) {h : X.left ⟶ b} (e : h = X.hom) : Over.mk h = X := by
  rw [e]; rfl

lemma left_eqToHom_comp {X Y X' Y' : Over b} (hX : X = X') (hY : Y' = Y) (g : X' ⟶ Y') :
    (eqToHom hX ≫ g ≫ eqToHom hY).left = eqToHom (congrArg Comma.left hX) ≫ g.left ≫ eqToHom (congrArg Comma.left hY) := by
  subst hX hY; simp

/-- Every chain in `B/b` is `overChain` of its underlying chain and its last structure arrow. -/
lemma eq_overChain {n : ℕ} (y : ComposableArrows (Over b) n) :
    y = overChain (y ⋙ Over.forget b) (y.obj (Fin.last n)).hom := by
  refine CategoryTheory.Functor.ext (fun k => (show y.obj k = (overChain (y ⋙ Over.forget b) (y.obj (Fin.last n)).hom).obj k
      from (over_eq_mk _ (Over.w (y.map (homOfLE (Fin.le_last k))))).symm)) (fun k k' f => ?_)
  ext
  rw [left_eqToHom_comp]
  show (y.map f).left = 𝟙 _ ≫ (y.map f).left ≫ 𝟙 _
  simp

lemma overChain_congr {n : ℕ} {x x' : ComposableArrows B n} (hx : x = x') (β : x.obj (Fin.last n) ⟶ b) :
    overChain x β = overChain x' (eqToHom (by rw [hx]) ≫ β) := by
  subst hx
  simp

variable {E : SSet.{u}} (p : E ⟶ nerve B)

/-- The simplex `(e, β)` of `L_B E (b)`. -/
noncomputable def ofPair {n : ℕ} (e : E _⦋n⦌) (β : (p.app _ e).obj (Fin.last n) ⟶ b) : (LB p b) _⦋n⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm e) (yonedaEquiv.symm (overChain (p.app _ e) β))
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp (overChain (p.app _ e) β) (fgt b)]; rfl))

lemma fst_ofPair {n : ℕ} (e : E _⦋n⦌) (β : (p.app _ e).obj (Fin.last n) ⟶ b) :
    (pullback.fst p (fgt b)).app _ (ofPair p e β) = e := by
  unfold ofPair
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

lemma snd_ofPair {n : ℕ} (e : E _⦋n⦌) (β : (p.app _ e).obj (Fin.last n) ⟶ b) :
    (pullback.snd p (fgt b)).app _ (ofPair p e β) = overChain (p.app _ e) β := by
  unfold ofPair
  rw [← yonedaEquiv_comp, pullback.lift_snd]
  exact Equiv.apply_symm_apply _ _

lemma ext_simplex {n : ℕ} {s s' : (LB p b) _⦋n⦌} (h₁ : (pullback.fst p (fgt b)).app _ s = (pullback.fst p (fgt b)).app _ s')
    (h₂ : (pullback.snd p (fgt b)).app _ s = (pullback.snd p (fgt b)).app _ s') : s = s' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- **Every simplex is a pair** `(e, β)`. -/
theorem exists_ofPair {n : ℕ} (s : (LB p b) _⦋n⦌) :
    ∃ β, s = ofPair p ((pullback.fst p (fgt b)).app _ s) β := by
  have hc : (pullback.snd p (fgt b)).app _ s ⋙ Over.forget b = p.app _ ((pullback.fst p (fgt b)).app _ s) :=
    (congrArg (fun F => F.app _ s) (pullback.condition (f := p) (g := fgt b))).symm
  suffices h : ∀ (x : ComposableArrows B n) (y : ComposableArrows (Over b) n), y ⋙ Over.forget b = x →
      ∃ β, y = overChain x β by
    obtain ⟨β, hβ⟩ := h _ _ hc
    exact ⟨β, ext_simplex p (fst_ofPair p _ _).symm (hβ.trans (snd_ofPair p _ _).symm)⟩
  rintro x y rfl
  exact ⟨_, eq_overChain y⟩

/-- **The pair is unique.** -/
theorem ofPair_injective {n : ℕ} (e : E _⦋n⦌) {β β' : (p.app _ e).obj (Fin.last n) ⟶ b}
    (h : ofPair p e β = ofPair p e β') : β = β' := by
  have h' := (snd_ofPair p e β).symm.trans ((congrArg _ h).trans (snd_ofPair p e β'))
  have h'' : (overChain (p.app _ e) β).obj (Fin.last n) = (overChain (p.app _ e) β').obj (Fin.last n) :=
    congrArg (fun y => y.obj (Fin.last n)) h'
  replace h'' := eq_of_heq (Comma.mk.inj h'').2.2
  change (p.app _ e).map (homOfLE _) ≫ β = (p.app _ e).map (homOfLE _) ≫ β' at h''
  have hid : (homOfLE (Fin.le_last (Fin.last n)) : Fin.last n ⟶ Fin.last n) = 𝟙 _ := rfl
  rw [hid] at h''
  erw [CategoryTheory.Functor.map_id] at h''
  simpa using h''

/-- **Restriction of a pair**: `θ^*(e, β) = (θ^* e, β ∘ p(e_{θ(m)} → e_n))`. -/
theorem map_ofPair {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (e : E _⦋n⦌) (β : (p.app _ e).obj (Fin.last n) ⟶ b) :
    (LB p b).map θ.op (ofPair p e β) = ofPair p (E.map θ.op e)
      (eqToHom (congrArg (fun x : ComposableArrows B m => x.obj (Fin.last m))
        (NatTrans.naturality_apply p θ.op e)) ≫
        (p.app _ e).map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))) ≫ β) := by
  apply ext_simplex p
  · rw [NatTrans.naturality_apply, fst_ofPair, fst_ofPair]
  · rw [NatTrans.naturality_apply, snd_ofPair, snd_ofPair]
    let y := (nerve (Over b)).map θ.op (overChain (p.app _ e) β)
    have hy : y ⋙ Over.forget b = p.app _ (E.map θ.op e) := (NatTrans.naturality_apply p θ.op e).symm
    refine (eq_overChain y).trans ((overChain_congr hy _).trans ?_)
    congr 1

end CommaRect

end StableAdams.SectionedFibrationClassification
