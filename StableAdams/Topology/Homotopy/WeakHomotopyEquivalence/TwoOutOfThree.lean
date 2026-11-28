module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.LevelHomotopy
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init

@[expose] public section

/-!
# The 2-out-of-3 calculus for weak homotopy equivalences

Change of basepoint for the cubical homotopy groups `HomotopyGroup (Fin n) X x` along a path,
its naturality with respect to `homotopyGroupMap`, and the consequences for
`IsWeakHomotopyEquivalence`: right cancellation, the 2-out-of-3 property, invariance under
homotopy, and homotopy equivalences being weak homotopy equivalences. The simplicial
consequence `SSetW.IsWeakEquivalence.of_comp_right` follows.

The change-of-basepoint map is the one of `StableAdams.GammaSpaceHomotopyTheory.Whitehead`
(adapted from J. Xia's WhiteheadTheorem).
-/

open CategoryTheory
open scoped Topology.Homotopy unitInterval ContinuousMap

universe u v w

namespace StableAdams.GammaSpaceHomotopyTheory

section Top

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Change of basepoint -/

/-- Change of basepoint along a path, on cubical homotopy groups. -/
noncomputable def changeBasePt (n : ℕ) {x₀ x₁ : X} (p : Path x₀ x₁) :
    HomotopyGroup (Fin n) X x₀ → HomotopyGroup (Fin n) X x₁ :=
  Whitehead.HomotopyGroup.changeBasePt n p

lemma bijective_changeBasePt (n : ℕ) {x₀ x₁ : X} (p : Path x₀ x₁) :
    Function.Bijective (changeBasePt n p) :=
  Whitehead.HomotopyGroup.bijective_changeBasePt n p

/-- A level homotopy along `p` pushed forward along a continuous map. -/
def levelHomotopyMap {n : ℕ} {x₀ x₁ : X} (g : C(X, Y)) {f₀ : Ω^ (Fin n) X x₀}
    {f₁ : Ω^ (Fin n) X x₁} {p : Path x₀ x₁}
    (L : Whitehead.GenLoop.LevelHomotopy f₀ f₁ p) :
    Whitehead.GenLoop.LevelHomotopy (genLoopMap g x₀ f₀) (genLoopMap g x₁ f₁)
      (p.map g.continuous) where
  toHomotopy := (ContinuousMap.Homotopy.refl g).comp L.toHomotopy
  prop' t y hy := by
    change g (L.toHomotopy (t, y)) = g (p t)
    rw [show L.toHomotopy (t, y) = p t from L.prop' t y hy]

lemma changeBasePt_mk (n : ℕ) {x₀ x₁ : X} (p : Path x₀ x₁) (α : Ω^ (Fin n) X x₀) :
    changeBasePt n p (Quotient.mk _ α) =
      Quotient.mk _ (Whitehead.GenLoop.ChangeBasePt.get α p).res := rfl

/-- Naturality of change of basepoint with respect to the maps induced on homotopy groups. -/
lemma homotopyGroupMap_changeBasePt (n : ℕ) (g : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁)
    (a : HomotopyGroup (Fin n) X x₀) :
    homotopyGroupMap (Fin n) g x₁ (changeBasePt n p a) =
      changeBasePt n (p.map g.continuous) (homotopyGroupMap (Fin n) g x₀ a) := by
  induction a using Quotient.inductionOn with
  | h α =>
    rw [changeBasePt_mk, homotopyGroupMap_mk, homotopyGroupMap_mk, changeBasePt_mk]
    exact Quotient.sound <| Whitehead.GenLoop.homotopic_of_levelHomotopy_along_homotopic_paths
      (levelHomotopyMap g (Whitehead.GenLoop.ChangeBasePt.get α p).levelHomotopy)
      (Whitehead.GenLoop.ChangeBasePt.get (genLoopMap g x₀ α) (p.map g.continuous)).levelHomotopy
      (Path.Homotopic.refl _)

lemma homotopyGroupMap_comp_changeBasePt (n : ℕ) (g : C(X, Y)) {x₀ x₁ : X}
    (p : Path x₀ x₁) :
    homotopyGroupMap (Fin n) g x₁ ∘ changeBasePt n p =
      changeBasePt n (p.map g.continuous) ∘ homotopyGroupMap (Fin n) g x₀ :=
  funext (homotopyGroupMap_changeBasePt n g p)

/-- Bijectivity of the induced map on `π_n` is invariant under moving the basepoint within a
path component. -/
lemma bijective_homotopyGroupMap_of_path (n : ℕ) (g : C(X, Y)) {x₀ x₁ : X}
    (p : Path x₀ x₁)
    (h : Function.Bijective (homotopyGroupMap (Fin n) g x₀)) :
    Function.Bijective (homotopyGroupMap (Fin n) g x₁) := by
  have h' : Function.Bijective (homotopyGroupMap (Fin n) g x₁ ∘ changeBasePt n p) := by
    rw [homotopyGroupMap_comp_changeBasePt]
    exact (bijective_changeBasePt n _).comp h
  exact (Function.Bijective.of_comp_iff _ (bijective_changeBasePt n p)).1 h'

/-! ### Homotopic maps -/

/-- A homotopy `F : f ≃ f'` gives a level homotopy from `f ∘ α` to `f' ∘ α` along the
path `t ↦ F (t, x)`. -/
def levelHomotopyOfHomotopy {n : ℕ} {f f' : C(X, Y)} (F : f.Homotopy f') (x : X)
    (α : Ω^ (Fin n) X x) :
    Whitehead.GenLoop.LevelHomotopy (genLoopMap f x α) (genLoopMap f' x α) (F.evalAt x) where
  toContinuousMap := F.toContinuousMap.comp ((ContinuousMap.id I).prodMap α.1)
  map_zero_left y := by simp [genLoopMap]
  map_one_left y := by simp [genLoopMap]
  prop' t y hy := by
    change F (t, α.1 y) = F (t, x)
    rw [α.2 y hy]

lemma homotopyGroupMap_of_homotopy (n : ℕ) {f f' : C(X, Y)} (F : f.Homotopy f') (x : X)
    (a : HomotopyGroup (Fin n) X x) :
    homotopyGroupMap (Fin n) f' x a =
      changeBasePt n (F.evalAt x) (homotopyGroupMap (Fin n) f x a) := by
  induction a using Quotient.inductionOn with
  | h α =>
    rw [homotopyGroupMap_mk, homotopyGroupMap_mk, changeBasePt_mk]
    exact Quotient.sound <| Whitehead.GenLoop.homotopic_of_levelHomotopy_along_homotopic_paths
      (Whitehead.GenLoop.ChangeBasePt.get (genLoopMap f x α) (F.evalAt x)).levelHomotopy
      (levelHomotopyOfHomotopy F x α) (Path.Homotopic.refl _) |>.symm

lemma zerothMap_eq_of_homotopic {f f' : C(X, Y)} (h : f.Homotopic f') :
    zerothMap f = zerothMap f' := by
  obtain ⟨F⟩ := h
  funext a
  induction a using Quotient.inductionOn with
  | h x => exact ZerothHomotopy.sound (F.evalAt x)

/-! ### The 2-out-of-3 calculus -/

namespace IsWeakHomotopyEquivalence

/-- Right cancellation: if `f` and `g ∘ f` are weak homotopy equivalences, so is `g`. -/
lemma of_comp_right {g : C(Y, Z)} {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f)
    (hgf : IsWeakHomotopyEquivalence (g.comp f)) : IsWeakHomotopyEquivalence g := by
  refine ⟨?_, fun n y => ?_⟩
  · have h := hgf.1
    rw [zerothMap_comp] at h
    exact (Function.Bijective.of_comp_iff _ hf.1).1 h
  · obtain ⟨a, ha⟩ := hf.1.2 (ZerothHomotopy.mk y)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    have hj : Joined (f x) y := Quotient.exact ha
    have h := hgf.2 n x
    rw [homotopyGroupMap_comp] at h
    exact bijective_homotopyGroupMap_of_path _ g hj.somePath
      ((Function.Bijective.of_comp_iff _ (hf.2 n x)).1 h)

lemma comp_iff_left {g : C(Y, Z)} {f : C(X, Y)} (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (g.comp f) ↔ IsWeakHomotopyEquivalence f :=
  ⟨fun h => of_comp_left hg h, fun hf => hg.comp hf⟩

lemma comp_iff_right {g : C(Y, Z)} {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (g.comp f) ↔ IsWeakHomotopyEquivalence g :=
  ⟨fun h => of_comp_right hf h, fun hg => hg.comp hf⟩

/-- Weak homotopy equivalences are invariant under homotopy. -/
lemma of_homotopic {f f' : C(X, Y)} (h : f.Homotopic f') (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence f' := by
  obtain ⟨F⟩ := h
  refine ⟨zerothMap_eq_of_homotopic ⟨F⟩ ▸ hf.1, fun n x => ?_⟩
  have : homotopyGroupMap (Fin (n + 1)) f' x =
      changeBasePt (n + 1) (F.evalAt x) ∘ homotopyGroupMap (Fin (n + 1)) f x :=
    funext (homotopyGroupMap_of_homotopy (n + 1) F x)
  rw [this]
  exact (bijective_changeBasePt _ _).comp (hf.2 n x)

lemma iff_of_homotopic {f f' : C(X, Y)} (h : f.Homotopic f') :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence f' :=
  ⟨of_homotopic h, of_homotopic h.symm⟩

/-- If `g ∘ f` and `f ∘ g` are weak homotopy equivalences, so is `f`. -/
lemma of_comp_of_comp {f : C(X, Y)} {g : C(Y, X)} (hgf : IsWeakHomotopyEquivalence (g.comp f))
    (hfg : IsWeakHomotopyEquivalence (f.comp g)) : IsWeakHomotopyEquivalence f := by
  have key : ∀ {α β γ δ : Type _} {a : α → β} {b : β → γ} {c : γ → δ},
      Function.Bijective (b ∘ a) → Function.Bijective (c ∘ b) → Function.Bijective a :=
    fun {_ _ _ _ a b c} hba hcb => by
      have hb : Function.Bijective b := ⟨hcb.injective.of_comp, hba.surjective.of_comp⟩
      exact (Function.Bijective.of_comp_iff' hb a).1 hba
  refine ⟨?_, fun n x => ?_⟩
  · have h1 := hgf.1
    have h2 := hfg.1
    rw [zerothMap_comp] at h1 h2
    exact key h1 h2
  · have h1 := hgf.2 n x
    have h2 := hfg.2 n (f x)
    rw [homotopyGroupMap_comp] at h1 h2
    exact key h1 h2

/-- A homotopy equivalence is a weak homotopy equivalence. -/
lemma of_homotopyEquiv (e : X ≃ₕ Y) : IsWeakHomotopyEquivalence e.toFun :=
  of_comp_of_comp (g := e.invFun) (of_homotopic e.left_inv.symm id)
    (of_homotopic e.right_inv.symm id)

end IsWeakHomotopyEquivalence

end Top

/-! ### Weak equivalences of simplicial sets -/

namespace SSetW

lemma IsWeakEquivalence.of_comp_right {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsWeakEquivalence f) (hfg : IsWeakEquivalence (f ≫ g)) : IsWeakEquivalence g := by
  unfold IsWeakEquivalence at *
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hfg
  exact hf.of_comp_right hfg

end SSetW

end StableAdams.GammaSpaceHomotopyTheory
