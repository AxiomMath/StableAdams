module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison

@[expose] public section

/-!
# Comparison of fibers over a change of base

Consider a strictly commuting
square of Serre fibrations (cube tests)

```
E  --a-->  E'
|p         |p'
B  --c-->  B'
```

with `p'.comp a = c.comp p`. For `b : B` the total-space map restricts to the actual fiber map
`fiberMapOver a c hsq b : p⁻¹(b) → p'⁻¹(c b)`.

* naturality of the homotopy sequences under the square: the lifting action (`liftAct_over`), the
  connecting map (`fibBoundary_over`, `fibBoundaryHom_over`), the inclusion of the fiber
  (`map_fiberIncl_over`) and the projection (`map_proj_over`);
* `isCubicalWeakEquivalence_fiberMapOver`: if `a` and `c` are cubical weak homotopy equivalences,
  then so is every fiber map `p⁻¹(b) → p'⁻¹(c b)`, on all based homotopy groups and on path
  components, with no condition on the spaces and no surjectivity assumption on points (fibers may
  be empty; points of `p'⁻¹(c b)` are reached through path lifting).

The proof is the five-lemma chase at every basepoint in degrees `n ≥ 1`, using the group laws of the
ordered products and the connecting homomorphism, and the orbit/stabilizer description of the
fiber's components under the lifting action of `π₁(B, b)` in degree `0`.
-/

open scoped unitInterval Topology Topology.Homotopy
open Set

noncomputable section

universe u₁ u₂ u₃ u₄

namespace StableAdams.ArithmeticFractureSquare.Serre

section ChangingBase

variable {E : Type u₁} {B : Type u₂} {E' : Type u₃} {B' : Type u₄} [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}

theorem square_apply {a : C(E, E')} {c : C(B, B')} (hsq : p'.comp a = c.comp p) (x : E) :
    p' (a x) = c (p x) :=
  congrArg (fun f : C(E, B') => f x) hsq

/-- The actual fiber map `p⁻¹(b) → p'⁻¹(c b)` of a commuting square. -/
def fiberMapOver (a : C(E, E')) (c : C(B, B')) (hsq : p'.comp a = c.comp p) (b : B) :
    C(fiber p b, fiber p' (c b)) :=
  toFiber (c b) (a.comp (fiberIncl p b)) fun x => by
    show p' (a x.1) = c b
    rw [square_apply hsq, x.2]

@[simp]
theorem fiberMapOver_apply_val (a : C(E, E')) (c : C(B, B')) (hsq : p'.comp a = c.comp p) (b : B)
    (x : fiber p b) : (fiberMapOver a c hsq b x).1 = a x.1 := rfl

variable (a : C(E, E')) (c : C(B, B')) (hsq : p'.comp a = c.comp p)

/-- Naturality of the lifting action under a commuting square. -/
theorem liftAct_over (hp : IsSerreFibration p) (hp' : IsSerreFibration p') {b : B}
    (e : fiber p b) (n : ℕ) (g : HomotopyGroup (Fin (n + 1)) B b)
    (x : HomotopyGroup (Fin n) (fiber p b) e) :
    liftAct hp' (fiberMapOver a c hsq b e) n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl g)
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMapOver a c hsq b) rfl x) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMapOver a c hsq b) rfl (liftAct hp e n g x) := by
  induction g using Quotient.inductionOn with
  | h β =>
  induction x using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, hL⟩ := exists_isFibLift hp e β γ
  have hL' : IsFibLift p' (fiberMapOver a c hsq b e).1 (StableAdams.CubicalRelativeHomotopy.GenLoop.map c rfl β)
      (fun y => ((StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberMapOver a c hsq b) rfl γ) y).1) (a.comp L) :=
    ⟨fun y => by show a (L (y, 0)) = a (γ y).1; rw [hL.1],
      fun y hy t => by show a (L (y, t)) = a e.1; rw [hL.2.1 y hy t],
      fun y t => by
        show p' (a (L (y, t))) = c (β (ins (y, t)))
        rw [square_apply hsq, hL.2.2]⟩
  rw [liftAct_mk hp e β γ hL]
  exact (liftAct_mk hp' _ _ _ hL').trans (congrArg _ (GenLoop.ext _ _ fun y => rfl))

/-- **Naturality of the connecting map** under a commuting square:
`∂' (c_* g) = (fiberMapOver)_* (∂ g)`. -/
theorem fibBoundary_over (hp : IsSerreFibration p) (hp' : IsSerreFibration p') {b : B}
    (e : fiber p b) (n : ℕ) (g : HomotopyGroup (Fin (n + 1)) B b) :
    fibBoundary hp' (fiberMapOver a c hsq b e) n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl g) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMapOver a c hsq b) rfl (fibBoundary hp e n g) := by
  have h1 : (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber p' (c b)) (fiberMapOver a c hsq b e)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMapOver a c hsq b) rfl
        (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber p b) e) := by
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.GenLoop.map_const]
  rw [fibBoundary, h1]
  exact liftAct_over a c hsq hp hp' e n g _

/-- The connecting homomorphisms in positive degrees commute with the square. -/
theorem fibBoundaryHom_over (hp : IsSerreFibration p) (hp' : IsSerreFibration p') {b : B}
    (e : fiber p b) (m : ℕ) :
    (fibBoundaryHom hp' (fiberMapOver a c hsq b e) m).comp
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 2)) c (rfl : c b = c b)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) (fiberMapOver a c hsq b)
        (rfl : fiberMapOver a c hsq b e = fiberMapOver a c hsq b e)).comp
        (fibBoundaryHom hp e m) :=
  MonoidHom.ext fun g => fibBoundary_over a c hsq hp hp' e (m + 1) g

/-- Naturality of `π_n F → π_n E` under a commuting square. -/
theorem map_fiberIncl_over {b : B} (e : fiber p b) (n : ℕ)
    (x : HomotopyGroup (Fin n) (fiber p b) e) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' (c b)) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMapOver a c hsq b) rfl x) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) x) := by
  induction x using Quotient.inductionOn with
  | h γ => exact congrArg _ (GenLoop.ext _ _ fun y => rfl)

/-- Naturality of `π_n E → π_n B` under a commuting square. -/
theorem map_proj_over {b : B} (e : fiber p b) (n : ℕ) (α : HomotopyGroup (Fin n) E e.1) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' (fiber_spec (fiberMapOver a c hsq b e))
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl α) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec e) α) := by
  induction α using Quotient.inductionOn with
  | h α => exact congrArg _ (GenLoop.ext _ _ fun y => square_apply hsq (α y))

/-! ### The comparison -/

/-- **Changing-base fiber comparison.** In a strictly commuting square of Serre fibrations whose
total-space map `a` and base map `c` are cubical weak homotopy equivalences, every actual fiber map
`p⁻¹(b) → p'⁻¹(c b)` is a cubical weak homotopy equivalence (on path components and on every
based cubical homotopy group). -/
theorem isCubicalWeakEquivalence_fiberMapOver (hp : IsSerreFibration p)
    (hp' : IsSerreFibration p') (a : C(E, E')) (c : C(B, B')) (hsq : p'.comp a = c.comp p)
    (ha : IsCubicalWeakEquivalence a) (hc : IsCubicalWeakEquivalence c) (b : B) :
    IsCubicalWeakEquivalence (fiberMapOver a c hsq b) := by
  set φ := fiberMapOver a c hsq b with hφ
  -- surjectivity on components
  have h1 : ∀ y : fiber p' (c b), ∃ x, Joined (φ x) y := by
    intro y
    obtain ⟨e, he⟩ := ha.1 y.1
    have hb : Joined (p e) b := by
      apply hc.2.1
      have := he.map p'.continuous
      rwa [square_apply hsq, fiber_spec y] at this
    obtain ⟨x₁, hx₁⟩ := exists_fiber_joined hp hb
    have hj : Joined (φ x₁).1 y.1 := (hx₁.map a.continuous).symm.trans he
    obtain ⟨g', hg'⟩ := (joined_iff_exists_liftAct hp' (φ x₁) _ y).1 hj
    obtain ⟨g, rfl⟩ := (hc.2.2 1 b).2 g'
    obtain ⟨x, hx⟩ := pt0_surjective x₁ (liftAct hp x₁ 0 g (pt0 x₁ x₁))
    refine ⟨x, (pt0_eq_iff (φ x₁) _ _).1 ?_⟩
    rw [← map_pt0, hx, ← liftAct_over a c hsq hp hp' x₁ 0 g, map_pt0]
    exact hg'
  -- injectivity on components
  have h2 : ∀ x x' : fiber p b, Joined (φ x) (φ x') → Joined x x' := by
    intro x x' hj
    have hE : Joined x.1 x'.1 := ha.2.1 _ _ (hj.map (fiberIncl p' (c b)).continuous)
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp x x x').1 hE
    have e1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map φ rfl (pt0 x x) = ⟦GenLoop.const⟧ :=
      (map_pt0 _ _ _).trans (pt0_self _)
    have hst : fibBoundary hp' (φ x) 0 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl g) = ⟦GenLoop.const⟧ := by
      have h3 := liftAct_over a c hsq hp hp' x 0 g (pt0 x x)
      rw [e1, hg, map_pt0] at h3
      exact h3.trans (((pt0_eq_iff _ _ _).2 hj.symm).trans (pt0_self _))
    obtain ⟨α', hα'⟩ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl g ∈
        Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) p' (fiber_spec (φ x))) := by
      rw [range_map_eq_fibBoundary_preimage hp']; exact hst
    obtain ⟨α, rfl⟩ := (ha.2.2 1 x.1).2 α'
    have hgα : g = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec x) α :=
      (hc.2.2 1 b).1 (hα'.symm.trans (map_proj_over a c hsq x 1 α))
    subst hgα
    have h0 : liftAct hp x 0 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec x) α) (pt0 x x) =
        pt0 x x := by
      rw [pt0_self]; exact fibBoundary_map hp x 0 α
    exact (pt0_eq_iff x _ _).1 (h0.symm.trans hg)
  refine ⟨h1, h2, fun n x => ?_⟩
  -- surjectivity on `π_n`
  have hsurj : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) φ
      (rfl : φ x = φ x)) := by
    intro d
    obtain ⟨β, hβ⟩ := (ha.2.2 n x.1).2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' (c b)) rfl d)
    obtain ⟨y, rfl⟩ : β ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberIncl p b)
        (rfl : fiberIncl p b x = x.1)) := by
      rw [range_fiberIncl_eq hp x n]
      apply (hc.2.2 n b).1
      show StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec x) β) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl ⟦GenLoop.const⟧
      rw [map_mk_const]
      exact (map_proj_over a c hsq x n β).symm.trans
        ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' (fiber_spec (φ x))) hβ).trans
          (map_map_fiberIncl _ n d))
    have hy : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' (c b)) rfl
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map φ rfl y) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' (c b)) rfl d :=
      (map_fiberIncl_over a c hsq x n y).trans hβ
    obtain ⟨g', hg'⟩ := (map_fiberIncl_eq_iff_exists_liftAct hp' _ n _ _).1 hy
    obtain ⟨g, rfl⟩ := (hc.2.2 (n + 1) b).2 g'
    exact ⟨liftAct hp x n g y, (liftAct_over a c hsq hp hp' x n g y).symm.trans hg'⟩
  rcases n with _ | m
  · exact bijective_map_zero_of h1 h2 x
  refine ⟨?_, hsurj⟩
  -- injectivity on `π_{m+1}`
  show Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) φ
    (rfl : φ x = φ x))
  rw [injective_iff_map_eq_one]
  intro y hy
  have hy' : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map φ rfl y = ⟦GenLoop.const⟧ :=
    hy.trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one.symm
  obtain ⟨g, rfl⟩ : y ∈ Set.range (fibBoundary hp x (m + 1)) := by
    rw [range_fibBoundary_eq hp x (m + 1)]
    show _ = _
    apply (ha.2.2 (m + 1) x.1).1
    exact (map_fiberIncl_over a c hsq x (m + 1) y).symm.trans
      ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' (c b))
        (rfl : fiberIncl p' (c b) (φ x) = (φ x).1)) hy').trans
        ((map_mk_const _ _).trans (map_mk_const _ _).symm))
  obtain ⟨α', hα'⟩ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl g ∈
      Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 2)) p' (fiber_spec (φ x))) := by
    rw [range_map_eq_fibBoundary_preimage hp']
    exact (fibBoundary_over a c hsq hp hp' x (m + 1) g).trans hy'
  obtain ⟨α, rfl⟩ := (ha.2.2 (m + 2) x.1).2 α'
  have hgα : g = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec x) α :=
    (hc.2.2 (m + 2) b).1 (hα'.symm.trans (map_proj_over a c hsq x (m + 2) α))
  subst hgα
  exact (fibBoundary_map hp x (m + 1) α).trans StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one

end ChangingBase

end StableAdams.ArithmeticFractureSquare.Serre
