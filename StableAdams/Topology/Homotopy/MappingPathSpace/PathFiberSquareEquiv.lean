module

public import StableAdams.Topology.Homotopy.MappingPathSpace.PathFiberSourceTargetEquiv
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Path fibers of a homotopy-commuting square of homotopy equivalences
-/

open unitInterval Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

open PathFamily PathFamilyHomotopy

variable {A B C X X' Y Y' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']

/-! ### Composition of homotopy-equivalence data -/

namespace HtpyEquivData

/-- Composite data `A → B → C`: `η = (c₁ η₂ e₁) · η₁`, `ε = (e₂ ε₁ c₂) · ε₂`. -/
def trans (D₁ : HtpyEquivData A B) (D₂ : HtpyEquivData B C) : HtpyEquivData A C where
  e := D₂.e.comp D₁.e
  c := D₁.c.comp D₂.c
  η := ((ContinuousMap.Homotopy.refl D₁.c).comp (D₂.η.compContinuousMap D₁.e)).trans D₁.η
  ε := ((ContinuousMap.Homotopy.refl D₂.e).comp (D₁.ε.compContinuousMap D₂.c)).trans D₂.ε

/-- Replace the forward map by an equal one. -/
def copy (D : HtpyEquivData A B) (e' : C(A, B)) (he : e' = D.e) : HtpyEquivData A B where
  e := e'
  c := D.c
  η := D.η.cast (by rw [he]) rfl
  ε := D.ε.cast (by rw [he]) rfl

/-- The underlying Mathlib homotopy equivalence. -/
def toHomotopyEquiv (D : HtpyEquivData A B) : ContinuousMap.HomotopyEquiv A B where
  toFun := D.e
  invFun := D.c
  left_inv := ⟨D.η⟩
  right_inv := ⟨D.ε⟩

end HtpyEquivData

/-! ### The forward map -/

section Forward

variable (f : C(X, Y)) (f' : C(X', Y')) {y₀ : Y} {y₀' : Y'} (a : C(X', X)) (b : C(Y', Y))
  (H : (b.comp f').Homotopy (f.comp a))

/-- The comparison track `H_{x'}` from `b f' x'` to `f a x'`. -/
def comparisonTrack (x' : X') : C(I, Y) := ⟨fun t => H (t, x'), by fun_prop⟩

theorem reverse_comparisonTrack_one (x' : X') :
    reverse (comparisonTrack f f' a b H x') 1 = b (f' x') := by
  change H (σ 1, x') = _
  rw [unitInterval.symm_one, ContinuousMap.Homotopy.apply_zero]; rfl

theorem reverse_comparisonTrack_zero (x' : X') :
    reverse (comparisonTrack f f' a b H x') 0 = f (a x') := by
  change H (σ 0, x') = _
  rw [unitInterval.symm_zero, ContinuousMap.Homotopy.apply_one]; rfl

/-- The forward path `H̄_{x'} * (b γ')` (half-interval concatenation `concat`). -/
def fiberPath (q : pathFiber f' y₀') : C(I, Y) :=
  concat (reverse (comparisonTrack f f' a b H q.1.1)) (b.comp q.1.2)
    (reverse_comparisonTrack_one f f' a b H q.1.1) (congrArg b q.2.1)

variable {b} (hb : b y₀' = y₀)

theorem fiberPath_zero (q : pathFiber f' y₀') : fiberPath f f' a b H q 0 = f (a q.1.1) := by
  change Path.trans _ _ 0 = _
  rw [Path.source]; exact reverse_comparisonTrack_zero f f' a b H q.1.1

include hb in
theorem fiberPath_one (q : pathFiber f' y₀') : fiberPath f f' a b H q 1 = y₀ := by
  change Path.trans _ _ 1 = _
  rw [Path.target]; change b (q.1.2 1) = y₀; rw [q.2.2, hb]

/-- The specified forward map `(x', γ') ↦ (a x', H̄_{x'} * (b γ'))`, as a function. -/
def fiberForwardFun (q : pathFiber f' y₀') : pathFiber f y₀ :=
  ⟨(a q.1.1, fiberPath f f' a b H q), fiberPath_zero f f' a H q, fiberPath_one f f' a H hb q⟩

theorem fiberForwardFun_eq :
    fiberForwardFun f f' a H hb =
      ⇑(((sourceMap f y₀ a).comp (trackChange H y₀)).comp (targetMap f' b hb)) := by
  funext q
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  change Path.trans _ _ t = ((homotopyTrack H (pathFiberPt (b.comp f') y₀)).symm.trans
    (pathFiberFamily (b.comp f') y₀)).ev (targetMap f' b hb q, t)
  rw [Path.trans_apply]
  split_ifs with h
  · refine Eq.trans ?_ (trans_ev_of_le _ _ _ h).symm
    change H (σ _, q.1.1) = H (σ _, q.1.1)
    congr 3
    exact Subtype.ext (coe_projI (by linarith [unitInterval.nonneg t]) (by linarith)).symm
  · refine Eq.trans ?_ (trans_ev_of_ge _ _ _ (by linarith)).symm
    change b (q.1.2 _) = b (q.1.2 _)
    congr 2
    exact Subtype.ext (coe_projI (by linarith) (by linarith [unitInterval.le_one t])).symm

/-- `mapping-path-fiber-equivalence-coherence`, forward map:
`P(f'; y₀') → P(f; y₀)`, `(x', γ') ↦ (a x', H̄_{x'} * (b γ'))`. -/
def fiberForward : C(pathFiber f' y₀', pathFiber f y₀) where
  toFun := fiberForwardFun f f' a H hb
  continuous_toFun := by rw [fiberForwardFun_eq]; exact ContinuousMap.continuous _

theorem fiberForward_apply (q : pathFiber f' y₀') :
    (fiberForward f f' a H hb q).1 = (a q.1.1, concat (reverse (comparisonTrack f f' a b H q.1.1))
      (b.comp q.1.2) (reverse_comparisonTrack_one f f' a b H q.1.1) (congrArg b q.2.1)) := rfl

/-- The forward map is `A ∘ T_H ∘ B`. -/
theorem fiberForward_eq_comp :
    fiberForward f f' a H hb =
      ((sourceMap f y₀ a).comp (trackChange H y₀)).comp (targetMap f' b hb) :=
  ContinuousMap.ext (congrFun (fiberForwardFun_eq f f' a H hb))

/-- Opposite orientation: for `H' : f a ≃ b f'`, reverse it first. -/
abbrev fiberForwardOfSymm (H' : (f.comp a).Homotopy (b.comp f')) :
    C(pathFiber f' y₀', pathFiber f y₀) :=
  fiberForward f f' a H'.symm hb

end Forward

/-! ### The homotopy equivalence -/

section Equivalence

variable (f : C(X, Y)) (f' : C(X', Y')) {y₀ : Y} {y₀' : Y'} (Da : HtpyEquivData X' X)
  (Db : BasedHtpyEquivData Y' Y y₀' y₀) (H : (Db.e.comp f').Homotopy (f.comp Da.e))

/-- The composite data `B`, then `T_H`, then `A`, with forward map `fiberForward`. -/
def fiberData : HtpyEquivData (pathFiber f' y₀') (pathFiber f y₀) :=
  ((targetData f' Db).trans ((trackChangeData H y₀).trans (sourceData f y₀ Da))).copy
    (fiberForward f f' Da.e H Db.e_base) (fiberForward_eq_comp f f' Da.e H Db.e_base)

theorem fiberData_e : (fiberData f f' Da Db H).e = fiberForward f f' Da.e H Db.e_base := rfl

/-- The explicit inverse `J ∘ T_H⁻¹ ∘ G`. -/
theorem fiberData_c :
    (fiberData f f' Da Db H).c =
      (targetInv f' Db).comp ((trackChangeInv H y₀).comp (sourceInv f y₀ Da)) := rfl

/-- `mapping-path-fiber-equivalence-coherence` (unbased form): an actual homotopy equivalence
`P(f'; y₀') ≃ₕ P(f; y₀)` whose forward map is `fiberForward`. -/
def fiberEquivalence : ContinuousMap.HomotopyEquiv (pathFiber f' y₀') (pathFiber f y₀) :=
  (fiberData f f' Da Db H).toHomotopyEquiv

theorem fiberEquivalence_toFun :
    (fiberEquivalence f f' Da Db H).toFun = fiberForward f f' Da.e H Db.e_base := rfl

end Equivalence

end StableAdams.ArithmeticFractureSquare.PathModels

end
