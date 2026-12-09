module

public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Homotopy.Path.Naturality
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Track change on mapping-path fibers
-/

open unitInterval Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

open PathFamily PathFamilyHomotopy

variable {Q P X Y : Type*} [TopologicalSpace Q] [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y]

/-! ### Maps and homotopies into ordinary path fibers -/

section Fiber

variable (f : C(X, Y)) (y₀ : Y)

/-- The source-point projection `P(f; y₀) → X`. -/
def pathFiberPt : C(pathFiber f y₀, X) := ⟨fun q => q.1.1, by fun_prop⟩

/-- The tautological path family `(x, γ) ↦ γ` over `P(f; y₀)`. -/
def pathFiberFamily : PathFamily (pathFiber f y₀) Y (fun q => f q.1.1) (fun _ => y₀) where
  ev := ⟨fun x => x.1.1.2 x.2, by fun_prop⟩
  source q := q.2.1
  target q := q.2.2

/-- The map `q ↦ (b q, α_q)` into `P(f; y₀)`. -/
def pathFiberMk (b : C(Q, X)) (α : PathFamily Q Y (fun q => f (b q)) (fun _ => y₀)) :
    C(Q, pathFiber f y₀) where
  toFun q := ⟨(b q, α.ev.curry q), α.source q, α.target q⟩
  continuous_toFun := (b.continuous.prodMk α.ev.curry.continuous).subtype_mk _

theorem pathFiberMk_family :
    pathFiberMk f y₀ (pathFiberPt f y₀) (pathFiberFamily f y₀) = ContinuousMap.id _ := rfl

variable {f y₀}

/-- An endpoint-fixed homotopy of path families gives a homotopy of maps into `P(f; y₀)` that
keeps the point coordinate `b q` fixed. -/
def pathFiberHomotopy (b : C(Q, X)) {α β : PathFamily Q Y (fun q => f (b q)) (fun _ => y₀)}
    (H : PathFamilyHomotopy α β) :
    ContinuousMap.Homotopy (pathFiberMk f y₀ b α) (pathFiberMk f y₀ b β) where
  toFun x := ⟨(b x.2, (⟨fun y : (I × Q) × I => H.ev (y.1.2, y.2, y.1.1), by fun_prop⟩ :
      C((I × Q) × I, Y)).curry x), H.source x.2 x.1, H.target x.2 x.1⟩
  continuous_toFun := ((b.continuous.comp continuous_snd).prodMk
    (ContinuousMap.curry _).continuous).subtype_mk _
  map_zero_left q := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => H.start q t))
  map_one_left q := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => H.finish q t))

theorem pathFiberHomotopy_apply (b : C(Q, X))
    {α β : PathFamily Q Y (fun q => f (b q)) (fun _ => y₀)} (H : PathFamilyHomotopy α β) (s : I)
    (q : Q) (t : I) : (pathFiberHomotopy b H (s, q)).1.2 t = H.ev (q, t, s) := rfl

end Fiber

/-! ### Ordinary track change -/

section TrackChange

variable {g₀ g₁ : C(X, Y)}

/-- The homotopy track `q ↦ h(·, b q)` from `g₀ (b q)` to `g₁ (b q)`. -/
def homotopyTrack (h : g₀.Homotopy g₁) (b : C(Q, X)) :
    PathFamily Q Y (fun q => g₀ (b q)) (fun q => g₁ (b q)) where
  ev := ⟨fun x => h (x.2, b x.1), by fun_prop⟩
  source _ := h.apply_zero _
  target _ := h.apply_one _

variable (h : g₀.Homotopy g₁) (y₀ : Y)

/-- The track-change family `h̄ₓ * γ` over `P(g₀; y₀)`. -/
abbrev trackChangeFamily : PathFamily (pathFiber g₀ y₀) Y (fun q => g₁ q.1.1) (fun _ => y₀) :=
  (homotopyTrack h (pathFiberPt g₀ y₀)).symm.trans (pathFiberFamily g₀ y₀)

/-- The inverse family `hₓ * δ` over `P(g₁; y₀)`. -/
abbrev trackChangeInvFamily : PathFamily (pathFiber g₁ y₀) Y (fun q => g₀ q.1.1) (fun _ => y₀) :=
  (homotopyTrack h (pathFiberPt g₁ y₀)).trans (pathFiberFamily g₁ y₀)

/-- Track change `T_h : P(g₀; y₀) → P(g₁; y₀)`, `(x, γ) ↦ (x, h̄ₓ * γ)`. -/
def trackChange : C(pathFiber g₀ y₀, pathFiber g₁ y₀) :=
  pathFiberMk g₁ y₀ (pathFiberPt g₀ y₀) (trackChangeFamily h y₀)

/-- The inverse `P(g₁; y₀) → P(g₀; y₀)`, `(x, δ) ↦ (x, hₓ * δ)`. -/
def trackChangeInv : C(pathFiber g₁ y₀, pathFiber g₀ y₀) :=
  pathFiberMk g₀ y₀ (pathFiberPt g₁ y₀) (trackChangeInvFamily h y₀)

theorem trackChange_fst (q : pathFiber g₀ y₀) : (trackChange h y₀ q).1.1 = q.1.1 := rfl

theorem trackChangeInv_fst (q : pathFiber g₁ y₀) : (trackChangeInv h y₀ q).1.1 = q.1.1 := rfl

theorem trackChange_path (q : pathFiber g₀ y₀) (t : I) :
    (trackChange h y₀ q).1.2 t = (trackChangeFamily h y₀).ev (q, t) := rfl

theorem trackChangeInv_path (q : pathFiber g₁ y₀) (t : I) :
    (trackChangeInv h y₀ q).1.2 t = (trackChangeInvFamily h y₀).ev (q, t) := rfl

theorem trackChangeInv_comp_trackChange :
    (trackChangeInv h y₀).comp (trackChange h y₀) =
      pathFiberMk g₀ y₀ (pathFiberPt g₀ y₀)
        ((homotopyTrack h (pathFiberPt g₀ y₀)).trans (trackChangeFamily h y₀)) := rfl

theorem trackChange_comp_trackChangeInv :
    (trackChange h y₀).comp (trackChangeInv h y₀) =
      pathFiberMk g₁ y₀ (pathFiberPt g₁ y₀)
        ((homotopyTrack h (pathFiberPt g₁ y₀)).symm.trans (trackChangeInvFamily h y₀)) := rfl

/-- The path-level contraction `hₓ * (h̄ₓ * γ) ≃ γ`. -/
def trackChangeInvCompFamily :
    PathFamilyHomotopy ((homotopyTrack h (pathFiberPt g₀ y₀)).trans (trackChangeFamily h y₀))
      (pathFiberFamily g₀ y₀) :=
  ((assoc _ _ _).symm.trans ((transSymm _).transCongr (refl _))).trans (leftUnitor _)

/-- The path-level contraction `h̄ₓ * (hₓ * δ) ≃ δ`. -/
def trackChangeCompInvFamily :
    PathFamilyHomotopy ((homotopyTrack h (pathFiberPt g₁ y₀)).symm.trans
      (trackChangeInvFamily h y₀)) (pathFiberFamily g₁ y₀) :=
  ((assoc _ _ _).symm.trans ((symmTrans _).transCongr (refl _))).trans (leftUnitor _)

/-- The homotopy `T_h⁻¹ ∘ T_h ≃ id`. -/
def trackChangeInvComp :
    ContinuousMap.Homotopy ((trackChangeInv h y₀).comp (trackChange h y₀))
      (ContinuousMap.id (pathFiber g₀ y₀)) :=
  (pathFiberHomotopy (pathFiberPt g₀ y₀) (trackChangeInvCompFamily h y₀)).cast
    (trackChangeInv_comp_trackChange h y₀).symm (pathFiberMk_family g₀ y₀)

/-- The homotopy `T_h ∘ T_h⁻¹ ≃ id`. -/
def trackChangeCompInv :
    ContinuousMap.Homotopy ((trackChange h y₀).comp (trackChangeInv h y₀))
      (ContinuousMap.id (pathFiber g₁ y₀)) :=
  (pathFiberHomotopy (pathFiberPt g₁ y₀) (trackChangeCompInvFamily h y₀)).cast
    (trackChange_comp_trackChangeInv h y₀).symm (pathFiberMk_family g₁ y₀)

theorem trackChangeInvComp_fst (s : I) (q : pathFiber g₀ y₀) :
    (trackChangeInvComp h y₀ (s, q)).1.1 = q.1.1 := rfl

theorem trackChangeCompInv_fst (s : I) (q : pathFiber g₁ y₀) :
    (trackChangeCompInv h y₀ (s, q)).1.1 = q.1.1 := rfl

/-- Track change as a Mathlib homotopy equivalence `P(g₀; y₀) ≃ₕ P(g₁; y₀)`. -/
def trackChangeHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (pathFiber g₀ y₀) (pathFiber g₁ y₀) where
  toFun := trackChange h y₀
  invFun := trackChangeInv h y₀
  left_inv := ⟨trackChangeInvComp h y₀⟩
  right_inv := ⟨trackChangeCompInv h y₀⟩

/-- Track change as explicit homotopy-equivalence data. -/
def trackChangeData : HtpyEquivData (pathFiber g₀ y₀) (pathFiber g₁ y₀) where
  e := trackChange h y₀
  c := trackChangeInv h y₀
  η := trackChangeInvComp h y₀
  ε := trackChangeCompInv h y₀

/-! #### The based case -/

section Based

variable {h y₀} {x₀ : X} (hx₀ : g₀ x₀ = y₀) (hx₁ : g₁ x₀ = y₀) (hh : ∀ t, h (t, x₀) = y₀)
include hh

omit hh in
theorem pathFiberFamily_constOn {f : C(X, Y)} (hx : f x₀ = y₀) :
    (pathFiberFamily f y₀).ConstOn {pathFiberBase f hx} (fun _ => y₀) := by
  rintro q rfl t; rfl

end Based

end TrackChange

end StableAdams.ArithmeticFractureSquare.PathModels

end
