module

public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Triad equivalences transport to endpoint-constrained path spaces
-/

open unitInterval

namespace StableAdams.ArithmeticFractureSquare.Triad

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']

/-- The ordinary compact-open space of paths in `Z` from `U` to `V`. -/
def PathSpace (U V : Set Z) : Set C(I, Z) := {γ | γ 0 ∈ U ∧ γ 1 ∈ V}

variable {U V : Set Z} {U' V' : Set Z'}

/-- Postcomposition with a map of triads. -/
def postcomp (f : C(Z, Z')) (hU : Set.MapsTo f U U') (hV : Set.MapsTo f V V') :
    C(PathSpace U V, PathSpace U' V') where
  toFun γ := ⟨f.comp γ.1, hU γ.2.1, hV γ.2.2⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _

/-- The path-space homotopy `Ĥ(γ, s)(t) = H(γ t, s)` of a homotopy preserving `U` and `V`. -/
def pathHomotopy {g₀ g₁ : C(Z, Z)} (H : ContinuousMap.Homotopy g₀ g₁)
    (hU : ∀ s, Set.MapsTo (fun z => H (s, z)) U U) (hV : ∀ s, Set.MapsTo (fun z => H (s, z)) V V)
    (hU₀ : Set.MapsTo g₀ U U) (hV₀ : Set.MapsTo g₀ V V) (hU₁ : Set.MapsTo g₁ U U)
    (hV₁ : Set.MapsTo g₁ V V) :
    ContinuousMap.Homotopy (postcomp g₀ hU₀ hV₀ : C(PathSpace U V, PathSpace U V))
      (postcomp g₁ hU₁ hV₁) where
  toFun p := ⟨⟨fun t => H (p.1, p.2.1 t), by fun_prop⟩, hU p.1 p.2.2.1, hV p.1 p.2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact H.continuous.comp (continuous_fst.fst.prodMk
      (ContinuousEval.continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)))
  map_zero_left p := by ext t; exact H.apply_zero _
  map_one_left p := by ext t; exact H.apply_one _

@[simp] theorem pathHomotopy_apply {g₀ g₁ : C(Z, Z)} (H : ContinuousMap.Homotopy g₀ g₁)
    (hU hV hU₀ hV₀ hU₁ hV₁) (s : I) (γ : PathSpace U V) (t : I) :
    ((pathHomotopy H hU hV hU₀ hV₀ hU₁ hV₁ (s, γ)).1 : I → Z) t = H (s, γ.1 t) := rfl

/-- Homotopy-equivalence data of triads: inverse homotopies preserving both subspaces at every
time. -/
structure TriadHtpyEquiv (U V : Set Z) (U' V' : Set Z') where
  f : C(Z, Z')
  g : C(Z', Z)
  f_U : Set.MapsTo f U U'
  f_V : Set.MapsTo f V V'
  g_U : Set.MapsTo g U' U
  g_V : Set.MapsTo g V' V
  left : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id Z)
  right : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Z')
  left_U : ∀ s, Set.MapsTo (fun z => left (s, z)) U U
  left_V : ∀ s, Set.MapsTo (fun z => left (s, z)) V V
  right_U : ∀ s, Set.MapsTo (fun z => right (s, z)) U' U'
  right_V : ∀ s, Set.MapsTo (fun z => right (s, z)) V' V'

namespace TriadHtpyEquiv

variable (E : TriadHtpyEquiv U V U' V')

/-- The forward path-space map. -/
def pathMap : C(PathSpace U V, PathSpace U' V') := postcomp E.f E.f_U E.f_V

/-- The inverse path-space map. -/
def pathInv : C(PathSpace U' V', PathSpace U V) := postcomp E.g E.g_U E.g_V

/-- The explicit homotopy `g_* f_* ≃ 1`. -/
def pathLeft : ContinuousMap.Homotopy (E.pathInv.comp E.pathMap) (ContinuousMap.id _) :=
  (pathHomotopy E.left E.left_U E.left_V (fun _ hx => E.g_U (E.f_U hx))
    (fun _ hx => E.g_V (E.f_V hx)) (fun _ hx => hx) (fun _ hx => hx)).cast rfl
    (by ext γ t; rfl)

/-- The explicit homotopy `f_* g_* ≃ 1`. -/
def pathRight : ContinuousMap.Homotopy (E.pathMap.comp E.pathInv) (ContinuousMap.id _) :=
  (pathHomotopy E.right E.right_U E.right_V (fun _ hx => E.f_U (E.g_U hx))
    (fun _ hx => E.f_V (E.g_V hx)) (fun _ hx => hx) (fun _ hx => hx)).cast rfl
    (by ext γ t; rfl)

/-- `triad-equivalence-path-space-transport`: an actual homotopy equivalence of the ordinary
compact-open endpoint-constrained path spaces. -/
def pathHomotopyEquiv : ContinuousMap.HomotopyEquiv (PathSpace U V) (PathSpace U' V') where
  toFun := E.pathMap
  invFun := E.pathInv
  left_inv := ⟨E.pathLeft⟩
  right_inv := ⟨E.pathRight⟩

theorem pathLeft_apply (s : I) (γ : PathSpace U V) (t : I) :
    ((E.pathLeft (s, γ)).1 : I → Z) t = E.left (s, γ.1 t) := rfl

theorem pathRight_apply (s : I) (γ : PathSpace U' V') (t : I) :
    ((E.pathRight (s, γ)).1 : I → Z') t = E.right (s, γ.1 t) := rfl

end TriadHtpyEquiv

end StableAdams.ArithmeticFractureSquare.Triad
