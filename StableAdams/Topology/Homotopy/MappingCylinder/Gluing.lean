module

public import StableAdams.Topology.Homotopy.Path.PathFamily
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd

@[expose] public section

/-!
# Maps and homotopies out of double mapping cylinders
-/

open unitInterval

namespace StableAdams.ArithmeticFractureSquare.PathModels

variable {A X B Z T : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace Z] [TopologicalSpace T] (a : C(A, X)) (i : C(A, B))

/-- The function on the disjoint sum with restrictions `u, w, v` at the parameter `t`. -/
def sumFun (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z)) :
    (X ⊕ (A × I) ⊕ B) → T → Z :=
  fun e t => Sum.elim (fun x => u (x, t)) (Sum.elim (fun p => w (p, t)) fun b => v (b, t)) e

theorem continuous_sumFun (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z)) :
    Continuous fun p : (X ⊕ (A × I) ⊕ B) × T => sumFun u v w p.1 p.2 := by
  have hg : Continuous (Sum.elim u (Sum.elim w v) ∘
      (Sum.map id (Homeomorph.sumProdDistrib : ((A × I) ⊕ B) × T ≃ₜ _)) ∘
      (Homeomorph.sumProdDistrib : (X ⊕ (A × I) ⊕ B) × T ≃ₜ _)) :=
    (u.continuous.sumElim (w.continuous.sumElim v.continuous)).comp
      ((continuous_id.sumMap (Homeomorph.continuous _)).comp (Homeomorph.continuous _))
  refine hg.congr fun ⟨e, t⟩ => ?_
  rcases e with x | p | b <;> rfl

variable {a i}

theorem sumFun_resp (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z))
    (h0 : ∀ z t, w ((z, 0), t) = u (a z, t)) (h1 : ∀ z t, w ((z, 1), t) = v (i z, t))
    (t : T) {e e' : X ⊕ (A × I) ⊕ B} (h : CylRel a i e e') :
    sumFun u v w e t = sumFun u v w e' t := by
  cases h with
  | bot z => exact h0 z t
  | top z => exact h1 z t

theorem sumFun_resp_red (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z))
    (h0 : ∀ z t, w ((z, 0), t) = u (a z, t)) (h1 : ∀ z t, w ((z, 1), t) = v (i z, t))
    (z₀ : A) (hv : ∀ t, v (i z₀, t) = u (a z₀, t)) (hw : ∀ s t, w ((z₀, s), t) = u (a z₀, t))
    (t : T) {e e' : X ⊕ (A × I) ⊕ B} (h : RedCylRel a i z₀ e e') :
    sumFun u v w e t = sumFun u v w e' t := by
  cases h with
  | cyl h => exact sumFun_resp u v w h0 h1 t h
  | track s => exact hw s t
  | far => exact hv t

variable [LocallyCompactSpace T]

/-- Gluing a homotopy on `M(a, i) × T` from `u` on `X × T`, `v` on `B × T` and `w` on
`(A × I) × T` agreeing along the two literal seams. -/
def Cyl.descHomotopy (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z))
    (h0 : ∀ z t, w ((z, 0), t) = u (a z, t)) (h1 : ∀ z t, w ((z, 1), t) = v (i z, t)) :
    C(Cyl a i × T, Z) where
  toFun p := Quot.lift (fun e => sumFun u v w e p.2)
    (fun _ _ h => sumFun_resp u v w h0 h1 p.2 h) p.1
  continuous_toFun :=
    continuous_of_prodMap_id isQuotientMap_quot_mk _ (continuous_sumFun u v w)

/-- The reduced version: in addition the base track and both basepoints share one value. -/
def RedCyl.descHomotopy (z₀ : A) (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z))
    (h0 : ∀ z t, w ((z, 0), t) = u (a z, t)) (h1 : ∀ z t, w ((z, 1), t) = v (i z, t))
    (hv : ∀ t, v (i z₀, t) = u (a z₀, t)) (hw : ∀ s t, w ((z₀, s), t) = u (a z₀, t)) :
    C(RedCyl a i z₀ × T, Z) where
  toFun p := Quot.lift (fun e => sumFun u v w e p.2)
    (fun _ _ h => sumFun_resp_red u v w h0 h1 z₀ hv hw p.2 h) p.1
  continuous_toFun :=
    continuous_of_prodMap_id isQuotientMap_quot_mk _ (continuous_sumFun u v w)

section Compute

variable (u : C(X × T, Z)) (v : C(B × T, Z)) (w : C((A × I) × T, Z))
  (h0 : ∀ z t, w ((z, 0), t) = u (a z, t)) (h1 : ∀ z t, w ((z, 1), t) = v (i z, t))

@[simp] theorem Cyl.descHomotopy_jX (x : X) (t : T) :
    Cyl.descHomotopy u v w h0 h1 (jX a i x, t) = u (x, t) := rfl

@[simp] theorem Cyl.descHomotopy_jB (b : B) (t : T) :
    Cyl.descHomotopy u v w h0 h1 (jB a i b, t) = v (b, t) := rfl

@[simp] theorem Cyl.descHomotopy_cyl (p : A × I) (t : T) :
    Cyl.descHomotopy u v w h0 h1 (cyl a i p, t) = w (p, t) := rfl

variable (z₀ : A) (hv : ∀ t, v (i z₀, t) = u (a z₀, t))
  (hw : ∀ s t, w ((z₀, s), t) = u (a z₀, t))

@[simp] theorem RedCyl.descHomotopy_base (t : T) :
    RedCyl.descHomotopy z₀ u v w h0 h1 hv hw (RedCyl.base a i z₀, t) = u (a z₀, t) := rfl

end Compute

section Maps

/-- Maps `M(a, i) → Z` from `u, v` and a jointly continuous `w : A × I → Z` with literal seams. -/
def Cyl.desc (u : C(X, Z)) (v : C(B, Z)) (w : C(A × I, Z)) (h0 : ∀ z, w (z, 0) = u (a z))
    (h1 : ∀ z, w (z, 1) = v (i z)) : C(Cyl a i, Z) where
  toFun := Quot.lift (Sum.elim u (Sum.elim w v)) fun _ _ h => by
    cases h with
    | bot z => exact h0 z
    | top z => exact h1 z
  continuous_toFun := continuous_quot_lift _ (u.continuous.sumElim (w.continuous.sumElim v.continuous))

@[simp] theorem Cyl.desc_jX (u : C(X, Z)) (v : C(B, Z)) (w : C(A × I, Z)) (h0 h1) (x : X) :
    Cyl.desc (a := a) (i := i) u v w h0 h1 (jX a i x) = u x := rfl

@[simp] theorem Cyl.desc_jB (u : C(X, Z)) (v : C(B, Z)) (w : C(A × I, Z)) (h0 h1) (b : B) :
    Cyl.desc (a := a) (i := i) u v w h0 h1 (jB a i b) = v b := rfl

@[simp] theorem Cyl.desc_cyl (u : C(X, Z)) (v : C(B, Z)) (w : C(A × I, Z)) (h0 h1) (p : A × I) :
    Cyl.desc (a := a) (i := i) u v w h0 h1 (cyl a i p) = w p := rfl

end Maps

end StableAdams.ArithmeticFractureSquare.PathModels
