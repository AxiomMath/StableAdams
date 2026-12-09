module

public import StableAdams.Topology.Homotopy.Path.BoundarySquare
public import StableAdams.Topology.Homotopy.Telescope.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Telescope.QuotientTopology

@[expose] public section

/-!
# Telescope maps and homotopies from edge data
-/

open unitInterval StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Telescope

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {f : ∀ n, C(X n, X (n + 1))}
  {Z : Type*} [TopologicalSpace Z]

/-- Edge data for a map out of the telescope: vertex maps and connecting path families. -/
structure EdgeData (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))
    (Z : Type*) [TopologicalSpace Z] where
  /-- the vertex maps -/
  vert : ∀ n, X n → Z
  /-- the edge families, from `vert n x` to `vert (n + 1) (f n x)` -/
  edge : ∀ n, PathFamily (X n) Z (vert n) fun x => vert (n + 1) (f n x)

namespace EdgeData

variable (E : EdgeData X f Z)

/-- The telescope map determined by edge data. -/
def toMap : C(Tel X f, Z) where
  toFun := Quot.lift (fun p : Σ n, X n × I => (E.edge p.1).ev p.2) (by
    rintro _ _ ⟨n, x⟩
    exact ((E.edge n).target x).trans ((E.edge (n + 1)).source (f n x)).symm)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun n => (E.edge n).ev.continuous)

@[simp] theorem toMap_strip (n : ℕ) (p : X n × I) : E.toMap (strip n p) = (E.edge n).ev p := rfl

@[simp] theorem toMap_incl (n : ℕ) (x : X n) : E.toMap (incl n x) = E.vert n x :=
  (E.edge n).source x

/-- The edge data of a telescope map. -/
def ofMap (g : C(Tel X f, Z)) : EdgeData X f Z where
  vert n x := g (incl n x)
  edge n :=
    { ev := g.comp (strip n)
      source := fun _ => rfl
      target := fun x => congrArg g (strip_one n x) }

@[simp] theorem toMap_ofMap (g : C(Tel X f, Z)) : (ofMap g).toMap = g := by
  ext t
  induction t using Quot.ind
  rfl

end EdgeData

/-- Homotopy data between two edge data: vertex homotopies `Aₙ` and, on each edge, an
endpoint-fixed homotopy `Pₙ * Bₙ ≃ Aₙ * Qₙ`, where `Bₙ = Aₙ₊₁ ∘ fₙ`. -/
structure EdgeHomotopy (E E' : EdgeData X f Z) where
  /-- the vertex homotopies -/
  vert : ∀ n, PathFamily (X n) Z (E.vert n) (E'.vert n)
  /-- the edge homotopies -/
  edge : ∀ n, PathFamilyHomotopy ((E.edge n).trans
    { ev := (vert (n + 1)).ev.comp ((f n).prodMap (ContinuousMap.id I))
      source := fun x => (vert (n + 1)).source (f n x)
      target := fun x => (vert (n + 1)).target (f n x) })
    ((vert n).trans (E'.edge n))

namespace EdgeHomotopy

variable {E E' : EdgeData X f Z} (D : EdgeHomotopy E E')

theorem seam (n : ℕ) (x : X n) (t : I) :
    boundarySquare (D.edge n) (x, 1, t) = boundarySquare (D.edge (n + 1)) (f n x, 0, t) := by
  rw [boundarySquare_right, boundarySquare_left]
  rfl

/-- The global telescope homotopy, with exactly the prescribed vertex restrictions. -/
def toHomotopy : ContinuousMap.Homotopy E.toMap E'.toMap where
  toFun q := Quot.lift (fun p : Σ n, X n × I => boundarySquare (D.edge p.1) (p.2.1, p.2.2, q.1))
    (by
      rintro _ _ ⟨n, x⟩
      exact D.seam n x q.1) q.2
  continuous_toFun := by
    have h : Continuous fun q : Tel X f × I =>
        Quot.lift (fun p : Σ n, X n × I => boundarySquare (D.edge p.1) (p.2.1, p.2.2, q.2))
          (by rintro _ _ ⟨n, x⟩; exact D.seam n x q.2) q.1 := by
      rw [continuous_homotopy_iff]
      intro n
      exact (boundarySquare (D.edge n)).continuous.comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact h.comp (f := Prod.swap) continuous_swap
  map_zero_left t := by
    induction t using Quot.ind with
    | mk p => exact boundarySquare_bottom (D.edge p.1) p.2.1 p.2.2
  map_one_left t := by
    induction t using Quot.ind with
    | mk p => exact boundarySquare_top (D.edge p.1) p.2.1 p.2.2

@[simp] theorem toHomotopy_strip (n : ℕ) (p : X n × I) (t : I) :
    D.toHomotopy (t, strip n p) = boundarySquare (D.edge n) (p.1, p.2, t) := rfl

/-- The vertex restrictions are exactly the prescribed vertex homotopies. -/
theorem toHomotopy_incl (n : ℕ) (x : X n) (t : I) :
    D.toHomotopy (t, incl n x) = (D.vert n).ev (x, t) :=
  boundarySquare_left (D.edge n) x t

/-- Based case: constant vertex homotopy at the height-zero point gives a based homotopy. -/
theorem toHomotopy_basepoint (x₀ : X 0) (c : Z) (hc : ∀ t, (D.vert 0).ev (x₀, t) = c) (t : I) :
    D.toHomotopy (t, basepoint x₀) = c :=
  (D.toHomotopy_incl 0 x₀ t).trans (hc t)

/-- The based homotopy relative to the height-zero point. -/
def toHomotopyRel (x₀ : X 0) (hc : ∀ t, (D.vert 0).ev (x₀, t) = E.vert 0 x₀) :
    ContinuousMap.HomotopyRel E.toMap E'.toMap {basepoint x₀} where
  toHomotopy := D.toHomotopy
  prop' t y hy := by
    rw [Set.mem_singleton_iff.mp hy]
    change D.toHomotopy (t, basepoint x₀) = E.toMap (basepoint x₀)
    rw [D.toHomotopy_basepoint x₀ _ hc]
    exact (E.toMap_incl 0 x₀).symm

end EdgeHomotopy

section Induced

variable {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] {v : ∀ n, C(Y n, Y (n + 1))}

/-- The induced edge data of an objectwise map `eₙ` with tracks `Hₙ : vₙ eₙ ⇒ eₙ₊₁ uₙ`: the `n`-th
edge is the target vertical path at `eₙ x` followed by `Hₙ(x)` in the next vertex. -/
def inducedEdgeData (e : ∀ n, C(X n, Y n))
    (H : ∀ n, PathFamily (X n) (Y (n + 1)) (fun x => v n (e n x)) fun x => e (n + 1) (f n x)) :
    EdgeData X f (Tel Y v) where
  vert n x := incl n (e n x)
  edge n := PathFamily.trans (y₁ := fun x => incl (n + 1) (v n (e n x)))
    { ev := (strip n).comp ((e n).prodMap (ContinuousMap.id I))
      source := fun _ => rfl
      target := fun x => strip_one n (e n x) }
    { ev := (incl (n + 1)).comp (H n).ev
      source := fun x => congrArg (incl (n + 1)) ((H n).source x)
      target := fun x => congrArg (incl (n + 1)) ((H n).target x) }

/-- The induced telescope map `Tel X f → Tel Y v`. -/
def inducedMap (e : ∀ n, C(X n, Y n))
    (H : ∀ n, PathFamily (X n) (Y (n + 1)) (fun x => v n (e n x)) fun x => e (n + 1) (f n x)) :
    C(Tel X f, Tel Y v) :=
  (inducedEdgeData e H).toMap

theorem inducedMap_incl (e : ∀ n, C(X n, Y n))
    (H : ∀ n, PathFamily (X n) (Y (n + 1)) (fun x => v n (e n x)) fun x => e (n + 1) (f n x))
    (n : ℕ) (x : X n) : inducedMap e H (incl n x) = incl n (e n x) :=
  (inducedEdgeData e H).toMap_incl n x

end Induced

end StableAdams.ArithmeticFractureSquare.Telescope
