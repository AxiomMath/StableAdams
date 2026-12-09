module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The free simplex-chain categories `F[n]` and the comparison `θ_n : T[n] → F[n]`

`F[n]` has objects `0, …, n`, homs `F[n](i, j) = (Δ[n])^{{i+1, …, j}}` for `i ≤ j` and empty homs for
`i > j`, with composition concatenating factors in increasing gap order. For an ordinal map
`α : [m] → [n]`, `F(α)` is `α` on objects; on an interval `i ≤ j` its output coordinate `r`,
`α(i) < r ≤ α(j)`, reads the input coordinate `ℓ = min {s ∈ {i+1, …, j} | α(s) ≥ r}` and applies `α`.
The comparison `θ_n` is the identity on objects and sends an endpoint-subset `S ⊆ [i, j]` to the
tuple `u_r(S) = max {s ∈ S | s < r}`, `i < r ≤ j`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet

/-- The objects `0, …, n` of `F[n]`. -/
def FC (n : ℕ) : Type v := ULift.{v} (Fin (n + 1))

/-- The gaps `{i + 1, …, j}` of an interval. -/
abbrev Gap {n : ℕ} (i j : Fin (n + 1)) : Type := {r : Fin (n + 1) // i < r ∧ r ≤ j}

variable {n : ℕ}

/-- Simplices of `F[n](i, j)`: tuples indexed by the gaps, defined only for `i ≤ j`. -/
abbrev HomT (i j : Fin (n + 1)) (U : SimplexCategoryᵒᵖ) : Type v :=
  {f : Gap i j → (Δ[n] : SSet.{v}).obj U // i ≤ j}

lemma homT_ext {i j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} {f g : HomT.{v} i j U}
    (h : ∀ r, f.1 r = g.1 r) : f = g :=
  Subtype.ext (funext h)

/-- **The hom simplicial set** `F[n](i, j) = (Δ[n])^{{i+1, …, j}}` for `i ≤ j`, empty for `i > j`. -/
abbrev hom (i j : Fin (n + 1)) : SSet.{v} where
  obj U := HomT.{v} i j U
  map θ := ↾fun f => ⟨fun r => (Δ[n] : SSet.{v}).map θ (f.1 r), f.2⟩
  map_id U := by
    ext f r
    change (Δ[n] : SSet.{v}).map (𝟙 U) (f.1 r) = f.1 r
    rw [Functor.map_id_apply]
  map_comp θ θ' := by
    ext f r
    change (Δ[n] : SSet.{v}).map (θ ≫ θ') (f.1 r) = (Δ[n] : SSet.{v}).map θ' ((Δ[n] : SSet.{v}).map θ (f.1 r))
    rw [Functor.map_comp_apply]

/-- Concatenation of tuples. -/
def concat {i k j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (f : HomT.{v} i k U) (g : HomT.{v} k j U) :
    HomT.{v} i j U :=
  ⟨fun r => if h : r.1 ≤ k then f.1 ⟨r.1, r.2.1, h⟩ else g.1 ⟨r.1, lt_of_not_ge h, r.2.2⟩, f.2.trans g.2⟩

/-- **Composition** of `F[n]`. -/
def comp (i k j : Fin (n + 1)) : hom.{v} i k ⊗ hom.{v} k j ⟶ hom.{v} i j where
  app U := ↾fun x => concat x.1 x.2
  naturality U V θ := by
    ext x r
    change (if h : r.1 ≤ k then _ else _) = (Δ[n] : SSet.{v}).map θ (if h : r.1 ≤ k then _ else _)
    split_ifs <;> rfl

/-- The empty tuple. -/
def emptyT (i : Fin (n + 1)) (U : SimplexCategoryᵒᵖ) : HomT.{v} i i U :=
  ⟨fun r => absurd (lt_of_lt_of_le r.2.1 r.2.2) (lt_irrefl _), le_rfl⟩

/-- **Identities** of `F[n]`: the empty tuple. -/
def ident (i : Fin (n + 1)) : 𝟙_ SSet.{v} ⟶ hom.{v} i i where
  app U := ↾fun _ => emptyT i U
  naturality U V θ := by
    ext x r
    exact absurd (lt_of_lt_of_le r.2.1 r.2.2) (lt_irrefl _)

instance : EnrichedCategory SSet.{v} (FC.{v} n) where
  Hom i j := hom.{v} i.down j.down
  id i := ident.{v} i.down
  comp i k j := comp.{v} i.down k.down j.down
  id_comp i j := by
    ext U x r
    change (if h : r.1 ≤ i.down then _ else _) = _
    rw [dite_eq_right (not_le.2 r.2.1)]
    rfl
  comp_id i j := by
    ext U x r
    change (if h : r.1 ≤ j.down then _ else _) = _
    rw [dite_eq_left r.2.2]
    rfl
  assoc i k l j := by
    ext U x r
    change (if h : r.1 ≤ l.down then (if h' : r.1 ≤ k.down then _ else _) else _) =
      (if h : r.1 ≤ k.down then _ else (if h' : r.1 ≤ l.down then _ else _))
    have hkl : k.down ≤ l.down := x.2.1.2
    split_ifs with h1 h2 h3 h4 h4
    all_goals first
      | rfl
      | exact absurd (le_trans ‹r.1 ≤ k.down› hkl) ‹¬ r.1 ≤ l.down›
      | (exfalso; exact ‹¬ r.1 ≤ k.down› ‹r.1 ≤ k.down›)

lemma comp_app {i k j : FC.{v} n} {U : SimplexCategoryᵒᵖ} (f : HomT.{v} i.down k.down U)
    (g : HomT.{v} k.down j.down U) :
    (eComp SSet.{v} i k j).app U ((f, g) : (hom.{v} i.down k.down ⊗ hom.{v} k.down j.down : SSet.{v}).obj U) =
      concat f g := rfl

/-! ### The operators `F(α)` -/

section Op

variable {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)

open scoped Classical in
/-- The candidate source gaps crossing `r`. -/
noncomputable def ellSet {i j : Fin (m + 1)} (r : Gap (α.toOrderHom i) (α.toOrderHom j)) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun s : Fin (m + 1) => i < s ∧ s ≤ j ∧ r.1 ≤ α.toOrderHom s)

lemma ellSet_nonempty {i j : Fin (m + 1)} (r : Gap (α.toOrderHom i) (α.toOrderHom j)) : (ellSet α r).Nonempty := by
  classical
  refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, le_rfl, r.2.2⟩⟩
  by_contra hij
  have := α.toOrderHom.monotone (not_lt.1 hij)
  exact absurd (lt_of_lt_of_le r.2.1 r.2.2) (not_lt.2 this)

lemma mem_ellSet {i j : Fin (m + 1)} (r : Gap (α.toOrderHom i) (α.toOrderHom j)) (s : Fin (m + 1)) :
    s ∈ ellSet α r ↔ i < s ∧ s ≤ j ∧ r.1 ≤ α.toOrderHom s := by
  classical
  unfold ellSet
  simp

/-- The first source gap crossing an output gap. -/
noncomputable def ell {i j : Fin (m + 1)} (r : Gap (α.toOrderHom i) (α.toOrderHom j)) : Gap i j :=
  ⟨(ellSet α r).min' (ellSet_nonempty α r),
    ((mem_ellSet α r _).1 (Finset.min'_mem _ (ellSet_nonempty α r))).1,
    ((mem_ellSet α r _).1 (Finset.min'_mem _ (ellSet_nonempty α r))).2.1⟩

lemma ell_spec {i j : Fin (m + 1)} (r : Gap (α.toOrderHom i) (α.toOrderHom j)) :
    r.1 ≤ α.toOrderHom (ell α r).1 ∧ ∀ s, i < s → s ≤ j → r.1 ≤ α.toOrderHom s → (ell α r).1 ≤ s := by
  refine ⟨((mem_ellSet α r _).1 (Finset.min'_mem _ (ellSet_nonempty α r))).2.2, fun s h1 h2 h3 => ?_⟩
  exact Finset.min'_le _ _ ((mem_ellSet α r s).2 ⟨h1, h2, h3⟩)

/-- **The hom map of `F(α)`**: the output coordinate `r` is `α` applied to input coordinate `ℓ(r)`. -/
noncomputable def opMap (i j : Fin (m + 1)) : hom.{v} i j ⟶ hom.{v} (α.toOrderHom i) (α.toOrderHom j) where
  app U := ↾fun f => ⟨fun r => (SSet.stdSimplex.map α).app U (f.1 (ell α r)), α.toOrderHom.monotone f.2⟩
  naturality U V θ := by
    ext f r
    rfl

end Op

/-! ### The comparison `θ_n` -/

section Theta

/-- `u_r(S) = max {s ∈ S | s < r}` for an endpoint-subset `S ⊆ [i, j]` and a gap `r`. -/
noncomputable def uMax {i j : Fin (n + 1)} (S : Set (Fin (n + 1))) (hi : i ∈ S) (r : Gap i j) : Fin (n + 1) := by
  classical
  exact (Finset.univ.filter (fun s => s ∈ S ∧ s < r.1)).max' ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, r.2.1⟩⟩

lemma uMax_spec {i j : Fin (n + 1)} (S : Set (Fin (n + 1))) (hi : i ∈ S) (r : Gap i j) :
    uMax S hi r ∈ S ∧ uMax S hi r < r.1 ∧ ∀ s ∈ S, s < r.1 → s ≤ uMax S hi r := by
  classical
  unfold uMax
  have hmem := Finset.mem_filter.1 (Finset.max'_mem (Finset.univ.filter (fun s => s ∈ S ∧ s < r.1))
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, r.2.1⟩⟩)
  exact ⟨hmem.2.1, hmem.2.2, fun s hs hsr => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hsr⟩)⟩

lemma uMax_mono {i j : Fin (n + 1)} {S S' : Set (Fin (n + 1))} (hi : i ∈ S) (hi' : i ∈ S') (h : S ⊆ S')
    (r : Gap i j) : uMax S hi r ≤ uMax S' hi' r := by
  obtain ⟨h1, h2, _⟩ := uMax_spec S hi r
  exact (uMax_spec S' hi' r).2.2 _ (h h1) h2

variable (n) in
/-- The thickening `T[n]`. -/
abbrev T : Type v := SimplicialThickening (ULift.{v} (Fin (n + 1)))

/-- The underlying vertex set of a path, in `Fin (n + 1)`. -/
def pathSet {a b : T.{v} n} (S : a ⟶ b) : Set (Fin (n + 1)) := {s | ULift.up s ∈ S.I}

lemma pathSet_left {a b : T.{v} n} (S : a ⟶ b) : a.as.down ∈ pathSet S := S.left

/-- **The hom map of `θ_n`** on `q`-chains of endpoint-subsets. -/
noncomputable def thetaMap (a b : T.{v} n) :
    (EnrichedCategory.Hom (V := SSet.{v}) a b) ⟶ hom.{v} a.as.down b.as.down where
  app U := ↾fun x => ⟨fun r => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun v => uMax (pathSet (x.obj v)) (pathSet_left (x.obj v)) r, fun v v' hvv' =>
        uMax_mono _ _ (fun s hs => (x.map (homOfLE hvv')).1.1.1 hs) r⟩),
    (show a.as ≤ b.as from SimplicialThickening.Path.le (x.obj 0))⟩
  naturality U V θ := by
    ext x r
    rfl

end Theta

end FreeChain

end StableAdams.SectionedFibrationClassification
