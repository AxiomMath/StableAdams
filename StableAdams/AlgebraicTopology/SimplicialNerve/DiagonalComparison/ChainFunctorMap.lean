module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Binerve
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChain
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Chains of `n`-simplices as enriched functors out of `F[n]`

A chain `X ∈ D(C)_n` (objects `x_0, …, x_n` and `n`-simplices `a_r ∈ C(x_{r-1}, x_r)`) gives the
enriched functor `Φ(X) : F[n] → C` whose interval map sends a tuple `(t_r)` of `q`-simplices of
`Δ[n]` to the composite, in increasing `r`, of the restrictions of `a_r` along `t_r`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet Binerve

section Arrows

variable {C : Type*} [Category C] {n : ℕ}

lemma mk_map'_congr (obj : Fin (n + 1) → C) (b b' : ∀ r : Fin n, obj r.castSucc ⟶ obj r.succ) (a : ℕ) :
    ∀ (d : ℕ) (h : a + d ≤ n), (∀ r : Fin n, a ≤ r.val → r.val < a + d → b r = b' r) →
      (ComposableArrows.mkOfObjOfMapSucc obj b).map' a (a + d) = (ComposableArrows.mkOfObjOfMapSucc obj b').map' a (a + d)
  | 0, h, _ => (ComposableArrows.map'_self _ a (by omega)).trans
    (ComposableArrows.map'_self (ComposableArrows.mkOfObjOfMapSucc obj b') a (by omega)).symm
  | d + 1, h, hb => by
    rw [ComposableArrows.map'_comp _ a (a + d) (a + d + 1) (by omega) (by omega) h,
      ComposableArrows.map'_comp _ a (a + d) (a + d + 1) (by omega) (by omega) h,
      mk_map'_congr obj b b' a d (by omega) (fun r h1 h2 => hb r h1 (by omega)),
      ComposableArrows.mkOfObjOfMapSucc_map_succ obj b (a + d) (by omega),
      ComposableArrows.mkOfObjOfMapSucc_map_succ obj b' (a + d) (by omega),
      hb ⟨a + d, by omega⟩ (by simp) (by simp)]
    rfl

lemma mk_map_congr (obj : Fin (n + 1) → C) (b b' : ∀ r : Fin n, obj r.castSucc ⟶ obj r.succ) (i j : Fin (n + 1))
    (hij : i ≤ j) (hb : ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j → b r = b' r) :
    (ComposableArrows.mkOfObjOfMapSucc obj b).map (homOfLE hij) =
      (ComposableArrows.mkOfObjOfMapSucc obj b').map (homOfLE hij) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by have : i ≤ j := hij; omega⟩
  exact mk_map'_congr obj b b' i d (by omega) (fun r h1 h2 => hb r h1 (by
    change r.val + 1 ≤ i + d; omega))

end Arrows

variable {O : Type u} [EnrichedCategory SSet.{v} O] {n : ℕ}

/-- The fallback vertex simplex of `Δ[n]`. -/
def pt0 (U : SimplexCategoryᵒᵖ) : (Δ[n] : SSet.{v}).obj U :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

lemma pt0_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : (Δ[n] : SSet.{v}).map θ (pt0 U) = pt0 V := rfl

open scoped Classical in
/-- A tuple over the gaps of `(i, j]`, extended to all gaps. -/
noncomputable def extT {i j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (t : HomT.{v} i j U) (r : Fin n) :
    (Δ[n] : SSet.{v}).obj U :=
  if h : i < r.succ ∧ r.succ ≤ j then t.1 ⟨r.succ, h⟩ else pt0 U

lemma extT_of {i j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (t : HomT.{v} i j U) (r : Fin n)
    (h : i < r.succ ∧ r.succ ≤ j) : extT t r = t.1 ⟨r.succ, h⟩ := by
  unfold extT; rw [dite_eq_left h]

/-- The chain objects at level `p`. -/
abbrev chObj (X : ComposableArrows (Lvl O n) n) (p : ℕ) (k : Fin (n + 1)) : Lvl O p := ⟨(X.obj k).as⟩

/-- The restriction of the arrow `a_{r+1}` of `X` along a simplex of `Δ[n]`. -/
def resA (X : ComposableArrows (Lvl O n) n) {p : ℕ} (σ : (Δ[n] : SSet.{v}).obj (Opposite.op ⦋p⦌)) (r : Fin n) :
    chObj X p r.castSucc ⟶ chObj X p r.succ :=
  (EnrichedCategory.Hom (V := SSet.{v}) (X.obj r.castSucc).as (X.obj r.succ).as).map (stdSimplex.objEquiv σ).op
    (X.map (homOfLE (Fin.castSucc_le_succ r)))

/-- **The level-`p` chain of restricted arrows** of a tuple. -/
noncomputable def chain (X : ComposableArrows (Lvl O n) n) {p : ℕ} {i j : Fin (n + 1)}
    (t : HomT.{v} i j (Opposite.op ⦋p⦌)) : ComposableArrows (Lvl O p) n :=
  ComposableArrows.mkOfObjOfMapSucc (chObj X p) (fun r => resA X (extT t r) r)

/-- **The interval map of `Φ(X)`**: the composite of the restricted arrows. -/
noncomputable def phiApp (X : ComposableArrows (Lvl O n) n) {p : ℕ} {i j : Fin (n + 1)}
    (t : HomT.{v} i j (Opposite.op ⦋p⦌)) : (EnrichedCategory.Hom (V := SSet.{v}) (X.obj i).as (X.obj j).as).obj (Opposite.op ⦋p⦌) :=
  (chain X t).map (homOfLE t.2)

end FreeChain

end StableAdams.SectionedFibrationClassification
