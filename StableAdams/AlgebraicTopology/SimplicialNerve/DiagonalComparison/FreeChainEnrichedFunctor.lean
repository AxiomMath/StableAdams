module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChain
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# `F[•]` is a cosimplicial simplicial category and `θ` is cosimplicial

The operators `F(α)` are enriched functors with `F(id) = id` and `F(βα) = F(β) F(α)` (the first
crossed source gap of `βα` is the first crossed gap under `α` of the first crossed gap under `β`).
`θ_n : T[n] → F[n]` is an enriched functor (at a split vertex `k`, the preceding endpoint of a gap
`≤ k` comes from the first subset and of a gap `> k` from the second), and `F(α) θ_m = θ_n T(α)`
(`α(s) < r ⟺ s < ℓ(r)`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet

variable {n : ℕ}

/-! ### `θ_n` is an enriched functor -/

lemma uMax_eq {i j : Fin (n + 1)} (S : Set (Fin (n + 1))) (hi : i ∈ S) (r : Gap i j) (t : Fin (n + 1))
    (ht : t ∈ S) (htr : t < r.1) (hmax : ∀ s ∈ S, s < r.1 → s ≤ t) : uMax S hi r = t :=
  le_antisymm (hmax _ (uMax_spec S hi r).1 (uMax_spec S hi r).2.1) ((uMax_spec S hi r).2.2 t ht htr)

lemma uMax_union_left {i k j : Fin (n + 1)} (S S' : Set (Fin (n + 1))) (hi : i ∈ S) (hS : ∀ s ∈ S, s ≤ k)
    (hS' : ∀ s ∈ S', k ≤ s) (r : Gap i j) (hr : r.1 ≤ k) (hi' : i ∈ S ∪ S') :
    uMax (S ∪ S') hi' r = uMax S hi r := by
  refine uMax_eq _ _ r _ (Or.inl (uMax_spec S hi r).1) (uMax_spec S hi r).2.1 fun s hs hsr => ?_
  rcases hs with hs | hs
  · exact (uMax_spec S hi r).2.2 s hs hsr
  · exact absurd (lt_of_lt_of_le hsr hr) (not_lt.2 (hS' s hs))

lemma uMax_union_right {i k j : Fin (n + 1)} (S S' : Set (Fin (n + 1))) (hk : k ∈ S') (hS : ∀ s ∈ S, s ≤ k)
    (r : Gap i j) (hr : k < r.1) (hi' : i ∈ S ∪ S') (r' : Gap k j) (hrr : r'.1 = r.1) :
    uMax (S ∪ S') hi' r = uMax S' hk r' := by
  refine uMax_eq _ _ r _ (Or.inr (uMax_spec S' hk r').1) (hrr ▸ (uMax_spec S' hk r').2.1) fun s hs hsr => ?_
  rcases hs with hs | hs
  · exact le_trans (hS s hs) ((uMax_spec S' hk r').2.2 k hk (hrr ▸ hr))
  · exact (uMax_spec S' hk r').2.2 s hs (hrr ▸ hsr)

lemma objEquiv_symm_congr {q : ℕ} {f g : Fin (q + 1) →o Fin (n + 1)} (h : ∀ v, f v = g v) :
    (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f) : (Δ[n] : SSet.{v}).obj (op ⦋q⦌)) =
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk g) :=
  congrArg _ (congrArg _ (OrderHom.ext _ _ (funext h)))

/-- **`θ_n : T[n] → F[n]`.** -/
noncomputable def theta (n : ℕ) : EnrichedFunctor SSet.{v} (T.{v} n) (FC.{v} n) where
  obj a := a.as
  map a b := thetaMap a b
  map_id a := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => homT_ext fun r =>
    absurd (lt_of_lt_of_le r.2.1 r.2.2) (lt_irrefl _))
  map_comp a c b := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => homT_ext fun r => by
    obtain ⟨⟨q⟩⟩ := U
    obtain ⟨x, y⟩ := xy
    change stdSimplex.objEquiv.symm _ = (if h : r.1 ≤ c.as.down then _ else _)
    have hxS : ∀ v, ∀ s ∈ pathSet (x.obj v), s ≤ c.as.down := fun v s hs => (x.obj v).le_right _ hs
    have hyS : ∀ v, ∀ s ∈ pathSet (y.obj v), c.as.down ≤ s := fun v s hs => (y.obj v).left_le _ hs
    split_ifs with h
    · exact objEquiv_symm_congr fun v =>
        uMax_union_left (k := c.as.down) _ _ (pathSet_left (x.obj v)) (hxS v) (hyS v) r h
          (Or.inl (pathSet_left (x.obj v)))
    · exact objEquiv_symm_congr fun v =>
        uMax_union_right (k := c.as.down) _ _ (pathSet_left (y.obj v)) (hxS v) r (lt_of_not_ge h)
          (Or.inl (pathSet_left (x.obj v))) _ rfl)

lemma theta_map_app {a b : T.{v} n} {q : ℕ} (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (op ⦋q⦌))
    (r : Gap a.as.down b.as.down) (v : Fin (q + 1)) :
    (stdSimplex.objEquiv ((show HomT.{v} a.as.down b.as.down (op ⦋q⦌) from
      ((theta.{v} n).map a b).app _ x).1 r)).toOrderHom v =
      uMax (pathSet (x.obj v)) (pathSet_left (x.obj v)) r := rfl

end FreeChain

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v

open SSet

/-! ### The operators `F(α)` are enriched functors -/

section Op

variable {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)

lemma ell_eq_of {i j : Fin (m + 1)} (r : Gap (α.toOrderHom i) (α.toOrderHom j)) (t : Fin (m + 1))
    (h1 : i < t) (h2 : t ≤ j) (h3 : r.1 ≤ α.toOrderHom t)
    (hmin : ∀ s, i < s → s ≤ j → r.1 ≤ α.toOrderHom s → t ≤ s) : (ell α r).1 = t :=
  le_antisymm ((ell_spec α r).2 t h1 h2 h3) (hmin _ (ell α r).2.1 (ell α r).2.2 (ell_spec α r).1)

lemma concat_left {i k j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (f : HomT.{v} i k U) (g : HomT.{v} k j U)
    (r : Gap i j) (h : r.1 ≤ k) : (concat f g).1 r = f.1 ⟨r.1, r.2.1, h⟩ := by
  unfold concat
  exact dite_eq_left h

lemma concat_right {i k j : Fin (n + 1)} {U : SimplexCategoryᵒᵖ} (f : HomT.{v} i k U) (g : HomT.{v} k j U)
    (r : Gap i j) (h : ¬ r.1 ≤ k) : (concat f g).1 r = g.1 ⟨r.1, lt_of_not_ge h, r.2.2⟩ := by
  unfold concat
  exact dite_eq_right h

/-- **`F(α) : F[m] → F[n]`.** -/
noncomputable def fOp : EnrichedFunctor SSet.{v} (FC.{v} m) (FC.{v} n) where
  obj i := ULift.up (α.toOrderHom i.down)
  map i j := opMap α i.down j.down
  map_id i := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => homT_ext fun r =>
    absurd (lt_of_lt_of_le r.2.1 r.2.2) (lt_irrefl _))
  map_comp i k j := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun fg => homT_ext fun r => by
    obtain ⟨f, g⟩ := fg
    change (SSet.stdSimplex.map α).app U ((concat f g).1 (ell α r)) =
      (concat (n := n) (k := α.toOrderHom k.down) (⟨fun r => (SSet.stdSimplex.map α).app U (f.1 (ell α r)),
        α.toOrderHom.monotone f.2⟩ : HomT.{v} _ _ U)
        (⟨fun r => (SSet.stdSimplex.map α).app U (g.1 (ell α r)), α.toOrderHom.monotone g.2⟩ : HomT.{v} _ _ U)).1 r
    by_cases h : r.1 ≤ α.toOrderHom k.down
    · rw [concat_left _ _ r h]
      have hk : i.down < k.down := by
        by_contra hc
        exact absurd (lt_of_lt_of_le r.2.1 h) (not_lt.2 (α.toOrderHom.monotone (not_lt.1 hc)))
      have he : (ell α r).1 = (ell α (⟨r.1, r.2.1, h⟩ : Gap (α.toOrderHom i.down) (α.toOrderHom k.down))).1 := by
        refine ell_eq_of α r _ (ell α _).2.1
          ((ell α (⟨r.1, r.2.1, h⟩ : Gap (α.toOrderHom i.down) (α.toOrderHom k.down))).2.2.trans g.2)
          (ell_spec α (⟨r.1, r.2.1, h⟩ : Gap (α.toOrderHom i.down) (α.toOrderHom k.down))).1 ?_
        · intro s h1 h2 h3
          by_cases hs : s ≤ k.down
          · exact (ell_spec α _).2 s h1 hs h3
          · exact le_trans (ell α (⟨r.1, r.2.1, h⟩ : Gap (α.toOrderHom i.down) (α.toOrderHom k.down))).2.2 (le_of_lt (not_le.1 hs))
      have hle : (ell α r).1 ≤ k.down := he ▸ (ell α _).2.2
      rw [concat_left _ _ _ hle]
      exact congrArg _ (congrArg f.1 (Subtype.ext he))
    · rw [concat_right _ _ r h]
      have he : (ell α r).1 = (ell α (⟨r.1, lt_of_not_ge h, r.2.2⟩ : Gap (α.toOrderHom k.down) (α.toOrderHom j.down))).1 := by
        refine ell_eq_of α r _ (lt_of_le_of_lt f.2 (ell α _).2.1) (ell α _).2.2
          (ell_spec α (⟨r.1, lt_of_not_ge h, r.2.2⟩ : Gap (α.toOrderHom k.down) (α.toOrderHom j.down))).1 ?_
        intro s h1 h2 h3
        have hks : k.down < s := by
          by_contra hc
          exact h (le_trans h3 (α.toOrderHom.monotone (not_lt.1 hc)))
        exact (ell_spec α _).2 s hks h2 h3
      have hle : ¬ (ell α r).1 ≤ k.down := by
        rw [he]; exact not_le.2 (ell α _).2.1
      rw [concat_right _ _ _ hle]
      exact congrArg _ (congrArg g.1 (Subtype.ext he)))

end Op

end FreeChain

end StableAdams.SectionedFibrationClassification
