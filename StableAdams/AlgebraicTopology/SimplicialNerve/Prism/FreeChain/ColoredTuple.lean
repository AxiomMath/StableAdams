module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.LastSourceCut
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChain
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainCosimplicial
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial SimplicialThickening SSet
open StableAdams.SectionedFibrationClassification.FreeChain

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private def finiteSelection {n : ℕ} (S : Set (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (· ∈ S)

private theorem mem_finiteSelection {n : ℕ} (S : Set (Fin (n + 1))) (v : Fin (n + 1)) :
    v ∈ finiteSelection S ↔ v ∈ S := by
  classical
  simp [finiteSelection]

/-- For a mixed path, evaluate each gap at its ordinary selected vertex
or the last selected source vertex, whichever is later. -/
def mayCotensorMixedGap {n : ℕ} (colour : Fin (n + 1) →o Fin 2) {a b : Fin (n + 1)}
    (S : Set (Fin (n + 1))) (ha : a ∈ S) (r : Gap a b) : Fin (n + 1) :=
  max (mayCotensorLastSourceCut colour a (finiteSelection S)) (uMax S ha r)

theorem mayCotensorMixedGap_mono {n : ℕ} (colour : Fin (n + 1) →o Fin 2)
    {a b : Fin (n + 1)} {S S' : Set (Fin (n + 1))} (ha : a ∈ S) (ha' : a ∈ S')
    (h : S ⊆ S') (r : Gap a b) :
    mayCotensorMixedGap colour S ha r ≤ mayCotensorMixedGap colour S' ha' r :=
  max_le_max (mayCotensorLastSourceCut_mono colour a
    (fun v hv => (mem_finiteSelection S' v).2 (h ((mem_finiteSelection S v).1 hv))))
    (uMax_mono ha ha' h r)

/-- Before any selected target vertex, all gap labels use the last
selected source. This includes gaps inside the interval that crosses. -/
theorem mayCotensorMixedGap_before_target {n : ℕ} (colour : Fin (n + 1) →o Fin 2)
    {a b : Fin (n + 1)} (S : Set (Fin (n + 1))) (ha : a ∈ S) (r : Gap a b)
    (onlySource : ∀ x ∈ S, x < r.1 → colour x = 0) :
    mayCotensorMixedGap colour S ha r = mayCotensorLastSourceCut colour a (finiteSelection S) := by
  have hu := uMax_spec S ha r
  exact max_eq_left ((mayCotensorLastSourceCut_spec colour a (finiteSelection S)).2 _
    (Or.inr ⟨(mem_finiteSelection S _).2 hu.1, onlySource _ hu.1 hu.2.1⟩))

/-- Every gap up to a source vertex uses the single mixed evaluation
parameter. -/
theorem mayCotensorMixedGap_of_source {n : ℕ} (colour : Fin (n + 1) →o Fin 2)
    {a b c : Fin (n + 1)} (S : Set (Fin (n + 1))) (ha : a ∈ S)
    (r : Gap a b) (hr : r.1 ≤ c) (hc : colour c = 0) :
    mayCotensorMixedGap colour S ha r = mayCotensorLastSourceCut colour a (finiteSelection S) := by
  apply mayCotensorMixedGap_before_target
  intro x _ h
  exact le_antisymm (hc ▸ colour.monotone (h.le.trans hr)) (Fin.zero_le _)

/-- Past a target vertex the mixed gap has the exact ordinary
FreeChain coordinate. -/
theorem mayCotensorMixedGap_of_target {n : ℕ} (colour : Fin (n + 1) →o Fin 2)
    {a b c : Fin (n + 1)} (S : Set (Fin (n + 1))) (ha : a ∈ S)
    (hₐ : colour a = 0) (h₁ : colour c ≠ 0) (r : Gap a b) (hr : c < r.1) :
    mayCotensorMixedGap colour S ha r = uMax S ha r := by
  let z := mayCotensorLastSourceCut colour a (finiteSelection S)
  have hselected : z ∈ S ∧ colour z = 0 := by
    rcases (mayCotensorLastSourceCut_spec colour a (finiteSelection S)).1 with h | h
    · exact ⟨by change mayCotensorLastSourceCut colour a (finiteSelection S) ∈ S; rwa [h],
        (congrArg colour h).trans hₐ⟩
    · exact ⟨(mem_finiteSelection S _).1 h.1, h.2⟩
  have hz : z ≤ c := by
    by_contra h
    have hle : colour c ≤ 0 := hselected.2 ▸ colour.monotone (le_of_lt (lt_of_not_ge h))
    exact h₁ (le_antisymm hle (Fin.zero_le _))
  exact max_eq_right ((uMax_spec S ha r).2.2 _ hselected.1 (hz.trans_lt hr))

theorem mayCotensorMixedGap_image {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (colour : Fin (n + 1) →o Fin 2) {a b : Fin (m + 1)}
    (S : Set (Fin (m + 1))) (ha : a ∈ S) (hSa : ∀ v ∈ S, a ≤ v)
    (r : Gap (α.toOrderHom a) (α.toOrderHom b)) (S' : Set (Fin (n + 1)))
    (hS' : ∀ v, v ∈ S' ↔ ∃ w ∈ S, α.toOrderHom w = v) (ha' : α.toOrderHom a ∈ S') :
    mayCotensorMixedGap colour S' ha' r =
      α.toOrderHom (mayCotensorMixedGap (colour.comp α.toOrderHom) S ha (ell α r)) := by
  have hfinite : finiteSelection S' = (finiteSelection S).image α.toOrderHom := by
    ext v
    simp only [mem_finiteSelection, Finset.mem_image, hS']
  unfold mayCotensorMixedGap
  rw [hfinite, ← mayCotensorLastSourceCut_image colour α.toOrderHom a (finiteSelection S),
    uMax_image α S ha hSa r S' hS' ha']
  exact (α.toOrderHom.monotone.map_max).symm

/-- The whole mixed tuple is a simplicial map on the actual thickening
hom. It can be evaluated by the existing FreeChain comparison. -/
def mayCotensorMixedThetaMap {n : ℕ} (colour : Fin (n + 1) →o Fin 2) (a b : T.{u} n) :
    (EnrichedCategory.Hom (V := SSet.{u}) a b) ⟶ hom.{u} a.as.down b.as.down where
  app U := ↾fun x => ⟨fun r => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun v => mayCotensorMixedGap colour (pathSet (x.obj v)) (pathSet_left (x.obj v)) r,
      fun v v' h => mayCotensorMixedGap_mono colour _ _
        (fun s hs => (x.map (homOfLE h)).1.1.1 hs) r⟩),
    (show a.as ≤ b.as from SimplicialThickening.Path.le (x.obj 0))⟩
  naturality U V θ := by
    ext x r
    rfl

/-- Outer ordinal restriction carries the complete mixed gap tuple
through the existing free-chain hom map. -/
theorem mayCotensorMixedThetaMap_natural {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (colour : Fin (n + 1) →o Fin 2) (a b : T.{u} m) :
    mayCotensorMixedThetaMap (colour.comp α.toOrderHom) a b ≫ opMap α a.as.down b.as.down =
      (SimplicialThickening.functor α.toOrderHom.uliftMap).map a b ≫
        mayCotensorMixedThetaMap colour ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj a)
          ((SimplicialThickening.functor α.toOrderHom.uliftMap).obj b) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => homT_ext fun r => ?_)
  obtain ⟨⟨q⟩⟩ := U
  change (SSet.stdSimplex.map α).app _ (stdSimplex.objEquiv.symm _) = stdSimplex.objEquiv.symm _
  refine objEquiv_symm_congr fun v => ?_
  refine (mayCotensorMixedGap_image α colour (pathSet (x.obj v)) (pathSet_left (x.obj v))
    (fun s hs => (x.obj v).left_le _ hs) r _ (fun s => ?_) (pathSet_left _)).symm
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨t.down, ht, congrArg ULift.down e⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ULift.up t, ht, rfl⟩

end StableAdams.EvenPicardSpectrum.MayRectification
