module

import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialThickening
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FreeChain SSet

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u
open private finiteSelection mem_finiteSelection from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple

private theorem cut_union_target {n : ℕ} (colour : Fin (n+1) →o Fin 2) (a c : Fin (n+1))
    (S T : Set (Fin (n+1))) (hc : colour c ≠ 0) (hT : ∀ z ∈ T, c ≤ z) :
    mayCotensorLastSourceCut colour a (finiteSelection (S ∪ T)) =
      mayCotensorLastSourceCut colour a (finiteSelection S) := by
  refine le_antisymm ((mayCotensorLastSourceCut_spec colour a _).2 _ ?_)
    (mayCotensorLastSourceCut_mono colour a (fun z hz =>
      (mem_finiteSelection _ _).2 (Or.inl ((mem_finiteSelection _ _).1 hz))))
  rcases (mayCotensorLastSourceCut_spec colour a (finiteSelection (S ∪ T))).1 with h | ⟨h,hz⟩
  · exact Or.inl h
  · rcases (mem_finiteSelection _ _).1 h with hs | ht
    · exact Or.inr ⟨(mem_finiteSelection _ _).2 hs,hz⟩
    · exact False.elim (hc (le_antisymm (hz ▸ colour.monotone (hT _ ht)) (Fin.zero_le _)))

theorem mayCotensorMixedThetaMap_comp_target {n : ℕ} (colour : Fin (n+1) →o Fin 2)
    (a c b : T.{u} n) (ha : colour a.as.down = 0) (hc : colour c.as.down ≠ 0) :
    eComp SSet.{u} a c b ≫ mayCotensorMixedThetaMap colour a b =
      (mayCotensorMixedThetaMap colour a c ⊗ₘ (theta.{u} n).map c b) ≫
        eComp SSet.{u} (C := FC.{u} n) a.as c.as b.as := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => homT_ext fun r => ?_)
  obtain ⟨⟨q⟩⟩ := U
  obtain ⟨x,y⟩ := xy
  change stdSimplex.objEquiv.symm _ = (if h : r.1 ≤ c.as.down then _ else _)
  have hxS : ∀ v, ∀ s ∈ pathSet (x.obj v), s ≤ c.as.down := fun v s hs => (x.obj v).le_right _ hs
  have hyS : ∀ v, ∀ s ∈ pathSet (y.obj v), c.as.down ≤ s := fun v s hs => (y.obj v).left_le _ hs
  split_ifs with h
  · apply objEquiv_symm_congr
    intro v
    exact congrArg₂ max
      (cut_union_target colour a.as.down c.as.down (pathSet (x.obj v)) (pathSet (y.obj v)) hc (hyS v))
      (uMax_union_left (k := c.as.down) (pathSet (x.obj v)) (pathSet (y.obj v)) (pathSet_left (x.obj v)) (hxS v) (hyS v) r h
        (Or.inl (pathSet_left (x.obj v))))
  · apply objEquiv_symm_congr
    intro v
    let S := pathSet (x.obj v) ∪ pathSet (y.obj v)
    have hA : a.as.down ∈ S := Or.inl (pathSet_left (x.obj v))
    exact (mayCotensorMixedGap_of_target colour S hA ha hc r (lt_of_not_ge h)).trans
      (uMax_union_right (k := c.as.down) _ _ (pathSet_left (y.obj v)) (hxS v) r (lt_of_not_ge h) hA _ rfl)

private theorem postComposition {C D : Type*} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) {A B E : C} {K L M : SSet.{u}}
    (μ : K ⊗ L ⟶ M) (f : M ⟶ (A ⟶[SSet.{u}] E))
    (g : K ⟶ (A ⟶[SSet.{u}] B)) (h : L ⟶ (B ⟶[SSet.{u}] E))
    (sq : μ ≫ f = (g ⊗ₘ h) ≫ eComp SSet.{u} A B E) :
    μ ≫ f ≫ F.map A E = ((g ≫ F.map A B) ⊗ₘ (h ≫ F.map B E)) ≫
      eComp SSet.{u} (F.obj A) (F.obj B) (F.obj E) := by
  rw [← Category.assoc, sq, Category.assoc, F.map_comp, tensorHom_comp_tensorHom_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem mayCotensorMixedThetaMap_comp_target_phi {O : Type*} [EnrichedCategory SSet.{u} O]
    {n : ℕ} (X : ComposableArrows (Binerve.Lvl O n) n) (colour : Fin (n+1) →o Fin 2)
    (a c b : T.{u} n) (ha : colour a.as.down = 0) (hc : colour c.as.down ≠ 0) :
    eComp SSet.{u} a c b ≫ mayCotensorMixedThetaMap colour a b ≫ (phi X).map a.as b.as =
      ((mayCotensorMixedThetaMap colour a c ≫ (phi X).map a.as c.as) ⊗ₘ
        ((eta.app (op ⦋n⦌)) X).map c b) ≫
        eComp SSet.{u} (X.obj a.as.down).as (X.obj c.as.down).as (X.obj b.as.down).as :=
  postComposition (phi X) (A := a.as) (B := c.as) (E := b.as)
    (eComp SSet.{u} a c b) _ _ _ (mayCotensorMixedThetaMap_comp_target colour a c b ha hc)

end StableAdams.EvenPicardSpectrum.MayRectification
