module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SourceOperator
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialThickening
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FreeChain SSet

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u
open private finiteSelection mem_finiteSelection from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple

private theorem cut_union_source {n : ℕ} (colour : Fin (n+1) →o Fin 2) {a c : Fin (n+1)}
    (S T : Set (Fin (n+1))) (hac : a ≤ c) (hc : colour c = 0) (hcT : c ∈ T) (hs : ∀ z ∈ S, z ≤ c) :
    mayCotensorLastSourceCut colour a (finiteSelection (S ∪ T)) =
      mayCotensorLastSourceCut colour c (finiteSelection T) := by
  have e : finiteSelection (S ∪ T) = insert c (finiteSelection S ∪ finiteSelection T) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_union, mem_finiteSelection, Set.mem_union]
    exact ⟨Or.inr, fun h => h.elim (fun h => Or.inr (h ▸ hcT)) id⟩
  rw [e]
  exact mayCotensorLastSourceCut_glue_zero colour hac hc _ _ (fun z hz => hs z ((mem_finiteSelection _ _).1 hz))

private def sourcePrefix {n q : ℕ} (colour : Fin (n+1) →o Fin 2) (a c b : T.{u} n)
    (hac : a.as ≤ c.as) (y : (c ⟶[SSet.{u}] b) _⦋q⦌) : HomT.{u} a.as.down c.as.down (op ⦋q⦌) :=
  ⟨fun _ => stdSimplex.objEquiv.symm (mayCotensorMixedSourceOperator colour c b y), hac⟩

theorem mayCotensorMixedThetaMap_comp_source_tuple {n q : ℕ} (colour : Fin (n+1) →o Fin 2)
    (a c b : T.{u} n) (hc : colour c.as.down = 0) (x : (a ⟶[SSet.{u}] c) _⦋q⦌) (y : (c ⟶[SSet.{u}] b) _⦋q⦌) :
    (mayCotensorMixedThetaMap colour a b).app (op ⦋q⦌) ((eComp SSet.{u} a c b).app (op ⦋q⦌) (x,y)) =
      concat (sourcePrefix colour a c b (Path.le (x.obj 0)) y) ((mayCotensorMixedThetaMap colour c b).app (op ⦋q⦌) y) := by
  apply homT_ext
  intro r
  change stdSimplex.objEquiv.symm _ = (if h : r.1 ≤ c.as.down then _ else _)
  split_ifs with hr <;> apply objEquiv_symm_congr <;> intro v
  · let S := pathSet (x.obj v) ∪ pathSet (y.obj v)
    have ha : a.as.down ∈ S := Or.inl (pathSet_left (x.obj v))
    exact (mayCotensorMixedGap_of_source colour S ha r hr hc).trans
      (cut_union_source colour _ _ (show a.as.down ≤ c.as.down from (show a.as ≤ c.as from Path.le (x.obj 0))) hc (pathSet_left (y.obj v)) (fun z hz => (x.obj v).le_right (ULift.up z) hz))
  · exact congrArg₂ max
      (cut_union_source colour (pathSet (x.obj v)) (pathSet (y.obj v)) (show a.as.down ≤ c.as.down from (show a.as ≤ c.as from Path.le (x.obj 0))) hc (pathSet_left (y.obj v)) (fun z hz => (x.obj v).le_right (ULift.up z) hz))
      (uMax_union_right (k := c.as.down) (pathSet (x.obj v)) (pathSet (y.obj v)) (pathSet_left (y.obj v))
        (fun z hz => (x.obj v).le_right (ULift.up z) hz)
        r (lt_of_not_ge hr) (Or.inl (pathSet_left (x.obj v))) _ rfl)

theorem mayCotensorMixedThetaMap_comp_source_phiApp {O : Type*} [EnrichedCategory SSet.{u} O]
    {n q : ℕ} (X : ComposableArrows (Binerve.Lvl O n) n) (colour : Fin (n+1) →o Fin 2)
    (a c b : T.{u} n) (hc : colour c.as.down = 0) (x : (a ⟶[SSet.{u}] c) _⦋q⦌) (y : (c ⟶[SSet.{u}] b) _⦋q⦌) :
    phiApp X ((mayCotensorMixedThetaMap colour a b).app (op ⦋q⦌) ((eComp SSet.{u} a c b).app (op ⦋q⦌) (x,y))) =
      Binerve.lcomp q ((Binerve.lvlMap (mayCotensorMixedSourceOperator colour c b y)).map
        (X.map (homOfLE (show a.as.down ≤ c.as.down from (show a.as ≤ c.as from Path.le (x.obj 0)))))) (phiApp X ((mayCotensorMixedThetaMap colour c b).app (op ⦋q⦌) y)) := by
  rw [mayCotensorMixedThetaMap_comp_source_tuple colour a c b hc x y]
  let p := sourcePrefix colour a c b (Path.le (x.obj 0)) y
  let s := (mayCotensorMixedThetaMap colour c b).app (op ⦋q⦌) y
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((phi X).map_comp a.as c.as b.as) (op ⦋q⦌))
    ((p,s) : (hom.{u} a.as.down c.as.down ⊗ hom.{u} c.as.down b.as.down) _⦋q⦌)
  change phiApp X (concat p s) = Binerve.lcomp q (phiApp X p) (phiApp X s) at e
  exact e.trans (congrArg (fun f => Binerve.lcomp q f (phiApp X s))
    (phiApp_const X p (mayCotensorMixedSourceOperator colour c b y) (fun _ => rfl)))

end StableAdams.EvenPicardSpectrum.MayRectification
