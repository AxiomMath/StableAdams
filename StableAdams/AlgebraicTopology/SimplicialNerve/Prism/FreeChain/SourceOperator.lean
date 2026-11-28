module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Opposite Simplicial SimplicialThickening MonoidalCategory SSet
open StableAdams.SectionedFibrationClassification.FreeChain

universe u v

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private finiteSelection mem_finiteSelection from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple

/-- The last selected source vertex at each parameter vertex of a
thickening path. -/
def mayCotensorMixedSourceOperator {n q : ℕ} (colour : Fin (n + 1) →o Fin 2)
    (a b : T.{v} n) (x : (a ⟶[SSet.{v}] b) _⦋q⦌) : ⦋q⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => mayCotensorLastSourceCut colour a.as.down (finiteSelection (pathSet (x.obj i))),
      fun i j h => mayCotensorLastSourceCut_mono colour a.as.down (fun t ht =>
        (mem_finiteSelection (pathSet (x.obj j)) t).2
          ((x.map (homOfLE h)).1.1.1 ((mem_finiteSelection (pathSet (x.obj i)) t).1 ht)))⟩

/-- The source evaluation operator is exactly the ordinary coordinate
of the first target gap. -/
theorem mayCotensorMixedSourceOperator_firstTarget {n q : ℕ} (colour : Fin (n + 1) →o Fin 2)
    (a b : T.{v} n) (x : (a ⟶[SSet.{v}] b) _⦋q⦌)
    (r : Gap a.as.down b.as.down) (hcolour : ∀ j, colour j = 0 ↔ j < r.1) :
    mayCotensorMixedSourceOperator colour a b x =
      stdSimplex.objEquiv (((thetaMap a b).app (op ⦋q⦌) x).1 r) := by
  ext i : 3
  change mayCotensorLastSourceCut colour a.as.down (finiteSelection (pathSet (x.obj i))) =
    (stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i
  rw [Equiv.apply_symm_apply]
  have hz := mayCotensorLastSourceCut_spec colour a.as.down (finiteSelection (pathSet (x.obj i)))
  symm
  refine uMax_eq (pathSet (x.obj i)) (pathSet_left (x.obj i)) r _ ?_ ?_ (fun j hj hr => hz.2 _
    (Or.inr ⟨(mem_finiteSelection _ _).2 hj, (hcolour j).2 hr⟩))
  · rcases hz.1 with h | h
    · rw [h]
      exact pathSet_left (x.obj i)
    · exact (mem_finiteSelection _ _).1 h.1
  · rcases hz.1 with h | h
    · rw [h]
      exact r.2.1
    · exact (hcolour _).1 h.2

/-- The product over the whole mixed tuple uses the exact same outer
restriction as the original FreeChain construction. -/
theorem mayCotensorMixedThetaMap_phi_natural {O : Type u} [EnrichedCategory SSet.{v} O]
    {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (X : ComposableArrows (StableAdams.SectionedFibrationClassification.Binerve.Lvl O n) n)
    (colour : Fin (n + 1) →o Fin 2) (a b : T.{v} m) :
    let A := SimplicialThickening.functor α.toOrderHom.uliftMap
    mayCotensorMixedThetaMap (colour.comp α.toOrderHom) a b ≫ (phi (pullChain α X)).map a.as b.as =
      A.map a b ≫ mayCotensorMixedThetaMap colour (A.obj a) (A.obj b) ≫
        (phi X).map (A.obj a).as (A.obj b).as := by
  dsimp only
  have map_congr {F G : EnrichedFunctor SSet.{v} (FC.{v} m) O} (h : F = G) :
      HEq (F.map a.as b.as) (G.map a.as b.as) := by
    subst G
    rfl
  have hmap : (phi (pullChain α X)).map a.as b.as =
      opMap α a.as.down b.as.down ≫
        (phi X).map (ULift.up (α.toOrderHom a.as.down)) (ULift.up (α.toOrderHom b.as.down)) :=
    eq_of_heq (map_congr (phi_natural α X))
  let tail := (phi X).map (ULift.up (α.toOrderHom a.as.down)) (ULift.up (α.toOrderHom b.as.down))
  refine (congrArg (mayCotensorMixedThetaMap (colour.comp α.toOrderHom) a b ≫ ·) hmap).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ tail) (mayCotensorMixedThetaMap_natural α colour a b)).trans
    (Category.assoc _ _ _)

end StableAdams.EvenPicardSpectrum.MayRectification
