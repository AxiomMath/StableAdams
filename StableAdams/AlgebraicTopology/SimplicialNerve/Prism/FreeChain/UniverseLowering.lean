module

public import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLift
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
set_option backward.isDefEq.respectTransparency false

variable (C : Type 1) [Category.{0} C] [SimplicialCategory C]

def nativeMayLowerLevel (n : ℕ) : Lvl (ULiftEnr C) n ⥤ Lvl C n where
  obj x := ⟨x.as⟩
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

private def lowerTuple {n : ℕ} {i j : Fin (n+1)} {U : SimplexCategoryᵒᵖ}
    (t : HomT.{1} i j U) : HomT.{0} i j U :=
  ⟨fun r => stdSimplex.objEquiv.symm (stdSimplex.objEquiv (t.1 r)),t.2⟩

private theorem lower_extT {n : ℕ} {i j : Fin (n+1)} {U : SimplexCategoryᵒᵖ}
    (t : HomT.{1} i j U) (r : Fin n) :
    stdSimplex.objEquiv (extT (lowerTuple t) r) = stdSimplex.objEquiv (extT t r) := by
  unfold extT
  split_ifs <;> rfl

private theorem lower_chain {n p : ℕ} (X : ComposableArrows (Lvl (ULiftEnr C) n) n)
    {i j : Fin (n+1)} (t : HomT.{1} i j (op ⦋p⦌)) :
    chain X t ⋙ nativeMayLowerLevel C p = chain (X ⋙ nativeMayLowerLevel C n) (lowerTuple t) := by
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (nativeMayLowerLevel C p).map ((chain X t).map' r (r + 1) (by omega) hr) =
    (chain (X ⋙ nativeMayLowerLevel C n) (lowerTuple t)).map' r (r+1) (by omega) hr
  unfold chain
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr]
  unfold resA
  rw [lower_extT]
  rfl

theorem nativeMayLowerPhiApp {n p : ℕ} (X : ComposableArrows (Lvl (ULiftEnr C) n) n)
    {i j : Fin (n+1)} (t : HomT.{1} i j (op ⦋p⦌)) :
    (phiApp X t).down = phiApp (X ⋙ nativeMayLowerLevel C n) (lowerTuple t) := by
  have e := Functor.congr_hom (lower_chain C X t) (homOfLE t.2)
  exact e.trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem cross_pathSet {n : ℕ} {a b : Binerve.T.{0} n} (w : SimplicialThickening.Path a.as b.as) :
    pathSet ((CoherentNerveUniverseLift.crossF (CoherentNerveUniverseLift.eU.{0,1} n).symm a.as b.as).obj w) = pathSet w := by
  ext i
  change (∃ j, j ∈ w.I ∧ (CoherentNerveUniverseLift.eU.{0,1} n).symm j = ULift.up i) ↔ ULift.up i ∈ w.I
  constructor
  · rintro ⟨⟨j⟩,hj,h⟩
    have hj' : j = i := congrArg ULift.down h
    subst i
    exact hj
  · intro hi
    exact ⟨ULift.up i, hi, rfl⟩

private theorem lower_theta {n p : ℕ} (a b : Binerve.T.{0} n)
    (s : (EnrichedCategory.Hom (V := SSet.{0}) a b).obj (op ⦋p⦌)) :
    lowerTuple ((thetaMap (show Binerve.T.{1} n from ⟨(CoherentNerveUniverseLift.eU.{0,1} n).symm a.as⟩)
      (show Binerve.T.{1} n from ⟨(CoherentNerveUniverseLift.eU.{0,1} n).symm b.as⟩)).app _ (s ⋙ CoherentNerveUniverseLift.crossF _ a.as b.as)) =
      (thetaMap a b).app _ s := by
  apply homT_ext
  intro r
  apply stdSimplex.objEquiv.injective
  ext i : 3
  let w := (CoherentNerveUniverseLift.crossF (CoherentNerveUniverseLift.eU.{0,1} n).symm a.as b.as).obj (s.obj i)
  change uMax (pathSet w) (pathSet_left w) r = uMax (pathSet (s.obj i)) (pathSet_left (s.obj i)) r
  congr 1
  exact cross_pathSet (s.obj i)

theorem nativeMayLowerEta {n : ℕ} (X : ComposableArrows (Lvl (ULiftEnr C) n) n) :
    CoherentNerveUniverseLift.lowerF (eta.app (op ⦋n⦌) X) = eta.app (op ⦋n⦌) (X ⋙ nativeMayLowerLevel C n) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun a b => ?_
  rw [eqToHom_refl, Category.comp_id]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  obtain ⟨⟨p⟩⟩ := U
  change (phiApp X ((thetaMap _ _).app _ (s ⋙ CoherentNerveUniverseLift.crossF (CoherentNerveUniverseLift.eU.{0,1} n).symm a.as b.as))).down =
    phiApp (X ⋙ nativeMayLowerLevel C n) ((thetaMap a b).app _ s)
  rw [nativeMayLowerPhiApp, lower_theta]

end StableAdams.EvenPicardSpectrum.MayRectification
