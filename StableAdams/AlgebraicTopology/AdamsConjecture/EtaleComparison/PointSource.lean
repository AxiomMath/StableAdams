module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.FunctorialDiagram
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.LiftNaturality
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The point source of the extra-leg comparison as a natural transformation

On the LFT domain, with `K = ét_C(Spec ℂ)`:

* `ptsF C : LFTSimp ⥤ SSet.{1}`, `A ↦ ulift C(A(ℂ)_disc)`;
* `etaN C P : ptsF ⟶ Map(K, SÉt)`, the lift `η̃` for a natural pairing, natural by `etaTildeP_naturality`;
* `pointN C : ptsF ⟶ liftF`, `ulift C(constSingular)`, natural by naturality of `constSingular`;
* **`etaN_betaEN`**: `η̃ ≫ β_e = ulift C(constSingular) ≫ tgtLeg` as natural transformations, for every
  vertex `e` of `K`, given `SndCompatibleP C P`.

Together with the functors `setF`, `liftF` and the legs `betaEN`, `tgtN` on the LFT domain, this is
the diagram of the paper's Remark (points and CT): the point source, its lift through `Map(K, SÉt)`,
the evaluated `β` and the target leg, all strict and natural on every morphism of the domain.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace RigidNerveEtaleComparison

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover EtaLift HoLim AnalyticMiddle

set_option maxHeartbeats 4000000

variable (C : SSet.{0} ⥤ SSet.{0})

/-- `A ↦ ulift C(A(ℂ)_disc)`, the point source. -/
def ptsF : LFTSimp ⥤ SSet.{1} :=
  IsLFT.ι ⋙ ptDiscFunctor ⋙ C ⋙ SSet.uliftFunctor.{1, 0}

lemma ptsMap_eq {Yo Xo : SimplicialObject (Over SpecC)} (φ : Yo ⟶ Xo) : ptsMap φ = ptDiscFunctor.map φ :=
  rfl

/-- **The lift `η̃` as a natural transformation** `ptsF ⟶ Map(K, SÉt)`. -/
def etaN (P : StableAdams.ComplexPointsEtaleComparison.NaturalPairing C) : ptsF C ⟶ setF C ⋙ ihom (etC ℂ C (constSpec ℂ)) where
  app A := etaTildeP A.obj C P
  naturality _ _ f := (etaTildeP_naturality f.hom C P).symm

/-- **The point leg** `ulift C(constSingular) : ptsF ⟶ liftF`. -/
def pointN : ptsF C ⟶ liftF C where
  app A := SSet.uliftFunctor.map (C.map (constSingular.app A.obj))
  naturality _ _ f := by
    change SSet.uliftFunctor.map (C.map (ptDiscFunctor.map f.hom)) ≫ _ = _ ≫ liftMap C f.hom
    have h := constSingular.naturality f.hom
    rw [liftMap, ← Functor.map_comp, ← C.map_comp, h, C.map_comp, Functor.map_comp]

/-- **The lifted square, naturally**: `η̃ ≫ β_e = ulift C(constSingular) ≫ tgtLeg`. -/
theorem etaN_betaEN (P : StableAdams.ComplexPointsEtaleComparison.NaturalPairing C) (hC : SndCompatibleP C P)
    (e : 𝟙_ SSet.{1} ⟶ etC ℂ C (constSpec ℂ)) :
    etaN C P ≫ betaEN C e = pointN C ≫ tgtN C := by
  ext A : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, betaEN_app]
  exact etaTilde_betaE C A.obj P hC e

end RigidNerveEtaleComparison

end StableAdams.EtaleHomotopyType
