module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.FractureSquare.UniverseLift.FracturePullback
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularUniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
open StableAdams.SuspendedPowerMapDegree.UniverseCoefficient StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open scoped Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ModP

private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev T := TopCat.uliftFunctor.{1, 0}
private abbrev S₀ := TopCat.toSSet.{0}
private abbrev S₁ := TopCat.toSSet.{1}

private def pbTopLiftIso (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    T.obj (PUp.{0} p K) ≅ PUp.{1} p (U.obj K) :=
  TopCat.isoOfHomeo (Homeomorph.ulift.trans (realizedArithmeticLift p K))

private theorem pbTopLift_natural (p : ℕ) [Fact p.Prime] {X Y : SSet.{0}} (f : X ⟶ Y) :
    T.map (PUMap.{0} p f) ≫ (pbTopLiftIso p Y).hom =
      (pbTopLiftIso p X).hom ≫ PUMap.{1} p (U.map f) := by
  apply TopCat.hom_ext
  exact ContinuousMap.ext fun x =>
    (DFunLike.congr_fun (realizedArithmeticLift_natural p f) x.down).symm

private def pULiftComponent (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    U.obj ((pUFunctor.{0} p).obj K) ≅ (pUFunctor.{1} p).obj (U.obj K) :=
  singularULiftIso (PUp.{0} p K) ≪≫ S₁.mapIso (pbTopLiftIso p K)

private theorem pULiftComponent_natural (p : ℕ) [Fact p.Prime] {X Y : SSet.{0}} (f : X ⟶ Y) :
    U.map ((pUFunctor.{0} p).map f) ≫ (pULiftComponent p Y).hom =
      (pULiftComponent p X).hom ≫ (pUFunctor.{1} p).map (U.map f) := by
  change U.map (S₀.map (PUMap.{0} p f)) ≫
      ((singularULiftIso (PUp.{0} p Y)).hom ≫ S₁.map (pbTopLiftIso p Y).hom) =
    ((singularULiftIso (PUp.{0} p X)).hom ≫ S₁.map (pbTopLiftIso p X).hom) ≫
      S₁.map (PUMap.{1} p (U.map f))
  have h : U.map (S₀.map (PUMap.{0} p f)) ≫ (singularULiftIso (PUp.{0} p Y)).hom =
      (singularULiftIso (PUp.{0} p X)).hom ≫ S₁.map (T.map (PUMap.{0} p f)) :=
    singularULiftIso_naturality (PUMap.{0} p f)
  rw [← Category.assoc, h, Category.assoc, ← S₁.map_comp, pbTopLift_natural,
    S₁.map_comp, ← Category.assoc]

def pUFunctorLiftIso (p : ℕ) [Fact p.Prime] :
    pUFunctor.{0} p ⋙ U ≅ U ⋙ pUFunctor.{1} p := by
  let α : pUFunctor.{0} p ⋙ U ⟶ U ⋙ pUFunctor.{1} p :=
    { app := fun K => (pULiftComponent p K).hom
      naturality := fun _ _ f => pULiftComponent_natural p f }
  letI : ∀ K, IsIso (α.app K) := fun K => inferInstanceAs (IsIso (pULiftComponent p K).hom)
  letI := NatIso.isIso_of_isIso_app α
  exact asIso α

def arithmeticPLocLift (p : ℕ) [Fact p.Prime] :
    pUFunctor.{0} p ⋙ U ⟶ U ⋙ (SR ⋙ pUFunctor.{1} p) :=
  (pUFunctorLiftIso p).hom ≫
    Functor.whiskerLeft U (Functor.whiskerRight sSetTopAdj.{1}.unit (pUFunctor.{1} p))

theorem arithmeticPLocLift_weak (p : ℕ) [Fact p.Prime] (K : SSet.{0}) :
    SSetW.IsWeakEquivalence ((arithmeticPLocLift p).app K) :=
  (SSetW.isWeakEquivalence_of_isIso ((pUFunctorLiftIso p).hom.app K)).comp
    (weq_pU_map p _ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit (U.obj K)))

end StableAdams.ArithmeticFractureSquare.ModP
