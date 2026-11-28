module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.KTheory.BU.PathConnected
public import StableAdams.AlgebraicTopology.KTheory.BU.HomotopyStableRange
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.MatrixBar
public import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.MatrixBarComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.PLocalStableAdamsConjecture StableAdams.RankOneFiberDegree

noncomputable section
namespace StableAdams.RankOneFiberDegree

private abbrev markedBase (J : Vec 1) := SSet.toTop.obj (markedGLSection 1 J (zeroRS 1))

private def markedBasePt (J : Vec 1) : markedBase J :=
  BKCompleteness.realPt _ (((tauTop analyticBaseVertex analyticBaseVertex 1 J).app (zeroRS 1)).app _ (topENVtx analyticBaseVertex 1 J (zeroRS 1)))

private theorem piSurj_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (k : ℕ) (x : X)
    (hf : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) f (rfl : f x = _)))
    (hg : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) g (rfl : g (f x) = _))) :
    Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2)) (g.comp f) (rfl : g (f x) = _)) := by
  intro v
  obtain ⟨w,rfl⟩ := hg v
  obtain ⟨u,rfl⟩ := hf w
  exact ⟨u, (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g rfl f rfl u).symm⟩

theorem markedGL_sphericalWitness_of_stableBU (J : Vec 1) (hc : J ≠ zv (FinPt.of 1))
    (k : ℕ) (hk : k+2 ≤ 2 * Iv J 0)
    (h : HasRationalSphericalClass (TopCat.of (ULift.{1} BUst)) k) :
    HasRationalSphericalClass (markedBase J) k := by
  let m := Iv J 0
  let e := (placMarkedGLZero_matrixBarEquiv J hc).trans (placMatrixBarToGrassmannian m)
  let ε := (sSetTopAdj.counit.app (TopCat.of (Ginf m))).hom
  let up := (Homeomorph.ulift.symm : BUst ≃ₜ ULift.{1} BUst).toHomotopyEquiv
  let f := up.toFun.comp ((stgSC m).comp (ε.comp e.toFun))
  let x := markedBasePt J
  have hx := (isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 (k+2) x
  have hε := (SingularCounitTriad.isCubicalWeakEquivalence_counit (TopCat.of (Ginf m))).2.2 (k+2) (e.toFun x)
  have hstage := bijective_pi_stgS_stable m (k+1) (by omega) (ε (e.toFun x))
  let _ : PathConnectedSpace (ULift.{1} BUst) := Homeomorph.ulift.symm.toHomotopyEquiv.pathConnectedSpace
  apply hasRationalSphericalClass_of_surjective_at f k x _ h
  apply piSurj_comp
  · exact piSurj_comp _ _ _ _ (piSurj_comp _ _ _ _ hx.surjective hε.surjective) hstage.surjective
  · exact ((isCubicalWeakEquivalence_of_homotopyEquiv up).2.2 (k+2) _).surjective

private abbrev analyticBase (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (J : Vec 1) :=
  rationalSourceRealization.obj (((AdamsTop.hatAn p (wittComplexEmbedding q) (completedPointBaseVertex p)
    (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj (zeroRS 1))

theorem markedHatAn_sphericalWitness_of_stableBU (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hc : J ≠ zv (FinPt.of 1)) (k : ℕ) (hk : k+2 ≤ 2 * Iv J 0)
    (h : HasRationalSphericalClass (TopCat.of (ULift.{1} BUst)) k) :
    HasRationalSphericalClass (analyticBase p q J) k :=
  markedHatAn_sphericalWitness_of_markedGL p q hpq J k (markedGL_sphericalWitness_of_stableBU J hc k hk h)

end StableAdams.RankOneFiberDegree
