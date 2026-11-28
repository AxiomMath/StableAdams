module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.LocalizedSphereEquiv
public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.Equiv
import StableAdams.Topology.Sphere.CubeQuotient.NorthPole
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
open StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev poleModel (d : ℕ) := pointedSphere.{1} d (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole d))

private def sphereIso (d : ℕ) : PtCat.of (spherePt.{1} d) ≅ PtCat.of (poleModel d) := by
  let e : USphere.{1} d ≃ₜ (poleModel d).carrier := (uHomeo.{1} d).symm.trans Homeomorph.ulift.symm
  have h : e (uBase d) = (poleModel d).base := by
    change ULift.up ((uHomeo.{1} d).symm ((uHomeo.{1} d) _)) = _
    rw [Homeomorph.symm_apply_apply]
    apply congrArg ULift.up
    apply Subtype.ext
    exact (StableAdams.AlgebraicPermutativeCategories.northPole_eq_sphereNorthPole d).symm
  let f : PtHom (spherePt.{1} d) (poleModel d) := ⟨⟨e, e.continuous⟩, h⟩
  let g : PtHom (poleModel d) (spherePt.{1} d) :=
    ⟨⟨e.symm, e.symm.continuous⟩, e.symm_apply_eq.mpr h.symm⟩
  exact
    { hom := f
      inv := g
      hom_inv_id := by
        change PtHom.comp g f = PtHom.id (spherePt.{1} d)
        exact PtHom.ext (ContinuousMap.ext e.symm_apply_apply)
      inv_hom_id := by
        change PtHom.comp f g = PtHom.id (poleModel d)
        exact PtHom.ext (ContinuousMap.ext e.apply_symm_apply) }

private def basedEquivOfIso {A B : PtSp.{1}} (e : PtCat.of A ≅ PtCat.of B) :
    BasedHomotopyEquiv A.carrier B.carrier A.base B.base := by
  let f : PtHom A B := e.hom
  let g : PtHom B A := e.inv
  let h : A.carrier ≃ₜ B.carrier :=
    { toFun := f.toFun
      invFun := g.toFun
      left_inv := fun x => congrArg (fun t : PtCat.of A ⟶ PtCat.of A => (t : PtHom A A).toFun x) e.hom_inv_id
      right_inv := fun x => congrArg (fun t : PtCat.of B ⟶ PtCat.of B => (t : PtHom B B).toFun x) e.inv_hom_id
      continuous_toFun := f.toFun.continuous
      continuous_invFun := g.toFun.continuous }
  exact CWFlatSmashSelfEquivalence.homeoBasedEquiv h f.map_base

/-- The degree-classification sphere of dimension `2m + 2` models precisely the based
realization of the positive May smash power at rank `m + 1`. -/
def originalMayPositiveDegreeSphereEquiv (p : ℕ) [Fact p.Prime] (m : ℕ) :
    BasedHomotopyEquiv (Yloc.{1} p (2*m)) (RV (singularLocalTwoSphere p) (m+1))
      (yBase.{1} p (2*m)) (rpt (singularLocalTwoSphere p) (m+1)) := by
  let size : PtCat.of (spherePt.{1} (2*m+2)) ≅ PtCat.of (spherePt.{1} (2*(m+1))) :=
    eqToIso (by rw [Nat.mul_succ])
  let e := (lFunctor (SP p)).mapIso (size ≪≫ sphereIso (2*(m+1)))
  exact (basedEquivOfIso (A := lsPt (SP p) (spherePt.{1} (2*m+2)))
    (B := lsPt (SP p) (poleModel (2*(m+1)))) e).trans (originalJStrictSpherePositiveEquiv p m)

end StableAdams.SectionedFibrationClassification.CBar
