module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The strict fibre endpoint and literal rank-one frame label in Theorem `imp`. -/

open CategoryTheory Opposite Simplicial AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.RankOneFiberDegree

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

universe u

namespace StableAdams.RankOneFiberDegree

open private fibreCast_val from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap

open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

variable {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (V : RS n)

local notation "DA" => (RF.obj A).X.sec n J ⋙ SSet.toTop
local notation "DB" => (RF.obj B).X.sec n J ⋙ SSet.toTop
local notation "π" => realizedProjection (RF.obj B) n J V

/-- The lift starting at the literal replaced map carries the section mark
along the exact section track of the transport family. -/
theorem replacedTransportLift_sectioned (x : Bse DA) (β : C(I, Bse DB))
    (T : C(fiberTop π (β 0) × I, (DB).obj V))
    (hx : β 0 = realizedSectionMap (RF.map f) n J (zeroRS n) x)
    (hs : ∀ t, T (secF DB V (β 0), t) = sec DB V (β t)) (t : I) :
    replacedTransportLift f n J V x β T hx (secF DA V x, t) = sec DB V (β t) := by
  let a := replacedFibreMap f n J V x
  let cast := eqToHom (congrArg (fiberTop π) hx.symm)
  have hnat : (a (secF DA V x)).val = sec DB V (realizedSectionMap (RF.map f) n J (zeroRS n) x) := by
    have h := congrArg SSet.toTop.map ((StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (RF.map f) n J).naturality (incl0 V))
    rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at h
    exact ConcreteCategory.congr_hom h x
  have hcast : cast (a (secF DA V x)) = secF DB V (β 0) := by
    apply Subtype.ext
    exact (fibreCast_val π hx.symm _).trans (hnat.trans (congrArg (sec DB V) hx.symm))
  change T (cast (a (secF DA V x)), t) = _
  rw [hcast, hs]

end StableAdams.RankOneFiberDegree
