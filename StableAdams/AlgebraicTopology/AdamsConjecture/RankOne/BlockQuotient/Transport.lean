module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.Lift
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.StrictToHomotopyFiberPi
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.TransportLiftSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The based unary quotient action of the transport given by the literal frame. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u

namespace StableAdams.RankOneFiberDegree

variable {A : RigSObj.{u}} (f : A ⟶ A) {n : ℕ} (J : Vec n) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "D" => (𝟙 (FinPt.of n) : FinPt.Hom (FinPt.of n) (FinPt.of n))
local notation "P" => realizedProjection (RF.obj A) n J (sing i)
local notation "Q" => realizedBlockProjection Y D J i
local notation "R" => ((Y).sec n J ⋙ SSet.toTop)
local notation "B" => SSet.toTop.obj (((Y).sec n J).obj (zeroRS n))
local notation "E" => SSet.toTop.obj (((Y).sec n J).obj (sing i))
local notation "f₀" => realizedSectionMap (RF.map f) n J (zeroRS n)
local notation "e" => replacedUnaryBlockFibreHomeo A J i

/-- The literal transported map, followed in the actual unary block quotient
using the same lift and return path. -/
def replacedUnaryBlockTransport (f' : A ⟶ A) (b : B) (β : C(I, B)) (T : C(fiberTop P (β 0) × I, E))
    (hT : ∀ z, P (T z) = β z.2)
    (hstart : β 0 = realizedSectionMap (RF.map f') n J (zeroRS n) b) (hreturn : β 1 = b) :
    fiberTop Q b ⟶ fiberTop Q b :=
  let γ : Path (realizedSectionMap (RF.map f') n J (zeroRS n) b) b := ⟨β, hstart, hreturn⟩
  let L := replacedTransportLift f' n J (sing i) b β T hstart
  let hL := replacedTransportLift_over f' n J (sing i) b β T hstart hT
  fibreLiftEndpoint Q γ (replacedUnaryBlockLift J i b L)
    (replacedUnaryBlockLift_over J i b γ L hL)

/-- The pointwise conjugacy uses the original transported fibre map
and the literal quotient arrow. -/
theorem replacedUnaryBlockTransport_conjugation
    (b : B) (β : C(I, B)) (T : C(fiberTop P (β 0) × I, E))
    (hT : ∀ z, P (T z) = β z.2) (hstart : β 0 = f₀ b) (hreturn : β 1 = b)
    (z : fiberTop P b) :
    replacedUnaryBlockTransport J i f b β T hT hstart hreturn (e b z) =
      e b (replacedFibreMapAlongTransport f n J (sing i) b b β T hT hstart hreturn z) := by
  rw [replacedFibreMapAlongTransport_eq_fibreLiftEndpoint f n J (sing i) b β T hstart b hT hreturn]
  exact replacedUnaryBlockLift_endpoint J i b ⟨β, hstart, hreturn⟩ _
    (replacedTransportLift_over f n J (sing i) b β T hstart hT) z

/-- The quotient of the actual section-preserving frame return induces the
prescribed derived action on every homotopy group of the strict unary block. -/
theorem replacedUnaryBlockTransport_basedPi
    (b : B) (β : C(I, B)) (T : C(fiberTop P (β 0) × I, E))
    (hT : ∀ z, P (T z) = β z.2) (hstart : β 0 = f₀ b) (hreturn : β 1 = b)
    (h₀ : ∀ z, T (z, 0) = z.val)
    (hsec : ∀ t, T (secF R (sing i) (β 0), t) = sec R (sing i) (β t)) :
    let x := quotientPoint Y D J i.succ b
    let g := (replacedUnaryBlockTransport J i f b β T hT hstart hreturn).hom
    ∃ hg : g x = x, ∀ (k : ℕ) (v : HomotopyGroup (Fin k) _ x),
      replacedBlockDerivedReturnOnStrictPi f D J i b ⟨β, hstart, hreturn⟩ k v =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg v := by
  let γ : Path (f₀ b) b := ⟨β, hstart, hreturn⟩
  let L := replacedTransportLift f n J (sing i) b β T hstart
  let hL := replacedTransportLift_over f n J (sing i) b β T hstart hT
  have hinit := replacedTransportLift_zero f n J (sing i) b β T hstart h₀
  have hs := replacedTransportLift_sectioned f n J (sing i) b β T hstart hsec
  exact replacedBlockDerivedReturnOnStrictPi_eq_lift f D J i b γ
    (replacedUnaryBlockLift J i b L) (replacedUnaryBlockLift_over J i b γ L hL)
    (replacedUnaryBlockLift_zero J i f b L hinit)
    (replacedUnaryBlockLift_section J i b γ L hs)

/-- Passing the original unary transport through its frame and inverse
gives the same based action as the prescribed quotient return. -/
theorem replacedUnaryBlockTransport_framePi
    (b : B) (β : C(I, B)) (T : C(fiberTop P (β 0) × I, E))
    (hT : ∀ z, P (T z) = β z.2) (hstart : β 0 = f₀ b) (hreturn : β 1 = b)
    (h₀ : ∀ z, T (z, 0) = z.val)
    (hsec : ∀ t, T (secF R (sing i) (β 0), t) = sec R (sing i) (β t))
    {X : Type u} [TopologicalSpace X] (y : X) (u : C(X, fiberTop P b))
    (w : C(fiberTop P b, X)) (hu : u y = secF R (sing i) b)
    (hw : w (secF R (sing i) b) = y) (label : C(X, X))
    (hlabel : ∀ z, label z = w (replacedFibreMapAlongTransport f n J (sing i) b b
      β T hT hstart hreturn (u z))) :
    let x := quotientPoint Y D J i.succ b
    let forward := ((e b) : C(fiberTop P b, fiberTop Q b)).comp u
    let back := w.comp ((e b).symm : C(fiberTop Q b, fiberTop P b))
    ∃ (hfwd : forward y = x) (hback : back x = y) (hl : label y = y),
      ∀ (k : ℕ) (v : HomotopyGroup (Fin k) X y),
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map label hl v =
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map back hback
            (replacedBlockDerivedReturnOnStrictPi f D J i b ⟨β, hstart, hreturn⟩ k
              (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map forward hfwd v)) := by
  intro x forward back
  let g := (replacedUnaryBlockTransport J i f b β T hT hstart hreturn).hom
  obtain ⟨hg, hπ⟩ := replacedUnaryBlockTransport_basedPi f J i b β T hT hstart hreturn h₀ hsec
  have hx : e b (secF R (sing i) b) = x := replacedUnaryBlockFibreHomeo_section A J i b
  have hfwd : forward y = x := (congrArg (e b) hu).trans hx
  have hback : back x = y := by
    change w ((e b).symm x) = y
    rw [← hx, Homeomorph.symm_apply_apply]
    exact hw
  have hcomp : label = back.comp (g.comp forward) := by
    ext z
    change label z = w ((e b).symm (g (e b (u z))))
    rw [hlabel, replacedUnaryBlockTransport_conjugation f J i b β T hT hstart hreturn,
      Homeomorph.symm_apply_apply]
  have hg' : (g.comp forward) y = x := (congrArg g hfwd).trans hg
  have hl' : (back.comp (g.comp forward)) y = y := (congrArg back hg').trans hback
  have hl : label y = y := (DFunLike.congr_fun hcomp y).trans hl'
  refine ⟨hfwd, hback, hl, fun k v => ?_⟩
  calc
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map label hl v =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (back.comp (g.comp forward)) hl' v :=
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr hcomp hl hl' v
    _ = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map back hback
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map forward hfwd v)) := by
      exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply back hback (g.comp forward) hg' v).symm.trans
        (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map back hback)
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g hg forward hfwd v).symm)
    _ = _ := congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map back hback)
      (hπ k (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map forward hfwd v)).symm

end StableAdams.RankOneFiberDegree
