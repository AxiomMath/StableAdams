module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.OmegaReplacement
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closing-edge transport for the replaced fracture base

The actual rank-one inclusion transports a closing simplex through the spectrum replacement
unit, compatibly with both portions of the closed trace and with its positive boundary.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.SequentialMappingCone.OrderedStableSuspension

noncomputable section

set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureTrace

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "fX" => f₁ p E eP eS eE e₁ e₃
local notation "G" => base p E eP eS eE e₁ e₃
local notation "A" => adams p E eP eS eE e₁ e₃
local notation "R" => GammaSpace.nabla (GradedGamma.E G)
local notation "f" => GammaSpace.nablaMap (GradedHom.f A)
local notation "i" => incl p E eP eS eE e₁ e₃
local notation "iQ" => inclQ p E eP eS eE e₁ e₃

private def mapClosing {K L : SSet.{1}} {a : K ⟶ K} {b : L ⟶ L} {j : K ⟶ L}
    (h : a ≫ j = j ≫ b) (x : K _⦋0⦌) (c : K.Edge (a.app (op ⦋0⦌) x) x) :
    L.Edge (b.app (op ⦋0⦌) (j.app (op ⦋0⦌) x)) (j.app (op ⦋0⦌) x) :=
  SSet.Edge.mk (j.app (op ⦋1⦌) c.edge)
    ((c.map j).src_eq.trans (congrArg (fun (z : K ⟶ L) => z.app (op ⦋0⦌) x) h)) (c.map j).tgt_eq

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
variable (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
  ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)

include x

/-- A closing simplex goes from the Adams image back to the included vertex. -/
def closing : (PtSSet.toSSet.obj ((R).E 0)).Edge
    (((f).f 0).app (op ⦋0⦌) ((i).app (op ⦋0⦌) x)) ((i).app (op ⦋0⦌) x) :=
  mapClosing (K := Xr) (L := PtSSet.toSSet.obj ((R).E 0)) (a := fX)
    (b := PtSSet.toSSet.map ((f).f 0)) (j := i) (incl_adams p E eP eS eE e₁ e₃) x c

/-- The same closing simplex included directly into the replacement spectrum. -/
def closingQ : (PtSSet.toSSet.obj ((R).qSpectrum.E 0)).Edge
    (((qFunctor.map f).f 0).app (op ⦋0⦌) ((iQ).app (op ⦋0⦌) x)) ((iQ).app (op ⦋0⦌) x) :=
  mapClosing (K := Xr) (L := PtSSet.toSSet.obj ((R).qSpectrum.E 0)) (a := fX)
    (b := PtSSet.toSSet.map ((qFunctor.map f).f 0)) (j := iQ) (inclQ_adams p E eP eS eE e₁ e₃) x c

/-- Spectrum replacement carries the included vertex to the directly included vertex. -/
theorem vertex_unit : (((R).qUnitHom.f 0).app (op ⦋0⦌) ((i).app (op ⦋0⦌) x)) =
    (iQ).app (op ⦋0⦌) x :=
  congrArg (fun (a : Xr ⟶ PtSSet.toSSet.obj ((R).qSpectrum.E 0)) => a.app (op ⦋0⦌) x)
    (inclQ_unit p E eP eS eE e₁ e₃).symm

/-- Spectrum replacement carries the literal included closing edge to the directly included edge. -/
theorem closing_unit :
    (SSet.yonedaEquiv (n := ⦋1⦌)).symm (closing p E eP eS eE e₁ e₃ x c).edge ≫
      PtSSet.toSSet.map ((R).qUnitHom.f 0) =
    (SSet.yonedaEquiv (n := ⦋1⦌)).symm (closingQ p E eP eS eE e₁ e₃ x c).edge := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg SSet.yonedaEquiv.symm
    (congrArg (fun (a : Xr ⟶ PtSSet.toSSet.obj ((R).qSpectrum.E 0)) => a.app (op ⦋1⦌) c.edge)
      (inclQ_unit p E eP eS eE e₁ e₃).symm)

/-- The directly included replacement trace recovers the unreplaced trace. -/
theorem replacementTrace_eq :
    replacementTrace R f ((iQ).app (op ⦋0⦌) x) (closingQ p E eP eS eE e₁ e₃ x c) =
      closedTrace f ((i).app (op ⦋0⦌) x) (closing p E eP eS eE e₁ e₃ x c) := by
  refine (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap (omegaCylinder R f) 1)).1 ?_
  refine (omegaCylinder_replacement R f _ _).trans ?_
  exact (closedTrace_natural f (qFunctor.map f) (R).qUnitHom (qUnitNat.naturality f)
    _ _ (vertex_unit p E eP eS eE e₁ e₃ x) _ _ (closing_unit p E eP eS eE e₁ e₃ x c)).symm

/-- The positive spectral boundary of the replacement trace is the included vertex class. -/
theorem replacementTrace_boundary :
    stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.collapse (𝟙 R) f) 1
      (replacementTrace R f ((iQ).app (op ⦋0⦌) x) (closingQ p E eP eS eE e₁ e₃ x c)) =
      (Positive.sIso R 1).hom (vertexStable R ((i).app (op ⦋0⦌) x)) := by
  exact (congrArg (stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.collapse (𝟙 R) f) 1)
    (replacementTrace_eq p E eP eS eE e₁ e₃ x c)).trans
    (closedTrace_positive f ((i).app (op ⦋0⦌) x) (closing p E eP eS eE e₁ e₃ x c))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureTrace
