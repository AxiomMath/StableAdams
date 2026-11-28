module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Category.CGWH.Smash.CWComplex
public import StableAdams.Topology.Category.CGWH.Smash.Iterated.CWComplex
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberDiagram
public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.PointFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.SlicedFibre StableAdams.ArithmeticFractureSquare.NDR
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (G : Rig n ⥤ SSet.{u}) (b : Bse (G ⋙ SSet.toTop))

def singletonFactors : CWFactors.{u} n := by
  letI : ∀ i, CWComplex (univ : Set (Fib (G ⋙ SSet.toTop) (sing i) b)) :=
    fun i => Classical.choice (point_fibre_cw (G.map (retr0 (sing i))) b)
  letI : ∀ i, T2Space (Fib (G ⋙ SSet.toTop) (sing i) b) :=
    fun i => inferInstanceAs (T2Space (PointFibre (G.map (retr0 (sing i))) b))
  have h (i : Fin n) :
      (StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh.STree.leaf
        (⟨Fib (G ⋙ SSet.toTop) (sing i) b, secF (G ⋙ SSet.toTop) (sing i) b⟩ :
          StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh.PSpace.{u})).AllCW :=
    StableAdams.ArithmeticFractureSquare.CWFlatSmash.leaf_allCW _
  choose t C j hj using h
  letI : ∀ i, CWComplex (univ : Set (Fib (G ⋙ SSet.toTop) (sing i) b)) := C
  exact {
    Y := fun i => Fib (G ⋙ SSet.toTop) (sing i) b
    y₀ := fun i => secF (G ⋙ SSet.toTop) (sing i) b
    pt := fun i => StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash.pointSub
      (secF (G ⋙ SSet.toTop) (sing i) b) (j i) (hj i)
    hpt := fun _ => rfl }

def singletonProductMap (S : Rig n) :
    C(Fib (G ⋙ SSet.toTop) S b, Fobj (singletonFactors G b) S) := by
  letI : UCompactlyGeneratedSpace.{u} (Fib (G ⋙ SSet.toTop) S b) :=
    point_fibre_compactlyGenerated (G.map (retr0 S)) b
  refine ⟨fun x j => (fibreDiagram (G ⋙ SSet.toTop) b).map (retrS S j) x, ?_⟩
  exact continuous_toF (singletonFactors G b) _
    (fun j => ((fibreDiagram (G ⋙ SSet.toTop) b).map (retrS S j)).hom.continuous)

theorem singletonProductMap_coord (S : Rig n) (x : Fib (G ⋙ SSet.toTop) S b)
    (j : Crd S) :
    (coord (singletonFactors G b) (singletonProductMap G b S x) j).val =
      SSet.toTop.map (G.map (retrS S j)) x.val := rfl

variable {F : Rig n ⥤ SSet.{u}} (φ : F ⟶ G) (a : Bse (F ⋙ SSet.toTop))

variable (U : Rig n) (C : Finset (Finset (Fin (n + 1))))
  (hC : ∀ c ∈ C, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier)

end StableAdams.SectionedSmashFibration
