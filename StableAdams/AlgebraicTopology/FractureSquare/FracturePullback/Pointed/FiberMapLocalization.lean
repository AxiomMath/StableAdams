module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapUnitCounitLegs
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapNatTrans
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ArithmeticFracture
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

/-!
# Strict squares of fracture-pullback maps and `Sing` of pointed spaces

* `fracMapV_squareG`: the vertex-general strict square of fixed-localization fracture-pullback maps;
* `ptCatTop`, `sg`, `sg_vertex`, `sg_square`, `weq_cmps_ptCat`: `Sing` of a strict square of pointed spaces, at the
  `PtCat` objects, and the comparison weaknesses there.
-/

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

section Compose

variable (p : ℕ) [hp : Fact p.Prime]
  {K L K' L' : SSet.{u}} [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L']
  [KanComplex (completion p K)] [KanComplex (completion p L)] [KanComplex (completion p K')]
  [KanComplex (completion p L')] (q : K ⟶ L) (q' : K' ⟶ L') (bE : K ⟶ K') (bB : L ⟶ L')
  (e : q ≫ bB = bE ≫ q') {x : K _⦋0⦌} {y : L _⦋0⦌} {x' : K' _⦋0⦌} {v : L' _⦋0⦌}
  (hq : q.app _ x = y) (hE : bE.app _ x = x') (h1 : q'.app _ x' = v) (h2 : bB.app _ y = v)

include e in
/-- The induced fracture-pullback maps of a strict square commute, with arbitrary vertex equations. -/
theorem fracMapV_squareG :
    (fracMapV p q' x' h1).comp (fracMapV p bE x hE) = (fracMapV p bB y h2).comp (fracMapV p q x hq) := by
  subst hq hE; exact fracMapV_square p q q' bE bB e x h1 h2

end Compose

section Sing

/-- The topology of a pointed space viewed as an object `PtCat.of A`. -/
@[reducible] def ptCatTop (A : PtSp.{u}) : TopologicalSpace (PtCat.of A).carrier := @PtSp.top (PtCat.of A)

attribute [local instance] ptCatTop

variable (p : ℕ) [hp : Fact p.Prime]

/-- `Sing` of a morphism of pointed spaces, between the `PtCat` objects as `pbFunctor` sees them. -/
abbrev sg {A B : PtSp.{u}} (f : PtCat.of A ⟶ PtCat.of B) : singX (PtCat.of A) ⟶ singX (PtCat.of B) :=
  TopCat.toSSet.map (TopCat.ofHom (@PtHom.toFun (PtCat.of A) (PtCat.of B) f))

theorem sg_vertex {A B : PtSp.{u}} (f : PtCat.of A ⟶ PtCat.of B) :
    (sg f).app _ (sx₀ (PtCat.of A)) = sx₀ (PtCat.of B) :=
  sing_vertex (X := PtCat.of A) (Y := PtCat.of B) f

variable {X Y X' Y' : PtSp.{u}} (q : PtCat.of X ⟶ PtCat.of Y) (q' : PtCat.of X' ⟶ PtCat.of Y')
  (bE : PtCat.of X ⟶ PtCat.of X') (bB : PtCat.of Y ⟶ PtCat.of Y') (e : q ≫ bB = bE ≫ q')

include e in
theorem sg_square : sg q ≫ sg bB = sg bE ≫ sg q' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun φ => TopCat.toSSet.map (TopCat.ofHom φ)) (congrArg tf e)

variable [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] [SimplyConnectedSpace X'.carrier]
  [SimplyConnectedSpace Y'.carrier]
  [T2Space X.carrier] [Topology.CWComplex (Set.univ : Set X.carrier)] [T2Space Y.carrier]
  [Topology.CWComplex (Set.univ : Set Y.carrier)] [T2Space X'.carrier]
  [Topology.CWComplex (Set.univ : Set X'.carrier)] [T2Space Y'.carrier]
  [Topology.CWComplex (Set.univ : Set Y'.carrier)]
  (hX : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base)))
  (hY : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) Y.carrier Y.base)))
  (hX' : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X'.carrier X'.base)))
  (hY' : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) Y'.carrier Y'.base)))

omit [SimplyConnectedSpace X'.carrier] [SimplyConnectedSpace Y.carrier] [SimplyConnectedSpace Y'.carrier]
  [T2Space Y.carrier] [Topology.CWComplex (Set.univ : Set Y.carrier)] [T2Space X'.carrier]
  [Topology.CWComplex (Set.univ : Set X'.carrier)] [T2Space Y'.carrier]
  [Topology.CWComplex (Set.univ : Set Y'.carrier)] in
include hX in
/-- The comparison weaknesses at `Sing` of the object `PtCat.of X`. -/
theorem weq_cmps_ptCat :
    letI := kan_completion_SX p (PtCat.of X)
    IsCubicalWeakEquivalence (cmpNM p (singX (PtCat.of X)) (sx₀ (PtCat.of X))) ∧
      IsCubicalWeakEquivalence (cmpMM p (singX (PtCat.of X)) (sx₀ (PtCat.of X))) ∧
      IsCubicalWeakEquivalence (cmpMO p (singX (PtCat.of X)) (sx₀ (PtCat.of X))) := by
  have : SimplyConnectedSpace (PtCat.of X).carrier := ‹SimplyConnectedSpace X.carrier›
  have : T2Space (PtCat.of X).carrier := ‹T2Space X.carrier›
  let : Topology.CWComplex (Set.univ : Set (PtCat.of X).carrier) :=
    ‹Topology.CWComplex (Set.univ : Set X.carrier)›
  exact (pointed_zigzag_weq p (PtCat.of X) hX).1

end Sing

end StableAdams.ArithmeticFractureSquare.ModP
