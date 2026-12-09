module

public import StableAdams.Topology.CWComplex.Attachment.Basic
public import StableAdams.Topology.MappingSpace.CubicalSphere
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
open Topology Set ContinuousMap
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegreeGen

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationDegree

variable (n : ℕ) [NeZero n]

abbrev SphereWedge := IndexedWedge (fun _ : Fin 2 => sphereBase n)

abbrev wedgeBase : SphereWedge n := IndexedWedge.base

def wedgeIncl (j : Fin 2) : PtMapSet (sphereBase n) (wedgeBase n) :=
  ⟨IndexedWedge.incl (p₀ := fun _ : Fin 2 => sphereBase n) j,
    IndexedWedge.incl_base (p₀ := fun _ : Fin 2 => sphereBase n) j⟩

def sphereDesc {Z : Type*} [TopologicalSpace Z] {z : Z}
    (a : Ω^ (Fin n) Z z) : PtMapSet (sphereBase n) z :=
  (sphereLoopEquiv n z).symm a

theorem sphereDesc_apply {Z : Type*} [TopologicalSpace Z] {z : Z}
    (a : Ω^ (Fin n) Z z) (t : Cube n) :
    (sphereDesc n a).1 (sphereMk n t) = a t := rfl

def wedgeFold {Z : Type*} [TopologicalSpace Z] {z : Z}
    (f : Fin 2 → PtMapSet (sphereBase n) z) : PtMapSet (wedgeBase n) z :=
  ⟨IndexedWedge.lift (fun j => (f j).1) z (fun j => (f j).2), rfl⟩

theorem wedgeFold_incl {Z : Type*} [TopologicalSpace Z] {z : Z}
    (f : Fin 2 → PtMapSet (sphereBase n) z) (j : Fin 2) (x : CubeSphere n) :
    (wedgeFold n f).1 ((wedgeIncl n j).1 x) = (f j).1 x := rfl

def pinchAt (c : Ioo (0 : ℝ) 1) : PtMapSet (sphereBase n) (wedgeBase n) :=
  sphereDesc n (catAt 0 c
    (sphereLoopEquiv n (wedgeBase n) (wedgeIncl n 0))
    (sphereLoopEquiv n (wedgeBase n) (wedgeIncl n 1)))

def concatSphere {Z : Type*} [TopologicalSpace Z] {z : Z}
    (c : Ioo (0 : ℝ) 1) (f g : PtMapSet (sphereBase n) z) :
    PtMapSet (sphereBase n) z :=
  sphereDesc n (catAt 0 c (sphereLoopEquiv n z f) (sphereLoopEquiv n z g))

theorem fold_pinch {Z : Type*} [TopologicalSpace Z] {z : Z}
    (c : Ioo (0 : ℝ) 1) (f : Fin 2 → PtMapSet (sphereBase n) z) :
    (wedgeFold n f).1.comp (pinchAt n c).1 = (concatSphere n c (f 0) (f 1)).1 := by
  ext x
  induction x using Quot.ind with
  | mk t =>
    change (wedgeFold n f).1
      (catAt 0 c (sphereLoopEquiv n (wedgeBase n) (wedgeIncl n 0))
        (sphereLoopEquiv n (wedgeBase n) (wedgeIncl n 1)) t) =
      catAt 0 c (sphereLoopEquiv n z (f 0)) (sphereLoopEquiv n z (f 1)) t
    have h := congrArg (fun a => a t)
      (map_catAt (wedgeFold n f).1 (wedgeFold n f).2 0 c
        (sphereLoopEquiv n (wedgeBase n) (wedgeIncl n 0))
        (sphereLoopEquiv n (wedgeBase n) (wedgeIncl n 1)))
    exact h

def collapseFamily (j k : Fin 2) : PtMapSet (sphereBase n) (sphereBase n) :=
  if k = j then ⟨ContinuousMap.id _, rfl⟩ else ⟨ContinuousMap.const _ _, rfl⟩

def wedgeCollapse (j : Fin 2) : PtMapSet (wedgeBase n) (sphereBase n) :=
  wedgeFold n (collapseFamily n j)

theorem wedgeCollapse_incl_same (j : Fin 2) (x : CubeSphere n) :
    (wedgeCollapse n j).1 ((wedgeIncl n j).1 x) = x := by
  simp [wedgeCollapse, wedgeFold_incl, collapseFamily]

theorem wedgeCollapse_incl_other {j k : Fin 2} (h : k ≠ j) (x : CubeSphere n) :
    (wedgeCollapse n j).1 ((wedgeIncl n k).1 x) = sphereBase n := by
  change (collapseFamily n j k).1 x = sphereBase n
  rw [collapseFamily, ite_eq_right h]
  rfl

theorem sphere_homotopic_of_hcls {Z : Type*} [TopologicalSpace Z] {z : Z}
    (f g : PtMapSet (sphereBase n) z)
    (h : hcls (sphereLoopEquiv n z f) = hcls (sphereLoopEquiv n z g)) :
    HomotopicRel f.1 g.1 {sphereBase n} := by
  have : IsGeneratedBy tests.{0} (CubeSphere n) := isGeneratedBy_of_locallyCompact _
  apply (joined_iff_homotopicRel f g).1
  have he : ZerothHomotopy.mk (ptMk.{0} f) = ZerothHomotopy.mk (ptMk.{0} g) :=
    (sphereComponentsEquiv.{0} n z).injective h
  exact Quotient.exact he

theorem collapse_pinch_homotopic (c : Ioo (0 : ℝ) 1) (j : Fin 2) :
    HomotopicRel ((wedgeCollapse n j).1.comp (pinchAt n c).1)
      (ContinuousMap.id _) {sphereBase n} := by
  let f : PtMapSet (sphereBase n) (sphereBase n) :=
    ⟨(wedgeCollapse n j).1.comp (pinchAt n c).1,
      (congrArg (wedgeCollapse n j).1 (pinchAt n c).2).trans (wedgeCollapse n j).2⟩
  apply sphere_homotopic_of_hcls n f ⟨ContinuousMap.id _, rfl⟩
  have hf : f = concatSphere n c (collapseFamily n j 0) (collapseFamily n j 1) :=
    Subtype.ext (fold_pinch n c (collapseFamily n j))
  rw [hf]
  change hcls (catAt 0 c _ _) = _
  rw [hcls_catAt]
  fin_cases j
  · change hcls (GenLoop.const : Ω^ (Fin n) (CubeSphere n) (sphereBase n)) *
      hcls (tautLoop n) = hcls (tautLoop n)
    rw [hcls_const, one_mul]
  · change hcls (tautLoop n) *
      hcls (GenLoop.const : Ω^ (Fin n) (CubeSphere n) (sphereBase n)) = hcls (tautLoop n)
    rw [hcls_const, mul_one]

end StableAdams.LocalizedTwoSphere.LocalizationDegree
