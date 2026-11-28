module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.Topology.Homotopy.Cube.OpenBox.Retraction
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex

@[expose] public section

/-!
# Relative CW lifting for the principalization family

* `hasRLPSet_jarParam`: a Serre fibration lifts `∂I^n × I^m × I ∪ I^n × I^m × {0} ⊆ I^n × I^m × I`
  (a retract of a cube).
* **`cw_domain_relative_serre_homotopy_lifting`**: for a relative CW complex `(C, D)` and a Serre
  fibration `p`, homotopies `C × I^m × I → W` lift relative to a prescribed initial lift on
  `C × I^m × {0}` and a compatible lift on `D × I^m × I`.
-/

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-! ### Cube-parametrized relative cylinders -/

section Jar

variable {E : Type v} {B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- A retract of a space homeomorphic to a cube is lifted by every Serre fibration. -/
theorem hasRLPSet_of_retract_cube (hp : IsSerreFibration p) {X : Type*} [TopologicalSpace X] {k : ℕ}
    (e : X ≃ₜ Cube k) {A : Set X} (r : C(X, A)) (hr : ∀ a ∈ A, (r a : X) = a) : HasRLPSet A p := by
  let A' : Set (Cube k) := e.symm ⁻¹' A
  let r' : C(Cube k, A') := ⟨fun y => ⟨e (r (e.symm y)), by simp [A']⟩, by fun_prop⟩
  have h : HasRLPSet A' p := hp.hasRLPSet_of_retraction r' fun y hy => by
    show e (r (e.symm y) : X) = y
    rw [hr _ hy, Homeomorph.apply_symm_apply]
  exact h.of_homeomorph e fun x => by simp [A']

/-- The retraction of `I^n × I` onto the relative disk cylinder. -/
def diskRet (n : ℕ) : C(Cube n × I, Cube n × I) :=
  ⟨fun q => StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm
      ((StableAdams.CubicalRelativeHomotopy.directJarRetraction n).retract (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm q) : Cube (n + 1)),
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.continuous.comp (continuous_subtype_val.comp
      ((StableAdams.CubicalRelativeHomotopy.directJarRetraction n).retract.continuous.comp StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm.continuous))⟩

theorem diskRet_mem (n : ℕ) (q : Cube n × I) : diskRet n q ∈ diskCylinder n := by
  have := ((StableAdams.CubicalRelativeHomotopy.directJarRetraction n).retract (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm q)).2
  rw [← splitAtLastComm_mem_diskCylinder_iff] at this
  exact this

theorem diskRet_fix (n : ℕ) {q : Cube n × I} (hq : q ∈ diskCylinder n) : diskRet n q = q := by
  have hq' : StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm q ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (n + 1) := by
    rw [← splitAtLastComm_mem_diskCylinder_iff, Homeomorph.apply_symm_apply]; exact hq
  show StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm
      ((StableAdams.CubicalRelativeHomotopy.directJarRetraction n).retract (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm q) : Cube (n + 1)) = q
  rw [(StableAdams.CubicalRelativeHomotopy.directJarRetraction n).fixes _ hq', Homeomorph.apply_symm_apply]

/-- The jar with cube parameters. -/
def jarParam (n m : ℕ) : Set (Cube n × (Cube m × I)) :=
  cubeBoundary n ×ˢ univ ∪ univ ×ˢ (univ ×ˢ {0})

/-- `I^n × I^m × I ≃ₜ I^{n+m+1}`. -/
def jarParamHomeo (n m : ℕ) : Cube n × (Cube m × I) ≃ₜ Cube (n + m + 1) :=
  ((Homeomorph.prodAssoc (Cube n) (Cube m) I).symm.trans
    ((Fin.appendHomeomorph (X := I) n m).prodCongr (Homeomorph.refl I))).trans
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm

/-- **Serre fibrations lift the cube-parametrized relative cylinders.** -/
theorem hasRLPSet_jarParam (hp : IsSerreFibration p) (n m : ℕ) : HasRLPSet (jarParam n m) p := by
  let r : C(Cube n × (Cube m × I), jarParam n m) :=
    ⟨fun q => ⟨((diskRet n (q.1, q.2.2)).1, (q.2.1, (diskRet n (q.1, q.2.2)).2)), by
      rcases diskRet_mem n (q.1, q.2.2) with h | h
      · exact Or.inr ⟨trivial, trivial, h⟩
      · exact Or.inl ⟨h.1, trivial⟩⟩, by fun_prop⟩
  refine hasRLPSet_of_retract_cube hp (jarParamHomeo n m) r ?_
  rintro ⟨x, y, t⟩ hq
  have hd : (x, t) ∈ diskCylinder n := by
    rcases hq with h | h
    · exact Or.inr ⟨h.1, trivial⟩
    · exact Or.inl h.2.2
  show ((diskRet n (x, t)).1, (y, (diskRet n (x, t)).2)) = (x, y, t)
  rw [diskRet_fix n hd]

end Jar

/-! ### CW-domain relative Serre homotopy lifting -/

section Lift

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [Topology.RelCWComplex C D]
  {E : Type v} {B : Type w} [TopologicalSpace E] [TopologicalSpace B]

/-- For a relative CW complex `(C, D)` (arbitrary
cells and dimensions) and a Serre fibration `p`, every homotopy `C × I^m × I → W` with a specified
initial lift on `C × I^m × {0}` and a compatible lift on `D × I^m × I` has a lift agreeing with both. -/
theorem cw_domain_relative_serre_homotopy_lifting (p : C(E, B)) (hp : IsSerreFibration p) (m : ℕ) :
    HasRLPSet {q : C × (Cube m × I) | q.2.2 = 0 ∨ (q.1 : X) ∈ D} p := by
  have h := StableAdams.ArithmeticFractureSquare.CWHEP.hasRLPSet_relCW_param_general (C := C) (D := D) (p := p)
    (T₀ := (univ ×ˢ {0} : Set (Cube m × I))) (isClosed_univ.prod isClosed_singleton)
    fun n => hasRLPSet_jarParam hp n m
  simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using h

end Lift

end StableAdams.ConnectiveComplexKTheory.Principalization
