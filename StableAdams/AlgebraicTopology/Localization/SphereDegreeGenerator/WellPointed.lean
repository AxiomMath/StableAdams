module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.Cofibration.NDRProductUnion

@[expose] public section

/-!
# Well-pointedness of the cubical sphere and the cylinder inclusion


* `isClosedHEP_cubeBoundary`: `∂I^n ⊆ I^n` is a closed HEP pair (induction over
  `I^{m+1} = I^m × I^1` with the product-union theorem `ndr_prod_union_exact`);
* `sphereBaseNDR`, `isClosedHEP_sphereBase`: the cubical sphere `S^n = I^n/∂I^n` is well pointed
  (the NDR data of `∂I^n` descend to the quotient);
* `T2Space (CubeSphere n)` (compact collapse of a Hausdorff space);
* `isClosedEmbedding_i`, `hasHEP_i`: the bottom inclusion `i_{s,n} : S^n → B_{s,n}` is a closed
  embedding with the homotopy extension property.
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open StableAdams.ArithmeticFractureSquare.Telescope (HasHEP)

/-! ### `∂I^n ⊆ I^n` is a closed HEP pair -/

theorem isClosedHEP_empty' {Z : Type} [TopologicalSpace Z] : IsClosedHEP.{0} (∅ : Set Z) :=
  ⟨isClosed_empty, fun _ _ g _ _ =>
    ⟨g.comp ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun a => (notMem_empty _ a.2).elim⟩⟩

theorem isClosedHEP_cubeBoundary_one : IsClosedHEP.{0} (cubeBoundary 1) := by
  refine isClosedHEP_of_homeomorph (Homeomorph.funUnique (Fin 1) I).symm ?_
    isClosedHEP_intervalBoundary
  ext t
  simp only [mem_preimage, cubeBoundary, mem_ofPred_eq, intervalBoundary, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    simpa [Homeomorph.funUnique] using hi
  · intro h
    exact ⟨0, by simpa [Homeomorph.funUnique] using h⟩

/-- `∂I^n ⊆ I^n` is a closed HEP subspace. -/
theorem isClosedHEP_cubeBoundary : ∀ n : ℕ, IsClosedHEP.{0} (cubeBoundary n)
  | 0 => by rw [cubeBoundary_zero]; exact isClosedHEP_empty'
  | m + 1 =>
    isClosedHEP_of_homeomorph (Fin.appendHomeomorph (X := I) m 1)
      (appendHomeomorph_preimage_cubeBoundary m 1)
      (ndr_prod_union_exact.{0, 0, 0} (isClosedHEP_cubeBoundary m) isClosedHEP_cubeBoundary_one)

/-! ### The sphere is well pointed and Hausdorff -/

section Sphere

variable (n : ℕ) [NeZero n]

/-- Regular NDR data for `∂I^n ⊆ I^n`. -/
def cubeBoundaryNDR : NDRPair (cubeBoundary n) := (ndr_of_closed_hep (isClosedHEP_cubeBoundary n)).some

omit [NeZero n] in
theorem isQuotientMap_sphereMk : IsQuotientMap (sphereMk n) := isQuotientMap_quot_mk

/-- The deformation of the NDR data, descended to `S^n × I`. -/
def sphereH : C(CubeSphere n × I, CubeSphere n) where
  toFun := fun p => Quot.lift (fun x => sphereMk n ((cubeBoundaryNDR n).h (x, p.2)))
    (fun a b hab => by
      rw [(cubeBoundaryNDR n).h_fix a hab.1, (cubeBoundaryNDR n).h_fix b hab.2]
      exact Quot.sound hab) p.1
  continuous_toFun := by
    refine (isQuotientMap_sphereMk n).continuous_lift_prod_left ?_
    exact (sphereMk n).continuous.comp ((cubeBoundaryNDR n).h.continuous)

omit [NeZero n] in
theorem sphereH_mk (x : Cube n) (t : I) :
    sphereH n (sphereMk n x, t) = sphereMk n ((cubeBoundaryNDR n).h (x, t)) := rfl

/-- The clock of the NDR data, descended to `S^n`. -/
def sphereU : C(CubeSphere n, I) where
  toFun := Quot.lift (cubeBoundaryNDR n).u (fun a b hab => by
    have ha : a ∈ (cubeBoundaryNDR n).u ⁻¹' {0} := by
      rw [(cubeBoundaryNDR n).preimage_zero]; exact hab.1
    have hb : b ∈ (cubeBoundaryNDR n).u ⁻¹' {0} := by
      rw [(cubeBoundaryNDR n).preimage_zero]; exact hab.2
    exact ha.trans hb.symm)
  continuous_toFun := continuous_quot_lift _ (cubeBoundaryNDR n).u.continuous

omit [NeZero n] in
theorem sphereU_mk (x : Cube n) : sphereU n (sphereMk n x) = (cubeBoundaryNDR n).u x := rfl

/-- **The cubical sphere is well pointed**: NDR data for the basepoint of `S^n`. -/
def sphereBaseNDR : NDRPair ({sphereBase n} : Set (CubeSphere n)) where
  u := sphereU n
  h := sphereH n
  preimage_zero := by
    ext p
    induction p using Quot.ind with
    | mk x =>
      change (cubeBoundaryNDR n).u x ∈ ({0} : Set I) ↔ sphereMk n x ∈ ({sphereBase n} : Set _)
      rw [mem_singleton_iff, mem_singleton_iff, SphereDegree.sphereMk_eq_base_iff]
      exact Set.ext_iff.1 (cubeBoundaryNDR n).preimage_zero x
  h_zero p := by
    induction p using Quot.ind with
    | mk x => exact congrArg (sphereMk n) ((cubeBoundaryNDR n).h_zero x)
  h_fix a ha t := by
    rw [mem_singleton_iff] at ha
    subst ha
    change sphereMk n ((cubeBoundaryNDR n).h (cubeCorner n, t)) = sphereMk n (cubeCorner n)
    rw [(cubeBoundaryNDR n).h_fix _ (cubeCorner_mem n)]
  h_mem p t h1 ht := by
    induction p using Quot.ind with
    | mk x =>
      change sphereMk n ((cubeBoundaryNDR n).h (x, t)) ∈ ({sphereBase n} : Set _)
      rw [mem_singleton_iff, SphereDegree.sphereMk_eq_base_iff]
      exact (cubeBoundaryNDR n).h_mem x t h1 ht

/-- **The cubical sphere is well pointed**, for HEP targets in every universe. -/
theorem isClosedHEP_sphereBase : IsClosedHEP.{u} ({sphereBase n} : Set (CubeSphere n)) :=
  (sphereBaseNDR n).isClosedHEP

/-- The cubical sphere is Hausdorff. -/
instance t2Space_cubeSphere : T2Space (CubeSphere n) :=
  t2Space_collapse (B := Cube n) (A := cubeBoundary n) (isClosed_cubeBoundary n).isCompact

end Sphere

/-! ### The cylinder inclusion `i_{s,n}` -/

section Cylinder

variable (s : ℤ) (n : ℕ) [NeZero n]

/-- `i_{s,n} : S^n → B_{s,n}` is a closed embedding. -/
theorem isClosedEmbedding_i : IsClosedEmbedding (SphereDegree.i s n) :=
  (Pushout.isClosedEmbedding_inX
    (ndr_prod_union_exact.{0, 0, 0} (isClosedHEP_sphereBase.{0} n)
      isClosedHEP_intervalBoundary).1).comp
    (Pushout.isClosedEmbedding_inX (isClosedHEP_sphereBase.{0} n).1)

/-- `i_{s,n} : S^n → B_{s,n}` has the homotopy extension property. -/
theorem hasHEP_i : HasHEP.{0} (SphereDegree.i s n) :=
  hasHEP_cylBot _ _ _ (isClosedHEP_sphereBase.{0} n) (isClosedHEP_sphereBase.{0} n)

end Cylinder

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
