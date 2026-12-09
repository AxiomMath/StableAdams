module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.RelGenLoop
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Shared inputs for the three nested kernel calculations

* `isClosed_boundary`, the closed last-coordinate faces and side of `I^{n+1}`, and the
  boundary decomposition `∂I^{n+1} = {t = 1} ∪ {t = 0} ∪ {z ∈ ∂I^n}` in the coordinates
  `splitAtLast y = (t, z)` (`mem_boundary_succ_iff`);
* `boundaryMap`: a function on `I × I^n` continuous on `I × ∂I^n` as an actual
  `C(I × ∂I^n, Y)`;
* `SourceExt Y m`: the ordinary source-boundary extension property for target `Y` in
  dimension `m`, exactly as an explicit hypothesis (no inhabitant is asserted);
* `Compression S s`: the full-boundary compression implication for a pair `(Z, S, s)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

open StableAdams.CubicalRelativeHomotopy

lemma isClosed_boundary (n : ℕ) : IsClosed (∂I^n) := by
  have : (∂I^n) = ⋃ i : Fin n, ({y : I^Fin n | y i = 0} ∪ {y | y i = 1}) := by
    ext y; simp [_root_.Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

lemma continuous_splitFst {n : ℕ} :
    Continuous (fun y : I^Fin (n + 1) => (Cube.splitAtLast y).1) :=
  continuous_fst.comp Cube.splitAtLast.continuous

lemma continuous_splitSnd {n : ℕ} :
    Continuous (fun y : I^Fin (n + 1) => (Cube.splitAtLast y).2) :=
  continuous_snd.comp Cube.splitAtLast.continuous

/-- The face `{(t, z) | t = t₀}` is closed. -/
lemma isClosed_face {n : ℕ} (t₀ : I) :
    IsClosed {y : I^Fin (n + 1) | (Cube.splitAtLast y).1 = t₀} :=
  isClosed_eq continuous_splitFst continuous_const

/-- The side `{(t, z) | z ∈ ∂I^n}` is closed. -/
lemma isClosed_side {n : ℕ} : IsClosed {y : I^Fin (n + 1) | (Cube.splitAtLast y).2 ∈ ∂I^n} :=
  (isClosed_boundary n).preimage continuous_splitSnd

/-- `∂I^{n+1} = T₁ ∪ T₀ ∪ S` in split coordinates. -/
lemma mem_boundary_succ_iff {n : ℕ} {y : I^Fin (n + 1)} :
    y ∈ (∂I^(n + 1)) ↔ (Cube.splitAtLast y).1 = 1 ∨ (Cube.splitAtLast y).1 = 0 ∨
      (Cube.splitAtLast y).2 ∈ ∂I^n := by
  constructor
  · intro hy
    rcases Cube.mem_boundaryLid_or_mem_boundaryJar_of_mem_boundary y hy with hl | hj
    · left; rw [Cube.splitAtLast_fst_eq]; exact hl
    · right; exact Cube.mem_boundaryJar_iff_splitAtLast.1 hj
  · rintro (h1 | h0 | hs)
    · exact ⟨Fin.last n, Or.inr (by rw [← Cube.splitAtLast_fst_eq y]; exact h1)⟩
    · exact ⟨Fin.last n, Or.inl (by rw [← Cube.splitAtLast_fst_eq y]; exact h0)⟩
    · exact Cube.boundaryJar_subset_boundary _ (Cube.mem_boundaryJar_iff_splitAtLast.2 (Or.inr hs))

/-- `J_{n+1} = T₀ ∪ S` in split coordinates. -/
lemma mem_jar_succ_iff {n : ℕ} {y : I^Fin (n + 1)} :
    y ∈ (⊔I^(n + 1)) ↔ (Cube.splitAtLast y).1 = 0 ∨ (Cube.splitAtLast y).2 ∈ ∂I^n :=
  Cube.mem_boundaryJar_iff_splitAtLast

lemma isClosed_jar {n : ℕ} : IsClosed (⊔I^(n + 1)) := by
  have : (⊔I^(n + 1)) = {y : I^Fin (n + 1) | (Cube.splitAtLast y).1 = 0} ∪
      {y | (Cube.splitAtLast y).2 ∈ ∂I^n} := by
    ext y; exact mem_jar_succ_iff
  rw [this]
  exact (isClosed_face 0).union isClosed_side

@[simp] lemma split_symm {n : ℕ} (t : I) (z : I^Fin n) :
    Cube.splitAtLast (Cube.splitAtLast.symm (t, z)) = (t, z) :=
  Cube.splitAtLast.apply_symm_apply _

lemma inclToTop_eq {n : ℕ} (z : I^Fin n) : Cube.inclToTop z = Cube.splitAtLast.symm (1, z) := rfl

lemma symm_split {n : ℕ} (y : I^Fin (n + 1)) :
    Cube.splitAtLast.symm ((Cube.splitAtLast y).1, (Cube.splitAtLast y).2) = y :=
  Cube.splitAtLast.symm_apply_apply y

/-- The point `splitAtLast⁻¹(t, z)` with `z ∈ ∂Iⁿ` is on the side of `∂I^{n+1}`. -/
lemma side_mem_boundary {n : ℕ} (t : I) {z : I^Fin n} (hz : z ∈ ∂I^n) :
    Cube.splitAtLast.symm (t, z) ∈ (∂I^(n + 1)) :=
  mem_boundary_succ_iff.2 (Or.inr (Or.inr (by rw [split_symm]; exact hz)))

lemma face_mem_boundary_one {n : ℕ} (z : I^Fin n) :
    Cube.splitAtLast.symm (1, z) ∈ (∂I^(n + 1)) :=
  mem_boundary_succ_iff.2 (Or.inl (by rw [split_symm]))

lemma face_mem_boundary_zero {n : ℕ} (z : I^Fin n) :
    Cube.splitAtLast.symm (0, z) ∈ (∂I^(n + 1)) :=
  mem_boundary_succ_iff.2 (Or.inr (Or.inl (by rw [split_symm])))

/-- A function on `I × Iⁿ` continuous on `I × ∂Iⁿ`, as an actual map `I × ∂Iⁿ → Y`. -/
def boundaryMap {Y : Type*} [TopologicalSpace Y] {n : ℕ} (f : I × (I^Fin n) → Y)
    (hf : ContinuousOn f {p | p.2 ∈ ∂I^n}) : C(I × (∂I^n), Y) :=
  ⟨fun p => f (p.1, p.2.val),
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => p.2.2)⟩

@[simp] lemma boundaryMap_apply {Y : Type*} [TopologicalSpace Y] {n : ℕ} (f : I × (I^Fin n) → Y)
    (hf : ContinuousOn f {p | p.2 ∈ ∂I^n}) (p : I × (∂I^n)) :
    boundaryMap f hf p = f (p.1, p.2.val) := rfl

/-- **The ordinary source-boundary extension property** for target `Y` in dimension `m`: every
continuous `F : Iᵐ → Y` and jointly continuous `h : I × ∂Iᵐ → Y` with `h(0, z) = F(z)` admit a
jointly continuous `E : I × Iᵐ → Y` with `E(0, y) = F(y)` and `E(s, z) = h(s, z)` on the entire
boundary at every time. An explicit hypothesis; no inhabitant is asserted. -/
def SourceExt (Y : Type*) [TopologicalSpace Y] (m : ℕ) : Prop :=
  ∀ (F : C(I^Fin m, Y)) (h : C(I × (∂I^m), Y)), (∀ z : ∂I^m, h (0, z) = F z) →
    ∃ E : C(I × (I^Fin m), Y), (∀ y, E (0, y) = F y) ∧ ∀ (s : I) (z : ∂I^m), E (s, z.val) = h (s, z)

/-- **The full-boundary compression implication** for a pair `(Z, S, s)`: every actual relative
representative with null class is homotopic, rel the entire boundary, to a cube with whole range
in `S`. An explicit hypothesis; no inhabitant is asserted. -/
def Compression {Z : Type*} [TopologicalSpace Z] (S : Set Z) (s : S) : Prop :=
  ∀ (d : ℕ) (f : RelGenLoop d Z S s), (⟦f⟧ : π_rel d Z S s) = ⟦RelGenLoop.const⟧ →
    ∃ g : C(I^Fin d, Z), (∀ y, g y ∈ S) ∧ ContinuousMap.HomotopicRel f.val g (∂I^d)

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

end
