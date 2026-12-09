module

public import StableAdams.Topology.Category.CGWH.Pointed.SmashPower
public import StableAdams.Topology.Category.CGWH.Pointed.Circle
public import StableAdams.Topology.Homotopy.HomotopyGroup.CubePermutationSign
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# The rotation homotopy on the native sphere `C_t^{∧ι}` (target-side coordinate permutations)

On the native smash power `powObj C_t ι` of the native circle `C_t = I/∂I` (the realized sphere levels
`TopSp.Sph n = powObj C_t (Fin n)`, `RealizedSmashPower.sphereLevelHomeo`):

* `cubeQ : I^ι → C_t^{∧ι}`, `y ↦ powMk (circleMk ∘ y)`, is a continuous closed surjection (the cube is
  compact Hausdorff, the smash power is weak Hausdorff), hence a quotient map (`isQuotientMap_cubeQ`);
  `cubeQ y = cubeQ y'` iff `y = y'` or both lie on the cube boundary (`cubeQ_eq_iff`);
* the sup-norm rotation `rotCube i j` descends: `rotF : C_t^{∧ι} × I → C_t^{∧ι}`,
  `rotF (cubeQ y, t) = cubeQ (rotCube i j (tπ/2) y)`, continuous (`continuous_rotF`);
* **`rotHomP`**: a based homotopy (rel the base point) from the identity to `swapRefl i j`, where
  `swapRefl i j (cubeQ y) = cubeQ y'`, `y'_i = 1 - y_j`, `y'_j = y_i` (`swapRefl_cubeQ`).
-/

open CategoryTheory Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp StableAdams.ConnectiveComplexKTheory.SymStab.CubeSwap
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare

variable {ι : Type} [Finite ι] [DecidableEq ι]

/-- The native circle at universe `0`. -/
abbrev Cir : PtCGWH.{0} := PtCGWH.circle.{0}

/-- The circle class of a point of `I`. -/
def cmk (t : I) : Cir := circleMk.{0} ⟨t⟩

lemma continuous_cmk : Continuous cmk := circleMk.{0}.continuous.comp continuous_uliftUp

lemma cmk_eq_pt_iff (t : I) : cmk t = Cir.pt ↔ t = 0 ∨ t = 1 := by
  rw [show Cir.pt = circleMk.{0} ⟨0⟩ from rfl, cmk, circleMk_eq_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl (congrArg ULift.down h)
    · exact h
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨Or.inr h, Or.inl rfl⟩

lemma cmk_inj {s t : I} (h : cmk s = cmk t) (hs : ¬ (s = 0 ∨ s = 1)) : s = t := by
  rw [cmk, cmk, circleMk_eq_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact congrArg ULift.down h
  · exact absurd h hs

lemma cmk_surjective : Function.Surjective cmk := by
  intro c
  induction c using Quot.ind with
  | mk a => exact ⟨a.down, rfl⟩

/-! ### Equality in the smash power -/

lemma pe_symm_mem_powW {X : PtCGWH.{0}} (x : ι → X) :
    (pe X ι).symm (x, ⟨true⟩) ∈ powW X ι ↔ ∃ k, x k = X.pt := by
  simp [powW]

lemma powMk_eq_iff {X : PtCGWH.{0}} (x x' : ι → X) :
    powMk x = powMk x' ↔ x = x' ∨ ((∃ k, x k = X.pt) ∧ ∃ k, x' k = X.pt) := by
  change (Quot.mk _ _ : Collapse (powW X ι)) = Quot.mk _ _ ↔ _
  rw [collapse_mk_eq_iff, pe_symm_mem_powW, pe_symm_mem_powW]
  constructor
  · rintro (h | h)
    · left
      have := congrArg (pe X ι) h
      simpa using this
    · exact Or.inr h
  · rintro (h | h)
    · left; rw [h]
    · exact Or.inr h

lemma powMk_eq_pt_iff {X : PtCGWH.{0}} (x : ι → X) :
    powMk x = (powObj X ι).pt ↔ ∃ k, x k = X.pt := by
  change (Quot.mk _ _ : Collapse (powW X ι)) = Quot.mk _ _ ↔ _
  rw [collapse_mk_eq_iff, pe_symm_mem_powW]
  constructor
  · rintro (h | h)
    · have := congrArg (fun p => ((pe X ι p).2.down)) h
      simp at this
    · exact h.1
  · intro h
    exact Or.inr ⟨h, Or.inl (by simp)⟩

/-! ### The cube quotient -/

instance isGeneratedBy_cube : IsGeneratedBy tests.{0} (ι → I) := isGeneratedBy_of_locallyCompact _

/-- The cube quotient `I^ι → C_t^{∧ι}`. -/
def cubeQ (y : ι → I) : powObj Cir ι := powMk (fun k => cmk (y k))

lemma continuous_cubeQ : Continuous (cubeQ (ι := ι)) :=
  continuous_quot_mk.comp (continuous_pe_symm (X := Cir) (ι := ι)
    (g := fun y : ι → I => ((fun k => cmk (y k)), (⟨true⟩ : Flag.{0})))
    ((continuous_pi fun k => continuous_cmk.comp (continuous_apply k)).prodMk continuous_const))

lemma cubeQ_eq_pt_iff (y : ι → I) : cubeQ y = (powObj Cir ι).pt ↔ y ∈ Cube.boundary ι := by
  rw [cubeQ, powMk_eq_pt_iff]
  simp only [cmk_eq_pt_iff]
  rfl

lemma cubeQ_eq_iff (y y' : ι → I) :
    cubeQ y = cubeQ y' ↔ y = y' ∨ (y ∈ Cube.boundary ι ∧ y' ∈ Cube.boundary ι) := by
  constructor
  · intro h
    by_cases hy : y ∈ Cube.boundary ι
    · right
      refine ⟨hy, ?_⟩
      rw [← cubeQ_eq_pt_iff, ← h, cubeQ_eq_pt_iff]; exact hy
    · left
      rw [cubeQ, cubeQ, powMk_eq_iff] at h
      rcases h with h | ⟨⟨k, hk⟩, -⟩
      · funext k
        refine cmk_inj (congrFun h k) fun hk => hy ⟨k, hk⟩
      · exact absurd ⟨k, (cmk_eq_pt_iff _).1 hk⟩ hy
  · rintro (h | ⟨h, h'⟩)
    · rw [h]
    · rw [(cubeQ_eq_pt_iff y).2 h, (cubeQ_eq_pt_iff y').2 h']

lemma cubeQ_surjective [Nonempty ι] : Function.Surjective (cubeQ (ι := ι)) := by
  intro z
  induction z using pow_ind with
  | hpt =>
    exact ⟨fun _ => 0, (cubeQ_eq_pt_iff _).2 ⟨Classical.arbitrary ι, Or.inl rfl⟩⟩
  | hmk x =>
    refine ⟨fun k => Function.surjInv cmk_surjective (x k), ?_⟩
    rw [cubeQ]
    congr 1
    funext k
    exact Function.surjInv_eq cmk_surjective (x k)

lemma isWeakHausdorff_powObj : IsWeakHausdorff (powObj Cir ι) :=
  isWeakHausdorff_collapse (isWeakHausdorff_powP Cir ι) (isClosed_powW Cir ι)

lemma isClosedMap_cubeQ : IsClosedMap (cubeQ (ι := ι)) := fun A hA =>
  isWeakHausdorff_powObj.isClosed_image ⟨cubeQ, continuous_cubeQ⟩ hA

lemma isQuotientMap_cubeQ [Nonempty ι] : IsQuotientMap (cubeQ (ι := ι)) :=
  isClosedMap_cubeQ.isQuotientMap continuous_cubeQ cubeQ_surjective

/-! ### The descended rotation -/

variable (i j : ι)

/-- The rotation at time `t`, on cube points. -/
def rotY (t : I) (y : ι → I) : ι → I := rotCube i j ((t : ℝ) * (Real.pi / 2)) y

lemma rotY_boundary (hij : i ≠ j) (t : I) {y : ι → I} (hy : y ∈ Cube.boundary ι) :
    rotY i j t y ∈ Cube.boundary ι := rotCube_boundary i j hij _ hy

lemma cubeQ_rotY_congr (hij : i ≠ j) (t : I) {y y' : ι → I} (h : cubeQ y = cubeQ y') :
    cubeQ (rotY i j t y) = cubeQ (rotY i j t y') := by
  rcases (cubeQ_eq_iff y y').1 h with h | ⟨hy, hy'⟩
  · rw [h]
  · exact (cubeQ_eq_iff _ _).2 (Or.inr ⟨rotY_boundary i j hij t hy, rotY_boundary i j hij t hy'⟩)

/-- **The descended rotation** `C_t^{∧ι} × I → C_t^{∧ι}`. -/
def rotF [Nonempty ι] (p : powObj Cir ι × I) : powObj Cir ι :=
  cubeQ (rotY i j p.2 (Function.surjInv (cubeQ_surjective (ι := ι)) p.1))

lemma rotF_cubeQ [Nonempty ι] (hij : i ≠ j) (y : ι → I) (t : I) :
    rotF i j (cubeQ y, t) = cubeQ (rotY i j t y) :=
  cubeQ_rotY_congr i j hij t (Function.surjInv_eq cubeQ_surjective (cubeQ y))

lemma continuous_rotY : Continuous fun p : (ι → I) × I => rotY i j p.2 p.1 := by
  have hθ : Continuous fun p : (ι → I) × I => ((p.2 : ℝ) * (Real.pi / 2), p.1) := by fun_prop
  exact ((continuous_rotCube i j).comp hθ).congr fun _ => rfl

lemma continuous_rotF [Nonempty ι] (hij : i ≠ j) : Continuous (rotF (ι := ι) i j) := by
  refine isQuotientMap_cubeQ.continuous_lift_prod_left ?_
  have h : (fun p : (ι → I) × I => rotF i j (cubeQ p.1, p.2)) =
      fun p => cubeQ (rotY i j p.2 p.1) := funext fun p => rotF_cubeQ i j hij p.1 p.2
  rw [h]
  exact continuous_cubeQ.comp (continuous_rotY i j)

lemma rotF_pt [Nonempty ι] (hij : i ≠ j) (t : I) :
    rotF i j ((powObj Cir ι).pt, t) = (powObj Cir ι).pt := by
  obtain ⟨y, hy⟩ := cubeQ_surjective ((powObj Cir ι).pt)
  have hb := (cubeQ_eq_pt_iff y).1 hy
  have h : rotF i j (cubeQ y, t) = (powObj Cir ι).pt := by
    rw [rotF_cubeQ i j hij, cubeQ_eq_pt_iff]
    exact rotY_boundary i j hij t hb
  rwa [hy] at h

lemma rotF_zero [Nonempty ι] (hij : i ≠ j) (z : powObj Cir ι) : rotF i j (z, 0) = z := by
  obtain ⟨y, rfl⟩ := cubeQ_surjective z
  rw [rotF_cubeQ i j hij, rotY, Set.Icc.coe_zero, zero_mul, rotCube_zero]

/-- The cube point `y'` with `y'_i = 1 - y_j`, `y'_j = y_i`. -/
def swapReflY (y : ι → I) : ι → I := fun k => if k = i then σ (y j) else if k = j then y i else y k

/-- **The endpoint map** `C_t^{∧ι} → C_t^{∧ι}`. -/
def swapRefl [Nonempty ι] (hij : i ≠ j) : C(powObj Cir ι, powObj Cir ι) :=
  ⟨fun z => rotF i j (z, 1), (continuous_rotF i j hij).comp (continuous_id.prodMk continuous_const)⟩

lemma swapRefl_cubeQ [Nonempty ι] (hij : i ≠ j) (y : ι → I) :
    swapRefl i j hij (cubeQ y) = cubeQ (swapReflY i j y) := by
  change rotF i j (cubeQ y, 1) = _
  rw [rotF_cubeQ i j hij, rotY, Set.Icc.coe_one, one_mul, rotCube_pi_div_two i j hij]
  rfl

/-- **The rotation homotopy** from the identity to `swapRefl`, relative to the base point. -/
def rotHomP [Nonempty ι] (hij : i ≠ j) :
    (ContinuousMap.id (powObj Cir ι)).HomotopyRel (swapRefl i j hij) {(powObj Cir ι).pt} where
  toFun p := rotF i j (p.2, p.1)
  continuous_toFun := (continuous_rotF i j hij).comp continuous_swap
  map_zero_left z := rotF_zero i j hij z
  map_one_left _ := rfl
  prop' t z hz := by
    rw [Set.mem_singleton_iff.1 hz]
    exact rotF_pt i j hij t

end StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot
