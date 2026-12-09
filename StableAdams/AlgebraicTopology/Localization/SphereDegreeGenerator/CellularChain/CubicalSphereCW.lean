module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RelativeCW
public import TauCeti.Topology.CWComplex.Abstract.AttachCells
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.NoetherianSpace

@[expose] public section

/-!
# The cubical sphere as a one-cell relative CW complex

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`.

The cubical sphere `S^m = I^m/∂I^m` is obtained from its basepoint by attaching one `m`-cell with
characteristic map `b ↦ [(b + 1)/2]` (`sphereChar`). This gives a classical relative CW structure
`sphereCW m` on `S^m` relative to the basepoint, with a single `m`-cell; its cellular chain group in
degree `m` is the model target `H_m(S^m, *)` of the degree computation.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Set Metric TauCeti StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Model

variable (m : ℕ)

/-- The cube coordinates `(b + 1)/2` of a ball point. -/
def cubeOfBall (b : closedBall (0 : Fin m → ℝ) 1) : Cube m := fun i => ballCoord b i

theorem continuous_cubeOfBall : Continuous (cubeOfBall m) :=
  continuous_pi fun _ => continuous_ballCoord _

theorem cubeOfBall_mem_boundary (b : closedBall (0 : Fin m → ℝ) 1)
    (hb : ‖(b : Fin m → ℝ)‖ = 1) : cubeOfBall m b ∈ cubeBoundary m := by
  obtain ⟨i, hi⟩ := exists_abs_eq_one b hb
  exact ⟨i, (ballCoord_bd_iff b i).2 hi⟩

theorem cubeOfBall_notMem_boundary (b : closedBall (0 : Fin m → ℝ) 1)
    (hb : ‖(b : Fin m → ℝ)‖ < 1) : cubeOfBall m b ∉ cubeBoundary m := by
  rintro ⟨i, hi⟩
  exact ((norm_lt_one_iff b).1 hb i).ne ((ballCoord_bd_iff b i).1 hi)

theorem cubeOfBall_injective : Function.Injective (cubeOfBall m) := fun _ _ h =>
  Subtype.ext (funext fun i => ballCoord_inj (congrFun h i))

/-- The ball point with cube coordinates `y`. -/
def ballOfCube (y : Cube m) : closedBall (0 : Fin m → ℝ) 1 :=
  ⟨fun i => cubeToBallCoord (y i), mem_closedBall_of_coords fun _ => abs_cubeToBallCoord_le _⟩

theorem cubeOfBall_ballOfCube (y : Cube m) : cubeOfBall m (ballOfCube m y) = y :=
  funext fun _ => ballCoord_eq_of rfl

variable [NeZero m]

/-- The characteristic map of the top cell of `S^m`, `b ↦ [(b + 1)/2]`. -/
def sphereChar : C(closedBall (0 : Fin m → ℝ) 1, CubeSphere m) :=
  (sphereMk m).comp ⟨cubeOfBall m, continuous_cubeOfBall m⟩

omit [NeZero m] in
theorem sphereChar_apply (b : closedBall (0 : Fin m → ℝ) 1) :
    sphereChar m b = sphereMk m (cubeOfBall m b) := rfl

/-- The basepoint of `S^m`, as a map from the point. -/
def ptIncl : C(PUnit.{1}, CubeSphere m) := ContinuousMap.const _ (sphereBase m)

theorem ptIncl_injective : Function.Injective (ptIncl m) := fun _ _ _ => rfl

theorem sphereChar_bd (b : closedBall (0 : Fin m → ℝ) 1) (hb : ‖(b : Fin m → ℝ)‖ = 1) :
    sphereChar m b ∈ range (ptIncl m) :=
  ⟨PUnit.unit, (sphereMk_boundary (cubeOfBall_mem_boundary m b hb)).symm⟩

omit [NeZero m] in
theorem sphereChar_inj (b b' : closedBall (0 : Fin m → ℝ) 1) (hb : ‖(b : Fin m → ℝ)‖ < 1)
    (_hb' : ‖(b' : Fin m → ℝ)‖ < 1) (h : sphereChar m b = sphereChar m b') : b = b' :=
  cubeOfBall_injective m (sphereMk_inj m (cubeOfBall_notMem_boundary m b hb) h)

theorem sphereChar_disj (b : closedBall (0 : Fin m → ℝ) 1) (hb : ‖(b : Fin m → ℝ)‖ < 1) :
    sphereChar m b ∉ range (ptIncl m) := by
  rintro ⟨_, h⟩
  exact sphereMk_ne_base m (cubeOfBall_notMem_boundary m b hb) h.symm

theorem sphereChar_cov (p : CubeSphere m) : p ∈ range (ptIncl m) ∨ p ∈ range (sphereChar m) := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep p
  refine Or.inr ⟨ballOfCube m y, ?_⟩
  rw [sphereChar_apply, cubeOfBall_ballOfCube]
  rfl

/-- The attachment of the top cell of `S^m` to its basepoint. -/
def sphereAttach : AttachCells.{0} (TopCat.RelativeCWComplex.basicCell m)
    (TopCat.ofHom (ptIncl m)) :=
  oneCellAttachCells (ptIncl m) (ptIncl_injective m) (sphereChar m) (sphereChar_bd m)
    (sphereChar_inj m) (sphereChar_disj m) (sphereChar_cov m)

/-- **The cubical sphere as a relative CW complex** relative to its basepoint, with one `m`-cell. -/
abbrev sphereCW : Topology.RelCWComplex (univ : Set (TopCat.of (CubeSphere m)))
    (range (TopCat.ofHom (ptIncl m))) :=
  (sphereAttach m).toRelativeCWComplex.toRelCWComplex

instance uniqueSphereCWCell : letI := sphereCW m; Unique (RelCWComplex.cell
    (univ : Set (TopCat.of (CubeSphere m))) m) :=
  letI := sphereCW m
  haveI : Unique (sphereAttach m).ι := inferInstanceAs (Unique PUnit.{1})
  (sphereAttach m).cellToRelCWComplexEquiv.unique

theorem sphereCW_map (i : letI := sphereCW m; RelCWComplex.cell
      (univ : Set (TopCat.of (CubeSphere m))) m) (x : closedBall (0 : Fin m → ℝ) 1) :
    letI := sphereCW m
    RelCWComplex.map m i x =
      sphereChar m ((CWCat.diskHomeo.{0} m).symm ((diskHomeomorphClosedBall m).symm x)) := by
  let := sphereCW m
  obtain ⟨j, rfl⟩ := (sphereAttach m).cellToRelCWComplexEquiv.symm.surjective i
  rw [(sphereAttach m).map_cellToRelCWComplexEquiv_symm]
  exact oneCellAttachCells_cell_apply _ _ _ _ _ _ _ _ _

end Model

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section ModelSkeleta

instance t2Space_ofCubeSphere (m : ℕ) [NeZero m] : T2Space (TopCat.of (CubeSphere m)) :=
  inferInstanceAs (T2Space (CubeSphere m))

theorem range_mk₁_map_from {X Y : TopCat.{0}} (f : X ⟶ Y) {b : Fin 2} (hb : b = 1)
    (g : b ⟶ Fin.last 1) : range ((ComposableArrows.mk₁ f).map g) = univ := by
  subst hb
  rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
  exact range_id

variable (m : ℕ) [NeZero m]

theorem sphereCW_skeletonLT_self :
    letI := sphereCW m
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m))) (m : ℕ∞) :
      Set (CubeSphere m)) = range (ptIncl m) :=
  (sphereAttach m).skeletonLT_toRelCWComplex le_rfl

theorem sphereCW_skeletonLT_succ :
    letI := sphereCW m
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m))) ((m + 1 : ℕ) : ℕ∞) :
      Set (CubeSphere m)) = univ := by
  let := sphereCW m
  rw [← TopCat.RelativeCWComplex.range_incl_app_eq_toRelCWComplex_skeletonLT,
    AttachCells.toRelativeCWComplex_incl_app]
  exact range_mk₁_map_from _ (TauCeti.attachStageIndex_of_lt (Nat.lt_succ_self m)) _

theorem base_mem_sphereCW_skeletonLT_self :
    letI := sphereCW m
    sphereBase m ∈ (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m))) (m : ℕ∞) :
      Set (CubeSphere m)) := by
  rw [sphereCW_skeletonLT_self]
  exact ⟨PUnit.unit, rfl⟩

theorem mem_sphereCW_skeletonLT_succ (x : CubeSphere m) :
    letI := sphereCW m
    x ∈ (RelCWComplex.skeletonLT (univ : Set (TopCat.of (CubeSphere m))) ((m + 1 : ℕ) : ℕ∞) :
      Set (CubeSphere m)) := by
  rw [sphereCW_skeletonLT_succ]
  trivial

end ModelSkeleta

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
