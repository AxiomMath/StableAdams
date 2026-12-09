module

public import StableAdams.Topology.Grassmannian.FrameBundle
public import Mathlib.Topology.FiberBundle.Trivialization
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.Cube.SimplexCube
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `q : F(n,N) → G(n,N)` is a Serre fibration; lifting cubes and simplices

* `trivM V₀ : Bundle.Trivialization (UG (Fin n)) qC`: the principal chart of `StableAdams/Topology/Grassmannian/FrameBundle.lean` as a Mathlib
  trivialization over `chart V₀` (`trivM_apply`, `trivM_baseSet`);
* `isSerreFibration_q`: `q` is a Serre fibration (cube test), by
  `StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_of_locallyTrivial`;
* `exists_lift_cube`: every continuous `Iᵐ → G(n,N)` lifts through `q` (start at the origin with a frame over
  its value, lift the radial contraction);
* `exists_lift_simplex`: every continuous `Δᵖ → G(n,N)` lifts through `q`, transporting along the
  homeomorphism `StableAdams.GammaSpaceHomotopyTheory.SimplexCube.exists_simplexCubeHomeo`.
-/

noncomputable section

open Matrix Set
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-- `q` as a bundled continuous map. -/
def qC (n N : ℕ) : C(Frame n N, Grass n N) := ⟨q, continuous_q⟩

theorem qC_apply (V : Frame n N) : qC n N V = q V := rfl

variable (V₀ : Frame n N)

open Classical in
/-- The total fibre coordinate of the chart (`1` off the chart). -/
def tCoord (V : Frame n N) : UG (Fin n) :=
  if h : q V ∈ chart V₀ then transition (sec V₀ ⟨q V, h⟩) V (q_sec V₀ _) else 1

open Classical in
/-- The total inverse of the chart (`V₀` off the chart). -/
def tInv (p : Grass n N × UG (Fin n)) : Frame n N :=
  if h : p.1 ∈ chart V₀ then act (sec V₀ ⟨p.1, h⟩) p.2 else V₀

theorem tCoord_of_mem (V : Over V₀) : tCoord V₀ V.1 = (triv V₀ V).2 := by
  simp only [tCoord, V.2, ↓reduceDIte]; rfl

theorem tInv_of_mem (p : Grass n N × UG (Fin n)) (h : p.1 ∈ chart V₀) :
    tInv V₀ p = act (sec V₀ ⟨p.1, h⟩) p.2 := by
  simp only [tInv, h, ↓reduceDIte]

theorem q_tInv (p : Grass n N × UG (Fin n)) (h : p.1 ∈ chart V₀) : q (tInv V₀ p) = p.1 := by
  rw [tInv_of_mem V₀ p h, q_act, q_sec]

theorem tCoord_tInv (p : Grass n N × UG (Fin n)) (h : p.1 ∈ chart V₀) : tCoord V₀ (tInv V₀ p) = p.2 := by
  have hm : q (tInv V₀ p) ∈ chart V₀ := by rw [q_tInv V₀ p h]; exact h
  have h1 : (⟨q (tInv V₀ p), hm⟩ : Chart V₀) = ⟨p.1, h⟩ := Subtype.ext (q_tInv V₀ p h)
  have e1 : tCoord V₀ (tInv V₀ p) = transition (sec V₀ ⟨q (tInv V₀ p), hm⟩) (tInv V₀ p) (q_sec V₀ _) := by
    simp only [tCoord, hm, ↓reduceDIte]
  rw [e1]
  apply Subtype.ext
  have e2 : ((transition (sec V₀ ⟨q (tInv V₀ p), hm⟩) (tInv V₀ p) (q_sec V₀ _) : UG (Fin n)) :
      Matrix (Fin n) (Fin n) ℂ) = (sec V₀ ⟨q (tInv V₀ p), hm⟩).1ᴴ * (tInv V₀ p).1 := rfl
  rw [e2, sec_congr V₀ h1, tInv_of_mem V₀ p h, act_coe, ← Matrix.mul_assoc,
    show (sec V₀ ⟨p.1, h⟩).1ᴴ * (sec V₀ ⟨p.1, h⟩).1 = 1 from (sec V₀ ⟨p.1, h⟩).2, Matrix.one_mul]

theorem tInv_tCoord (V : Frame n N) (hV : q V ∈ chart V₀) : tInv V₀ (q V, tCoord V₀ V) = V := by
  rw [tInv_of_mem V₀ (q V, tCoord V₀ V) hV]
  have e1 : tCoord V₀ V = transition (sec V₀ ⟨q V, hV⟩) V (q_sec V₀ _) := by
    simp only [tCoord, hV, ↓reduceDIte]
  rw [e1]
  exact act_transition (sec V₀ ⟨q V, hV⟩) V (q_sec V₀ _)

theorem continuous_restrict_toFun :
    Continuous fun V : Over V₀ => (q V.1, tCoord V₀ V.1) := by
  have : (fun V : Over V₀ => (q V.1, tCoord V₀ V.1)) =
      fun V : Over V₀ => (((triv V₀ V).1 : Grass n N), (triv V₀ V).2) := by
    funext V; rw [tCoord_of_mem V₀ V]; rfl
  rw [this]
  exact ((continuous_subtype_val.comp (continuous_fst.comp (triv V₀).continuous)).prodMk
    (continuous_snd.comp (triv V₀).continuous))

theorem continuous_restrict_invFun :
    Continuous fun p : ↥(chart V₀ ×ˢ (univ : Set (UG (Fin n)))) => tInv V₀ p.1 := by
  have : (fun p : ↥(chart V₀ ×ˢ (univ : Set (UG (Fin n)))) => tInv V₀ p.1) =
      fun p => act (sec V₀ ⟨p.1.1, p.2.1⟩) p.1.2 := by
    funext p; exact tInv_of_mem V₀ p.1 p.2.1
  rw [this]
  exact continuous_act.comp (((continuous_sec V₀).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk (continuous_snd.comp continuous_subtype_val))

/-- **The principal chart as a Mathlib trivialization.** -/
def trivM : Bundle.Trivialization (UG (Fin n)) (qC n N) where
  toFun V := (q V, tCoord V₀ V)
  invFun := tInv V₀
  source := q ⁻¹' chart V₀
  target := chart V₀ ×ˢ univ
  map_source' V hV := ⟨hV, mem_univ _⟩
  map_target' p hp := by
    show q (tInv V₀ p) ∈ chart V₀
    rw [q_tInv V₀ p hp.1]; exact hp.1
  left_inv' V hV := tInv_tCoord V₀ V hV
  right_inv' p hp := Prod.ext (q_tInv V₀ p hp.1) (tCoord_tInv V₀ p hp.1)
  open_source := (isOpen_chart V₀).preimage continuous_q
  open_target := (isOpen_chart V₀).prod isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_restrict_toFun V₀
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_restrict_invFun V₀
  baseSet := chart V₀
  open_baseSet := isOpen_chart V₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem trivM_apply (V : Frame n N) : trivM V₀ V = (q V, tCoord V₀ V) := rfl

theorem trivM_baseSet : (trivM V₀).baseSet = chart V₀ := rfl

/-- **`q` is a Serre fibration.** -/
theorem isSerreFibration_q : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (qC n N) :=
  StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_of_locallyTrivial (F := UG (Fin n)) fun P => by
    obtain ⟨V₀, hV₀, -, hP, -⟩ := locallyTrivial P
    exact ⟨trivM V₀, hP⟩

/-! ### Lifting from cubes and simplices -/

/-- The radial contraction `(x, t) ↦ t x` of the cube. -/
def radial (m : ℕ) : C(StableAdams.ArithmeticFractureSquare.Serre.Cube m × I, StableAdams.ArithmeticFractureSquare.Serre.Cube m) :=
  ⟨fun p i => ⟨(p.2 : ℝ) * (p.1 i : ℝ), unitInterval.mul_mem p.2.2 (p.1 i).2⟩, continuous_pi fun i =>
    ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))).subtype_mk _⟩

theorem radial_zero (m : ℕ) (x : StableAdams.ArithmeticFractureSquare.Serre.Cube m) : radial m (x, 0) = fun _ => 0 := by
  funext i; exact Subtype.ext (zero_mul _)

theorem radial_one (m : ℕ) (x : StableAdams.ArithmeticFractureSquare.Serre.Cube m) : radial m (x, 1) = x := by
  funext i; exact Subtype.ext (one_mul _)

/-- **Every continuous map from a cube to `G(n,N)` lifts through `q`.** -/
theorem exists_lift_cube {m : ℕ} (f : C(StableAdams.ArithmeticFractureSquare.Serre.Cube m, Grass n N)) :
    ∃ L : C(StableAdams.ArithmeticFractureSquare.Serre.Cube m, Frame n N), (qC n N).comp L = f := by
  obtain ⟨V₀, hV₀⟩ := q_surjective (f fun _ => 0)
  obtain ⟨L, -, hL⟩ := isSerreFibration_q m (ContinuousMap.const _ V₀) (f.comp (radial m))
    fun x => by
      change f (radial m (x, 0)) = q V₀
      rw [radial_zero, hV₀]
  refine ⟨L.comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩, ContinuousMap.ext fun x => ?_⟩
  have := congrArg (fun g => g (x, 1)) hL
  change q (L (x, 1)) = f x
  have h2 : (f.comp (radial m)) (x, 1) = f x := by
    change f (radial m (x, 1)) = f x
    rw [radial_one]
  exact this.trans h2

/-- **Every continuous map from a topological simplex to `G(n,N)` lifts through `q`.** -/
theorem exists_lift_simplex {p : ℕ} (f : C(stdSimplex ℝ (Fin (p + 1)), Grass n N)) :
    ∃ L : C(stdSimplex ℝ (Fin (p + 1)), Frame n N), (qC n N).comp L = f := by
  obtain ⟨h, -⟩ := StableAdams.GammaSpaceHomotopyTheory.SimplexCube.exists_simplexCubeHomeo (n := p)
  obtain ⟨L, hL⟩ := exists_lift_cube (f.comp (h.symm : C(StableAdams.ArithmeticFractureSquare.Serre.Cube p, stdSimplex ℝ (Fin (p + 1)))))
  refine ⟨L.comp (h : C(stdSimplex ℝ (Fin (p + 1)), StableAdams.ArithmeticFractureSquare.Serre.Cube p)), ContinuousMap.ext fun x => ?_⟩
  have := congrArg (fun g => g (h x)) hL
  simpa using this

end StableAdams.ConnectiveComplexKTheory.KGeom
