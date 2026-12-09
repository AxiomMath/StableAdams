module

public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Realization
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.Basic
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The one-sided two-sided bar `B(X, G, *)` and its vertex calculus

For a continuous right action `α` of a CGWH monoid `G` on `X`, `bar α = B(X, G, *)` is the
internal nerve of the two-sided category of `α` and the trivial action on the point.
Its `n`-simplices are strings `(x; g₁, …, gₙ)` with vertices `x g₁ ⋯ gᵢ` (`vx`), the simplicial
operators act on vertices by precomposition, and for a free action a simplex is determined by its
vertices (`lev_ext`).

For a CGWH group `H`, `V_H = |B(H, H, *)|` has the extra degeneracy prepending the vertex `1`,
hence is contractible (`contractibleSpace_fiberBar`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification
open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

/-- The trivial left action of `G` on the point. -/
def trivLeft (G : Type u) [TopologicalSpace G] [Monoid G] : ContLeftAction G PUnit.{u + 1} where
  act _ y := y
  one_act _ := rfl
  mul_act _ _ _ := rfl
  cgY := inferInstance
  whY := fun _ f => (isCompact_range f.continuous).isClosed
  continuous_act := continuous_of_const fun _ _ => Subsingleton.elim _ _

section Bar

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]
  (α : ContRightAction X G)

/-- **The bar `B(X, G, *)`** as a simplicial CGWH space. -/
abbrev bar : SimplexCategoryᵒᵖ ⥤ TopCat.{u} := (α.twoSidedCat (trivLeft G)).internalNerve

/-- Its `n`-simplices. -/
abbrev BarLev (n : ℕ) : Type u := Lev (bar α) n

/-- A simplex as a composable string. -/
abbrev BarLev.str {n : ℕ} (F : BarLev α n) : (α.twoSidedCat (trivLeft G)).Level n := F

variable {α}

/-- The `i`-th vertex `x g₁ ⋯ gᵢ ∈ X` of a simplex. -/
def vx {n : ℕ} (F : BarLev α n) (i : Fin (n + 1)) : X := (show X × PUnit from F.str.obj i).1

/-- The labels `(g₁, …, gₙ)` of a simplex. -/
def barLabels {n : ℕ} (F : BarLev α n) : Fin n → G := (α.ofLevel₂ (trivLeft G) F.str).2.1

variable (α) in
/-- The simplex `(x; g₁, …, gₙ)`. -/
def mkLev {n : ℕ} (x : X) (g : Fin n → G) : BarLev α n := α.toLevel₂ (trivLeft G) (x, g, PUnit.unit)

theorem vx_mkLev {n : ℕ} (x : X) (g : Fin n → G) (i : Fin (n + 1)) :
    vx (mkLev α x g) i = α.act x (ContRightAction.pprod g i) := rfl

theorem vx_op' {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (F : BarLev α n) (i : Fin (m + 1)) :
    vx (op' (bar α) θ F) i = vx F (θ.toOrderHom i) := rfl

theorem mkLev_vx_labels {n : ℕ} (F : BarLev α n) : mkLev α (vx F 0) (barLabels F) = F := by
  exact α.toLevel₂_ofLevel₂ (trivLeft G) F.str

/-- The vertex formula `vxᵢ = vx₀ · g₁ ⋯ gᵢ`. -/
theorem vx_eq {n : ℕ} (F : BarLev α n) (i : Fin (n + 1)) :
    vx F i = α.act (vx F 0) (ContRightAction.pprod (barLabels F) i) :=
  (α.tvertex_ofLevel₂_fst (trivLeft G) F.str i).symm

/-- Consecutive vertices differ by the label. -/
theorem act_vx_labels {n : ℕ} (F : BarLev α n) (i : Fin n) :
    α.act (vx F i.castSucc) (barLabels F i) = vx F i.succ := by
  rw [vx_eq F i.succ, ContRightAction.pprod_succ, α.act_mul, ← vx_eq]

/-- **Simplices of the bar of a free action are determined by their vertices.** -/
theorem lev_ext (hfree : ∀ (x : X) (g g' : G), α.act x g = α.act x g' → g = g') {n : ℕ}
    {F F' : BarLev α n} (h : ∀ i, vx F i = vx F' i) : F = F' := by
  rw [← mkLev_vx_labels F, ← mkLev_vx_labels F', h 0]
  congr 1
  funext i
  refine hfree (vx F i.castSucc) _ _ ?_
  rw [act_vx_labels, h, h, act_vx_labels]

/-! ### Continuity -/

theorem continuous_vx {n : ℕ} (i : Fin (n + 1)) : Continuous fun F : BarLev α n => vx F i :=
  continuous_fst.comp (continuous_kspace_val.comp
    (ContArrowCat.continuous_obj (A := α.twoSidedCat (trivLeft G)) (n := n) i))

theorem continuous_labels {n : ℕ} : Continuous fun F : BarLev α n => barLabels F :=
  continuous_fst.comp (continuous_snd.comp (continuous_kspace_val.comp (α.continuous_ofLevel₂ _)))

theorem continuous_mkLev {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {n : ℕ} {x : T → X} {g : T → Fin n → G} (hx : Continuous x) (hg : Continuous g) :
    Continuous fun t => (mkLev α (x t) (g t) : BarLev α n) := by
  have hk : Continuous fun t => (show KSpace (X × (Fin n → G) × PUnit.{u + 1}) from
      (x t, g t, PUnit.unit)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (X × (Fin n → G) × PUnit.{u + 1}) _).1
      (hx.prodMk (hg.prodMk continuous_const))
  exact (α.continuous_toLevel₂ (trivLeft G)).comp hk

instance (n : ℕ) : UCompactlyGeneratedSpace.{u} (Lev (bar α) n) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{u} ((α.twoSidedCat (trivLeft G)).Level n))

instance (n : ℕ) : IsGeneratedBy CompactTest.tests.{u} (Lev (bar α) n) :=
  CompactTest.isGeneratedBy_of_uCompactlyGeneratedSpace _

end Bar

/-! ### The fiber `V_H = |B(H, H, *)|` -/

section Fiber

/-- Right multiplication of a CGWH monoid on itself. -/
def rightMul (H : Type u) [TopologicalSpace H] [Monoid H] (cg : UCompactlyGeneratedSpace.{u} H)
    (wh : IsWeakHausdorff H) (hmul : KContinuous₂ fun g h : H => g * h) : ContRightAction H H where
  act x g := x * g
  act_one := mul_one
  act_mul x g h := (mul_assoc x g h).symm
  cgX := cg
  cgG := cg
  whX := wh
  whG := wh
  continuous_mul := hmul
  continuous_act := hmul

theorem pprod_cons {G : Type u} [Monoid G] {n : ℕ} (a : G) (g : Fin n → G) (j : Fin (n + 1)) :
    ContRightAction.pprod (Fin.cons a g : Fin (n + 1) → G) j.succ =
      a * ContRightAction.pprod g j := by
  simp only [ContRightAction.pprod, Fin.val_succ, List.ofFn_succ, List.prod_cons]
  congr 1

variable {H : Type u} [TopologicalSpace H] [Group H] {cg : UCompactlyGeneratedSpace.{u} H}
  {wh : IsWeakHausdorff H} {hmul : KContinuous₂ fun g h : H => g * h}

/-- The extra degeneracy `(h₀; h₁, …, hₙ) ↦ (1; h₀, h₁, …, hₙ)`, prepending the vertex `1`. -/
def extraDeg (n : ℕ) (F : BarLev (rightMul H cg wh hmul) n) : BarLev (rightMul H cg wh hmul) (n + 1) :=
  mkLev _ 1 (Fin.cons (vx F 0) (barLabels F))

theorem vx_extraDeg_zero {n : ℕ} (F : BarLev (rightMul H cg wh hmul) n) : vx (extraDeg n F) 0 = 1 := by
  rw [extraDeg, vx_mkLev, ContRightAction.pprod_zero]
  exact mul_one 1

theorem vx_extraDeg_succ {n : ℕ} (F : BarLev (rightMul H cg wh hmul) n) (j : Fin (n + 1)) :
    vx (extraDeg n F) j.succ = vx F j := by
  rw [extraDeg, vx_mkLev, pprod_cons, vx_eq F j]
  exact one_mul _

theorem rightMul_free : ∀ (x g g' : H), (rightMul H cg wh hmul).act x g =
    (rightMul H cg wh hmul).act x g' → g = g' :=
  fun _ _ _ h => mul_left_cancel h

/-- **`V_H = |B(H, H, *)|` is contractible.** -/
theorem contractibleSpace_fiberBar : ContractibleSpace (Real (bar (rightMul H cg wh hmul))) := by
  refine Real.contractibleSpace_of_extraDeg extraDeg (fun n => ?_) (fun θ F => ?_) (fun n F => ?_)
    (mkLev _ 1 Fin.elim0) (fun n F => ?_)
  · refine continuous_mkLev continuous_const (continuous_pi fun j => ?_)
    induction j using Fin.cases with
    | zero => exact continuous_vx 0
    | succ j => exact (continuous_apply j).comp continuous_labels
  · refine lev_ext rightMul_free fun i => ?_
    rw [vx_op']
    induction i using Fin.cases with
    | zero => rw [vx_extraDeg_zero, shift_zero, vx_extraDeg_zero]
    | succ j => rw [vx_extraDeg_succ, shift_succ, vx_extraDeg_succ, vx_op']
  · refine lev_ext rightMul_free fun i => ?_
    rw [vx_op']
    exact vx_extraDeg_succ F i
  · refine lev_ext rightMul_free fun i => ?_
    rw [vx_op', Fin.fin_one_eq_zero i]
    exact (vx_extraDeg_zero F).trans (mul_one 1).symm

/-- `V_H` is nonempty. -/
theorem nonempty_fiberBar : Nonempty (Real (bar (rightMul H cg wh hmul))) :=
  ⟨Real.ι 0 (mkLev _ 1 Fin.elim0) Simp.pt⟩

end Fiber

end StableAdams.ArithmeticFractureSquare.Bar
