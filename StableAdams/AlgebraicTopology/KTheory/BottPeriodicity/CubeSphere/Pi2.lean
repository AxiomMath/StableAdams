module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Additive
public import StableAdams.Topology.Sphere.CubeQuotient.CP1
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.ReducedExternalProduct
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.K0
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₂(kuGeom) ≃+ ℤ` through the Hopf class

* **`redPullEquiv e`**: pullback along a homeomorphism `e : Y ≃ₜ X` of compact spaces is an isomorphism
  `K̃⁰(X) ≃+ K̃⁰(Y)` of the reduced (integral rank `0`) geometric classes (`kpullS_id'`, `kpullS_comp`,
  `rankKS_natural`);
* **`bottRed : ℤ ≃+ K̃⁰(ℂP¹)`**, `b ↦ b • bott` with `bott = [H] − 1` the reduced Hopf class (`reduced_eq_zsmul_bott`, `cp1Hom_injective`);
* **`kuPiTwoInt : π₂(kuGeom) ≃+ ℤ`**: `kuRedAddEquiv 0` (`π₂(kuGeom) ≃+ K̃⁰(I²/∂)`), the pullback along
  `StableAdams.CubeQuotientSphere.cubeGrassHomeomorph.symm : ℂP¹ ≃ₜ I²/∂`, and `bottRed.symm`.

The generator is specified as the pullback of `bott = [H] − 1` along this homeomorphism; no other
orientation convention is asserted.
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1 StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- A homeomorphism as a continuous map. -/
def homC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : Y ≃ₜ X) : C(Y, X) := ⟨e, e.continuous⟩

section Pull

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]

theorem kpullS_id' (x : KZeroS X) : kpullS (ContinuousMap.id X) x = x := by
  obtain ⟨a, b, rfl⟩ := KRing.exists_sub x
  rw [map_sub, kpullS_of, kpullS_of, vpull_id, vpull_id]

theorem kpullS_mem_redK (φ : C(Y, X)) {y : KZeroS X} (hy : y ∈ redK X) : kpullS φ y ∈ redK Y := by
  rw [AddMonoidHom.mem_ker] at hy ⊢
  funext t
  rw [rankKS_natural, hy]
  rfl

/-- **Pullback along a homeomorphism identifies reduced classes.** -/
def redPullEquiv (e : Y ≃ₜ X) : redK X ≃+ redK Y where
  toFun y := ⟨kpullS (homC e) y.1, kpullS_mem_redK _ y.2⟩
  invFun z := ⟨kpullS (homC e.symm) z.1, kpullS_mem_redK _ z.2⟩
  left_inv y := by
    apply Subtype.ext
    change kpullS (homC e.symm) (kpullS (homC e) y.1) = y.1
    rw [← StableAdams.ArithmeticFractureSquare.ClassicalAdams.kpullS_comp]
    have h : (homC e).comp (homC e.symm) = ContinuousMap.id X :=
      ContinuousMap.ext fun x => e.apply_symm_apply x
    rw [h, kpullS_id']
  right_inv z := by
    apply Subtype.ext
    change kpullS (homC e) (kpullS (homC e.symm) z.1) = z.1
    rw [← StableAdams.ArithmeticFractureSquare.ClassicalAdams.kpullS_comp]
    have h : (homC e.symm).comp (homC e) = ContinuousMap.id Y :=
      ContinuousMap.ext fun x => e.symm_apply_apply x
    rw [h, kpullS_id']
  map_add' a b := Subtype.ext (map_add (kpullS (homC e)) a.1 b.1)

theorem redPullEquiv_val (e : Y ≃ₜ X) (y : redK X) :
    (redPullEquiv e y : KZeroS Y) = kpullS (homC e) y.1 := rfl

end Pull

/-! ### The reduced classes of `ℂP¹` -/

theorem zsmul_bott_mem_redK (b : ℤ) : b • bott ∈ redK (Grass 1 2) := by
  rw [AddMonoidHom.mem_ker, map_zsmul, rankKS_bott, smul_zero]

theorem rank_pt_of_mem_redK {y : KZeroS (Grass 1 2)} (hy : y ∈ redK (Grass 1 2)) : rankKS y cp1Pt = 0 := by
  rw [AddMonoidHom.mem_ker] at hy
  rw [hy]
  rfl

/-- `b ↦ b • bott`. -/
def bottRedHom : ℤ →+ redK (Grass 1 2) where
  toFun b := ⟨b • bott, zsmul_bott_mem_redK b⟩
  map_zero' := Subtype.ext (zero_smul ℤ bott)
  map_add' a b := Subtype.ext (add_smul a b bott)

theorem bottRedHom_bijective : Function.Bijective bottRedHom := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · have h1 : a • bott = b • bott := congrArg Subtype.val h
    have h2 : cp1Hom (0, a) = cp1Hom (0, b) := by
      rw [cp1Hom_apply, cp1Hom_apply, zero_smul, zero_add, zero_add]
      exact h1
    exact (Prod.mk.inj (cp1Hom_injective h2)).2
  · obtain ⟨b, hb⟩ := reduced_eq_zsmul_bott y.1 (rank_pt_of_mem_redK y.2)
    exact ⟨b, Subtype.ext hb.symm⟩

/-- **`ℤ ≃+ K̃⁰(ℂP¹)`, `b ↦ b • bott`.** -/
def bottRed : ℤ ≃+ redK (Grass 1 2) := AddEquiv.ofBijective bottRedHom bottRedHom_bijective

theorem bottRed_val (b : ℤ) : (bottRed b : KZeroS (Grass 1 2)) = b • bott := rfl

/-! ### `π₂(kuGeom)` -/

/-- **`π₂(kuGeom) ≃+ ℤ`.** -/
def kuPiTwoInt : kuGeom.stableHomotopyGroup (((0 : ℕ) : ℤ) + 2) ≃+ ℤ :=
  (kuRedAddEquiv 0).trans ((redPullEquiv (X := CSph 2) StableAdams.CubeQuotientSphere.cubeGrassHomeomorph.symm).trans bottRed.symm)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
