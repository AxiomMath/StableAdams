module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Order.Interval.Set.IsoIoo

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval Topology

namespace StableAdams.CubeQuotientSphere

abbrev CubeInterior (n : ℕ) := ↥((Cube.boundary (Fin n))ᶜ)

theorem isClosed_cube_boundary (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have he : Cube.boundary (Fin n) =
      ⋃ i : Fin n, {x : I^(Fin n) | x i = 0} ∪ {x | x i = 1} := by
    ext x
    simp [Cube.boundary]
  rw [he]
  exact isClosed_iUnion_of_finite fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

def interiorToBounded (n : ℕ) (x : CubeInterior n) (i : Fin n) : Ioo (-1 : ℝ) 1 :=
  ⟨2 * (x.1 i : ℝ) - 1, by
    have h0 : x.1 i ≠ 0 := fun h ↦ x.2 ⟨i, Or.inl h⟩
    have h1 : x.1 i ≠ 1 := fun h ↦ x.2 ⟨i, Or.inr h⟩
    have hpos : 0 < (x.1 i : ℝ) :=
      lt_of_le_of_ne (x.1 i).2.1 (fun h ↦ h0 (Subtype.ext h.symm))
    have hlt : (x.1 i : ℝ) < 1 :=
      lt_of_le_of_ne (x.1 i).2.2 (fun h ↦ h1 (Subtype.ext h))
    constructor <;> linarith⟩

def boundedToInterior (n : ℕ) (y : Fin n → Ioo (-1 : ℝ) 1) : CubeInterior n :=
  ⟨fun i ↦ ⟨((y i : ℝ) + 1) / 2, by
      constructor <;> linarith [(y i).2.1, (y i).2.2]⟩, by
    rintro ⟨i, hi | hi⟩
    · have h := congrArg (fun x : I ↦ (x : ℝ)) hi
      dsimp at h
      linarith [(y i).2.1]
    · have h := congrArg (fun x : I ↦ (x : ℝ)) hi
      dsimp at h
      linarith [(y i).2.2]⟩

theorem boundedToInterior_toBounded (n : ℕ) (x : CubeInterior n) :
    boundedToInterior n (interiorToBounded n x) = x := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  dsimp [boundedToInterior, interiorToBounded]
  ring

theorem interiorToBounded_toInterior (n : ℕ) (y : Fin n → Ioo (-1 : ℝ) 1) :
    interiorToBounded n (boundedToInterior n y) = y := by
  funext i
  apply Subtype.ext
  dsimp [boundedToInterior, interiorToBounded]
  ring

theorem continuous_interiorToBounded (n : ℕ) : Continuous (interiorToBounded n) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_subtype_val.comp
    ((continuous_apply i).comp continuous_subtype_val))).sub continuous_const

theorem continuous_boundedToInterior (n : ℕ) : Continuous (boundedToInterior n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp (continuous_apply i)).add continuous_const).div_const _

def interiorBoundedHomeomorph (n : ℕ) : CubeInterior n ≃ₜ (Fin n → Ioo (-1 : ℝ) 1) where
  toFun := interiorToBounded n
  invFun := boundedToInterior n
  left_inv := boundedToInterior_toBounded n
  right_inv := interiorToBounded_toInterior n
  continuous_toFun := continuous_interiorToBounded n
  continuous_invFun := continuous_boundedToInterior n

def interiorRealHomeomorph (n : ℕ) : CubeInterior n ≃ₜ (Fin n → ℝ) :=
  (interiorBoundedHomeomorph n).trans
    (Homeomorph.piCongrRight fun _ ↦ (orderIsoIooNegOneOne ℝ).symm.toHomeomorph)

end StableAdams.CubeQuotientSphere
