module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.BlockSum
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.CompactifiedRepresentation
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block smash of compactified representations

The monoidal structure of the general-linear and normalizer Gamma-spaces on objects is the smash
`𝕊^i × 𝕊^j ⟶ 𝕊^{i+j}`; on `CS = OnePoint (ℂ^·)` it is `(x, y) ↦ (x, y)` on finite points and `∞`
otherwise (`csSmash`, continuous by `continuous_onePointProd`).  It is equivariant along the block
sum `GL_i × GL_j ⟶ GL_{i+j}` (`csSmash_act`).
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction OnePoint Matrix Filter Topology

namespace StableAdams.ConnectiveComplexKTheory

/-! ### The smash of one-point compactifications -/

section OnePointProd

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- `OnePoint X × OnePoint Y ⟶ OnePoint (X × Y)`, collapsing the two axes at infinity. -/
def onePointProd (p : OnePoint X × OnePoint Y) : OnePoint (X × Y) :=
  Option.elim p.1 ∞ fun x => Option.elim p.2 ∞ fun y => ((x, y) : X × Y)

@[simp] theorem onePointProd_coe (x : X) (y : Y) :
    onePointProd ((x : OnePoint X), (y : OnePoint Y)) = ((x, y) : X × Y) := rfl

@[simp] theorem onePointProd_infty_left (b : OnePoint Y) :
    onePointProd ((∞ : OnePoint X), b) = ∞ := rfl

@[simp] theorem onePointProd_infty_right (a : OnePoint X) :
    onePointProd (a, (∞ : OnePoint Y)) = ∞ := by
  induction a using OnePoint.rec <;> rfl

variable [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]

theorem onePointProd_mem_of_fst {s : Set (X × Y)} {q : OnePoint X × OnePoint Y}
    (hq : q.1 ∉ ((↑) : X → OnePoint X) '' (Prod.fst '' s)) :
    onePointProd q ∈ ((↑) : X × Y → OnePoint (X × Y)) '' sᶜ ∪ {∞} := by
  obtain ⟨a, b⟩ := q
  induction a using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe x =>
    induction b using OnePoint.rec with
    | infty => exact Or.inr (onePointProd_infty_right _)
    | coe y =>
      refine Or.inl ⟨(x, y), fun hs => hq ⟨x, ⟨(x, y), hs, rfl⟩, rfl⟩, rfl⟩

theorem onePointProd_mem_of_snd {s : Set (X × Y)} {q : OnePoint X × OnePoint Y}
    (hq : q.2 ∉ ((↑) : Y → OnePoint Y) '' (Prod.snd '' s)) :
    onePointProd q ∈ ((↑) : X × Y → OnePoint (X × Y)) '' sᶜ ∪ {∞} := by
  obtain ⟨a, b⟩ := q
  induction a using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe x =>
    induction b using OnePoint.rec with
    | infty => exact Or.inr (onePointProd_infty_right _)
    | coe y =>
      refine Or.inl ⟨(x, y), fun hs => hq ⟨y, ⟨(x, y), hs, rfl⟩, rfl⟩, rfl⟩

theorem infty_not_mem_image {Z : Type} [TopologicalSpace Z] (K : Set Z) :
    (∞ : OnePoint Z) ∉ ((↑) : Z → OnePoint Z) '' K :=
  fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem tendsto_onePointProd_infty {p : OnePoint X × OnePoint Y} (hp : onePointProd p = ∞) :
    Tendsto onePointProd (𝓝 p) (𝓝 (∞ : OnePoint (X × Y))) := by
  refine OnePoint.le_nhds_infty.2 fun s _ hc => ?_
  rw [Filter.mem_map]
  obtain ⟨a, b⟩ := p
  induction a using OnePoint.rec with
  | infty =>
    have hK : IsClosed (((↑) : X → OnePoint X) '' (Prod.fst '' s)) :=
      ((hc.image continuous_fst).image OnePoint.continuous_coe).isClosed
    have hU : {q : OnePoint X × OnePoint Y | q.1 ∉ ((↑) : X → OnePoint X) '' (Prod.fst '' s)} ∈
        𝓝 ((∞ : OnePoint X), b) :=
      (hK.isOpen_compl.preimage continuous_fst).mem_nhds (infty_not_mem_image _)
    exact Filter.mem_of_superset hU fun q hq => onePointProd_mem_of_fst hq
  | coe x =>
    induction b using OnePoint.rec with
    | infty =>
      have hK : IsClosed (((↑) : Y → OnePoint Y) '' (Prod.snd '' s)) :=
        ((hc.image continuous_snd).image OnePoint.continuous_coe).isClosed
      have hU : {q : OnePoint X × OnePoint Y | q.2 ∉ ((↑) : Y → OnePoint Y) '' (Prod.snd '' s)} ∈
          𝓝 ((x : OnePoint X), (∞ : OnePoint Y)) :=
        (hK.isOpen_compl.preimage continuous_snd).mem_nhds (infty_not_mem_image _)
      exact Filter.mem_of_superset hU fun q hq => onePointProd_mem_of_snd hq
    | coe y => exact absurd hp (OnePoint.coe_ne_infty _)

/-- **The collapse map is continuous.** -/
theorem continuous_onePointProd : Continuous (onePointProd (X := X) (Y := Y)) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨a, b⟩ := p
  induction a using OnePoint.rec with
  | infty => exact tendsto_onePointProd_infty rfl
  | coe x =>
    induction b using OnePoint.rec with
    | infty => exact tendsto_onePointProd_infty (onePointProd_infty_right _)
    | coe y =>
      have he := (OnePoint.isOpenEmbedding_coe (X := X)).prodMap
        (OnePoint.isOpenEmbedding_coe (X := Y))
      change Tendsto onePointProd (𝓝 ((x : OnePoint X), (y : OnePoint Y))) _
      rw [show ((x : OnePoint X), (y : OnePoint Y)) = Prod.map (↑) (↑) (x, y) from rfl,
        ← he.map_nhds_eq, Filter.tendsto_map'_iff]
      exact OnePoint.continuous_coe.continuousAt

end OnePointProd

/-! ### The block smash -/

section Smash

variable (i j : ℕ)

/-- `(ℂ^i)⁺ × (ℂ^j)⁺ ⟶ (ℂ^{i+j})⁺`. -/
def csSmash (p : CS (Fin i) × CS (Fin j)) : CS (Fin (i + j)) :=
  OnePoint.map (Fin.appendHomeomorph (X := ℂ) i j) (onePointProd p)

theorem continuous_csSmash : Continuous (csSmash i j) :=
  ((Fin.appendHomeomorph (X := ℂ) i j).onePointCongr.continuous).comp continuous_onePointProd

@[simp] theorem csSmash_coe (x : Fin i → ℂ) (y : Fin j → ℂ) :
    csSmash i j ((x : CS (Fin i)), (y : CS (Fin j))) = ((Fin.append x y : Fin (i + j) → ℂ) : CS _) :=
  rfl

theorem csSmash_infty_left (b : CS (Fin j)) : csSmash i j (∞, b) = ∞ := rfl

theorem csSmash_infty_right (a : CS (Fin i)) : csSmash i j (a, ∞) = ∞ := by
  simp [csSmash]

/-- The block sum acts blockwise on appended vectors. -/
theorem blockSum_mulVec_append (p : Mat i) (q : Mat j) (x : Fin i → ℂ) (y : Fin j → ℂ) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum p q *ᵥ Fin.append x y =
      Fin.append (p *ᵥ x) (q *ᵥ y) := by
  funext k
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · simp [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_def]
  · simp [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_def]

/-- **Equivariance of the block smash** along the block sum. -/
theorem csSmash_act (a : MatrixUnits i) (b : MatrixUnits j) (p : CS (Fin i) × CS (Fin j)) :
    csSmash i j (compactAct a⁻¹ p.1, compactAct b⁻¹ p.2) =
      compactAct (blockUnits i j (a, b))⁻¹ (csSmash i j p) := by
  obtain ⟨x, y⟩ := p
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      rw [csSmash_infty_right]
      change csSmash i j (_, ∞) = _
      rw [csSmash_infty_right]
      rfl
    | coe y =>
      rw [compactAct_coe, compactAct_coe, csSmash_coe, csSmash_coe, compactAct_coe]
      congr 1
      exact (blockSum_mulVec_append i j _ _ x y).symm

end Smash

end StableAdams.ConnectiveComplexKTheory
