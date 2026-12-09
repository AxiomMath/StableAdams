module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
public import StableAdams.Topology.CWComplex.Abstract.HighCellConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The one-step localization `T(X)` is an actual categorical attachment

`T(X)` (`SphereDegree.T`, the quotient of `X ⊔ ⊔_{(j,a)} B_j` by `j z ∼ a z`) is homeomorphic,
compatibly with the inclusion of `X`, to the attachment interface's quotient `CWCat.CatAttach` of
the family of relative CW pairs `ULift j : ULift A_j → ULift B_j` (`jRelCWU`) indexed by the cells
`(j, a)` of `T(X)`, along the maps `a ∘ down`. Hence every stage inclusion `X_r → X_{r+1}` is an
attachment step without relative cells of dimension `0` or `1` (`isHighCatAttachStep_stageIncl`).
-/

open CategoryTheory Topology Set
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalization

section OneStep

variable (S : Submonoid ℤ) {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- The source `ULift A_j` of the pair attached along the cell `c = (j, a)`. -/
abbrev cellA (c : CellIdx.{u} S x₀) : TopCat.{u} := TopCat.of (ULift.{u} (JIdx.A.{u} c.1))

/-- The target `ULift B_j` of the pair attached along the cell `c = (j, a)`. -/
abbrev cellB (c : CellIdx.{u} S x₀) : TopCat.{u} := TopCat.of (ULift.{u} (JIdx.Bj.{u} c.1))

/-- The relative inclusion `ULift j` of the cell `c = (j, a)`. -/
abbrev cellJ (c : CellIdx.{u} S x₀) : cellA.{u} S x₀ c ⟶ cellB.{u} S x₀ c :=
  jU.{u} (c.1.s : ℤ) c.1.n c.1.k

/-- The relative CW structure of the pair attached along `c`. -/
def cellCW (c : CellIdx.{u} S x₀) : TopCat.RelativeCWComplex.{u} (cellJ.{u} S x₀ c) :=
  jRelCWU.{u} (c.1.s : ℤ) c.1.n c.1.k

/-- The attaching map `a ∘ down : ULift A_j → X` of the cell `c = (j, a)`. -/
def cellAtt (c : CellIdx.{u} S x₀) : C(cellA.{u} S x₀ c, X) := c.2.1.comp (downC.{u} _)

/-- The attachment-interface model of `T(X)`. -/
abbrev TCat : Type u := CatAttach (isEmbedding_of_relCW (cellCW.{u} S x₀)) (cellAtt.{u} S x₀)

/-- `T(X) → CatAttach`. -/
def toCat : C(T.{u} S x₀, TCat.{u} S x₀) :=
  tDesc.{u} S x₀ (catInBase _ (cellAtt.{u} S x₀))
    (fun c => (catInCell _ (cellAtt.{u} S x₀) c).comp (upC.{u} _))
    (fun c z => catInCell_j (isEmbedding_of_relCW (cellCW.{u} S x₀)) (cellAtt.{u} S x₀) c
      (ULift.up z))

/-- `CatAttach → T(X)`. -/
def ofCat : C(TCat.{u} S x₀, T.{u} S x₀) :=
  catAttachDesc _ (cellAtt.{u} S x₀) (tIncl.{u} S x₀)
    (fun c => (tCell.{u} S x₀ c).comp (downC.{u} _))
    (fun c z => tCell_J.{u} S x₀ c z.down)

theorem ofCat_toCat : (ofCat.{u} S x₀).comp (toCat.{u} S x₀) = ContinuousMap.id _ :=
  t_ext.{u} S x₀ rfl fun _ => rfl

theorem toCat_ofCat : (toCat.{u} S x₀).comp (ofCat.{u} S x₀) = ContinuousMap.id _ :=
  catAttach_ext _ _ rfl fun _ => rfl

/-- **`T(X)` is the attachment-interface quotient**, compatibly with the inclusion of `X`. -/
def tHomeo : T.{u} S x₀ ≃ₜ TCat.{u} S x₀ where
  toFun := toCat.{u} S x₀
  invFun := ofCat.{u} S x₀
  left_inv p := DFunLike.congr_fun (ofCat_toCat.{u} S x₀) p
  right_inv q := DFunLike.congr_fun (toCat_ofCat.{u} S x₀) q
  continuous_toFun := (toCat.{u} S x₀).continuous
  continuous_invFun := (ofCat.{u} S x₀).continuous

theorem tHomeo_tIncl (x : X) :
    tHomeo.{u} S x₀ (tIncl.{u} S x₀ x) = catInBase _ (cellAtt.{u} S x₀) x := rfl

/-- The attached pairs have no relative cells of dimension `0` or `1`. -/
theorem cellCW_low (c : CellIdx.{u} S x₀) :
    IsEmpty (pairCells (cellCW.{u} S x₀) 0 c).ι ∧ IsEmpty (pairCells (cellCW.{u} S x₀) 1 c).ι :=
  jRelCWU_low.{u} (c.1.s : ℤ) c.1.n c.1.k c.1.two_le

/-- **`X → T(X)` is an attachment of relative CW pairs without cells of dimension `0`, `1`.** -/
theorem isHighCatAttachStep_tIncl : IsHighCatAttachStep (tIncl.{u} S x₀) :=
  ⟨CellIdx.{u} S x₀, cellA.{u} S x₀, cellB.{u} S x₀, cellJ.{u} S x₀, cellCW.{u} S x₀,
    cellAtt.{u} S x₀, tHomeo.{u} S x₀, cellCW_low.{u} S x₀, tHomeo_tIncl.{u} S x₀⟩

end OneStep

section Stages

variable (S : Submonoid ℤ) (X : PtSp.{u})

/-- **Every stage inclusion `X_r → X_{r+1}` is a high attachment step.** -/
theorem isHighCatAttachStep_stageIncl (r : ℕ) : IsHighCatAttachStep (stageIncl.{u} S X r) :=
  isHighCatAttachStep_tIncl.{u} S (stageSp.{u} S X r).base

theorem isCatAttachStep_stageIncl (r : ℕ) : IsCatAttachStep (stageIncl.{u} S X r) :=
  (isHighCatAttachStep_stageIncl.{u} S X r).isCatAttachStep

/-- The stage inclusions are closed embeddings. -/
theorem isClosedEmbedding_stageIncl (r : ℕ) : IsClosedEmbedding (stageIncl.{u} S X r) :=
  (isCatAttachStep_stageIncl.{u} S X r).props.1

/-- The maps `X_r → L_S X` are closed embeddings. -/
theorem isClosedEmbedding_lsStage (r : ℕ) : IsClosedEmbedding (lsStage.{u} S X r) :=
  isClosedEmbedding_stage _ (isClosedEmbedding_stageIncl.{u} S X) r

/-- **`η_X : X → L_S X` is a closed embedding.** -/
theorem isClosedEmbedding_eta : IsClosedEmbedding (eta.{u} S X) :=
  isClosedEmbedding_lsStage.{u} S X 0

end Stages

end StableAdams.ArithmeticFractureSquare.StrictLocalization
