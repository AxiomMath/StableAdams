module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.Cellular.CharacteristicMap
import all TauCeti.AlgebraicTopology.Cellular.Coproduct
import all TauCeti.AlgebraicTopology.Disk
import all TauCeti.AlgebraicTopology.Singular.DiskSphere
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The characteristic maps of the two cells of `j_{s,n,k}`

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`.

* `twoStepRelCW_cells_ι_d`, `twoStepRelCW_cells_ι_succ`: in the generic two-step relative CW
  complex `twoStepRelCW`, the inclusion of a cell attached at stage `d` is the cell of the first
  attachment followed by `f₂`, and that of a cell attached at stage `d + 1` is the cell of the
  second attachment;
* `jCW_map₁`, `jCW_map₂`: the classical characteristic maps of the relative CW structure `jCW` of
  `j_{s,n,k}` are `χ₁` and `χ₂` read through the radial identifications
  `CWCat.diskHomeo` and `TauCeti.diskHomeomorphClosedBall`;
* `jCW_skeletonLT₁`, `jCW_skeletonLT₂`: the skeleta below the two cell degrees are
  `range j` and `S₁ = range j ∪ range χ₁`.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Set Metric TauCeti

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Cell inclusions of a two-step relative CW complex -/

section TwoStep

variable {C : Type v} [Category.{u} C] {X₀ X₁ X₂ : C} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂)

theorem mk₂ArrowIso₁_hom_right_comp {a b : Fin 3} (hab : a ≤ b) (ha : a = 0) (hb : b = 1)
    (hb' : b ⟶ Fin.last 2) :
    (mk₂ArrowIso₁ f₁ f₂ hab ha hb).hom.right ≫ (ComposableArrows.mk₂ f₁ f₂).map hb' = f₂ := by
  subst ha hb
  exact (Category.id_comp _).trans rfl

theorem mk₂ArrowIso₂_hom_right_comp {a b : Fin 3} (hab : a ≤ b) (ha : a = 1) (hb : b = 2)
    (hb' : b ⟶ Fin.last 2) :
    (mk₂ArrowIso₂ f₁ f₂ hab ha hb).hom.right ≫ (ComposableArrows.mk₂ f₁ f₂).map hb' = 𝟙 X₂ := by
  subst ha hb
  rw [Subsingleton.elim hb' (𝟙 _), CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans rfl

end TwoStep

section TwoStepCW

variable {X₀ X₁ X₂ : TopCat.{u}} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f : X₀ ⟶ X₂} (d : ℕ)
  (hf : f₁ ≫ f₂ = f)
  (c₁ : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell d) f₁)
  (c₂ : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell (d + 1)) f₂)

theorem twoStepRelCW_incl_app (k : ℕ) :
    (twoStepRelCW d hf c₁ c₂).incl.app k =
      (ComposableArrows.mk₂ f₁ f₂).map ((Fin.isTerminalLast 2).from (twoStageIndex d k)) :=
  rfl

/-- The inclusion of a cell attached at stage `d` is the cell of the first attachment followed by
`f₂`. -/
theorem twoStepRelCW_cells_ι_d (k : ((twoStepRelCW d hf c₁ c₂).attachCells d (not_isMax d)).ι) :
    (⟨d, not_isMax d, k⟩ : (twoStepRelCW d hf c₁ c₂).Cells).ι =
      c₁.cell (twoStepRelCWCellsEquiv₁ d hf c₁ c₂ k) ≫ f₂ := by
  have key (a : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell d)
      ((twoStageFunctor f₁ f₂ d).map (homOfLE (Order.le_succ d))))
      (h : a = c₁.ofArrowIso (twoStageArrowIso₁ f₁ f₂ d)) (k : a.ι) :
      a.cell k ≫ (ComposableArrows.mk₂ f₁ f₂).map
          ((Fin.isTerminalLast 2).from (twoStageIndex d (d + 1))) =
        c₁.cell (cast (congrArg AttachCells.ι h) k :
          (c₁.ofArrowIso (twoStageArrowIso₁ f₁ f₂ d)).ι) ≫ f₂ := by
    subst h
    have hk : (c₁.ofArrowIso (twoStageArrowIso₁ f₁ f₂ d)).cell k =
        c₁.cell k ≫ Arrow.rightFunc.map (twoStageArrowIso₁ f₁ f₂ d).hom :=
      (Category.assoc _ _ _).symm
    rw [hk]
    erw [Category.assoc, mk₂ArrowIso₁_hom_right_comp]
    rfl
  exact key _ (twoStepRelCW_attachCells_d d hf c₁ c₂) k

/-- The inclusion of a cell attached at stage `d + 1` is the cell of the second attachment. -/
theorem twoStepRelCW_cells_ι_succ
    (k : ((twoStepRelCW d hf c₁ c₂).attachCells (d + 1) (not_isMax (d + 1))).ι) :
    (⟨d + 1, not_isMax (d + 1), k⟩ : (twoStepRelCW d hf c₁ c₂).Cells).ι =
      c₂.cell (twoStepRelCWCellsEquiv₂ d hf c₁ c₂ k) := by
  have key (a : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell (d + 1))
      ((twoStageFunctor f₁ f₂ d).map (homOfLE (Order.le_succ (d + 1)))))
      (h : a = c₂.ofArrowIso (twoStageArrowIso₂ f₁ f₂ d)) (k : a.ι) :
      a.cell k ≫ (ComposableArrows.mk₂ f₁ f₂).map
          ((Fin.isTerminalLast 2).from (twoStageIndex d (d + 1 + 1))) =
        c₂.cell (cast (congrArg AttachCells.ι h) k :
          (c₂.ofArrowIso (twoStageArrowIso₂ f₁ f₂ d)).ι) := by
    subst h
    have hk : (c₂.ofArrowIso (twoStageArrowIso₂ f₁ f₂ d)).cell k =
        c₂.cell k ≫ Arrow.rightFunc.map (twoStageArrowIso₂ f₁ f₂ d).hom :=
      (Category.assoc _ _ _).symm
    rw [hk]
    erw [Category.assoc, mk₂ArrowIso₂_hom_right_comp]
    exact Category.comp_id _
  exact key _ (twoStepRelCW_attachCells_succ d hf c₁ c₂) k

end TwoStepCW

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### The characteristic maps of `jCW` -/

section JMaps

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

theorem jCW_map₁ (i : letI := jCW.{u} s n k; RelCWComplex.cell
      (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k))
    (x : closedBall (0 : Fin (n + k) → ℝ) 1) :
    letI := jCW.{u} s n k
    RelCWComplex.map (n + k) i x =
      χ₁.{u} s n k ((CWCat.diskHomeo.{0} (n + k)).symm
        ((diskHomeomorphClosedBall (n + k)).symm x)) := by
  let := jCW.{u} s n k
  rw [TopCat.RelativeCWComplex.toRelCWComplex_map_apply]
  erw [twoStepRelCW_cells_ι_d, ConcreteCategory.comp_apply]
  exact congrArg Subtype.val (oneCellAttachCells_cell_apply _ _ _ _ _ _ _ _ _)

theorem jCW_map₂ (i : letI := jCW.{u} s n k; RelCWComplex.cell
      (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k + 1))
    (x : closedBall (0 : Fin (n + k + 1) → ℝ) 1) :
    letI := jCW.{u} s n k
    RelCWComplex.map (n + k + 1) i x =
      χ₂.{u} s n k ((CWCat.diskHomeo.{0} (n + k + 1)).symm
        ((diskHomeomorphClosedBall (n + k + 1)).symm x)) := by
  let := jCW.{u} s n k
  rw [TopCat.RelativeCWComplex.toRelCWComplex_map_apply]
  erw [twoStepRelCW_cells_ι_succ]
  exact oneCellAttachCells_cell_apply _ _ _ _ _ _ _ _ _

end JMaps

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Skeleta

theorem range_mk₂_map_from {X₀ X₁ X₂ : TopCat.{u}} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) {b : Fin 3}
    (hb : b = 1) (g : b ⟶ Fin.last 2) :
    range ((ComposableArrows.mk₂ f₁ f₂).map g) = range f₂ := by
  subst hb
  rfl

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- The skeleton of `jCW` below the first cell degree is the source `range j`. -/
theorem jCW_skeletonLT₁ :
    letI := jCW.{u} s n k
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
      ((n + k : ℕ) : ℕ∞) : Set (SphereDegree.jTarget.{u} s n k)) =
      range (SphereDegree.jMap.{u} s n k) :=
  (jRelCW.{u} s n k).skeletonLT_toRelCWComplex_eq_range fun _ hm =>
    isEmpty_jRelCW_attachCells.{u} s n k (by omega) (by omega) _

/-- The skeleton of `jCW` below the second cell degree is `S₁ = range j ∪ range χ₁`. -/
theorem jCW_skeletonLT₂ :
    letI := jCW.{u} s n k
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
      ((n + k + 1 : ℕ) : ℕ∞) : Set (SphereDegree.jTarget.{u} s n k)) = S₁.{u} s n k := by
  let := jCW.{u} s n k
  rw [← TopCat.RelativeCWComplex.range_incl_app_eq_toRelCWComplex_skeletonLT]
  erw [twoStepRelCW_incl_app, range_mk₂_map_from _ _ (twoStageIndex_succ_self (n + k))]
  exact Subtype.range_coe

end Skeleta

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Cell classes -/

section CellClass

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The characteristic pair map of the cell `j`, read on the Euclidean disk pair. -/
def charPair (n : ℕ) (j : RelCWComplex.cell C n) : diskBoundaryPair.{u} n ⟶ skeletonPair C n :=
  TopPair.sigmaι (fun _ ↦ diskBoundaryPair.{u} n) j ≫
    (sigmaDiskBoundaryPairIso (RelCWComplex.cell C n) n).hom ≫ characteristicPairMap C n

theorem charPair_fst_apply (n : ℕ) (j : RelCWComplex.cell C n) (z : TopCat.disk.{u} n) :
    (TopPair.Hom.fst (charPair C n j) z).1 =
      RelCWComplex.map n j (diskHomeomorphClosedBall n z : Fin n → ℝ) :=
  (rfl)

variable {A : Type v} [Category.{u} A] [HasCoproducts.{u} A] [Abelian A]

/-- The class of the cell `j` in the cellular chain group: the disk generator pushed forward by the
characteristic map. -/
def cellClass (M : A) (n : ℕ) (j : RelCWComplex.cell C n) : M ⟶ cellularChainGroup C M n :=
  (singularHomologyDiskBoundaryPairIso M n).inv ≫ TopPair.singularHomologyMap (charPair C n j) M n

variable (R : Type u) [CommRing R]

/-- With a single `n`-cell, the identification of the cellular chain group with `R` is inverse to
the cell class. -/
theorem uniqueIso_inv_eq_cellClass (n : ℕ) [Unique (RelCWComplex.cell C n)] :
    (CellularSingular.cellularChainGroupFinsuppIso C R (ModuleCat.of R R) n ≪≫
        (Finsupp.uniqueLinearEquiv R R (default : RelCWComplex.cell C n)).toModuleIso).inv =
      cellClass C (ModuleCat.of R R) n default := by
  rw [cellClass, charPair, ← CellularSingular.lsingle_comp_cellularChainGroupFinsuppIso_inv,
    Iso.trans_inv]
  congr 1

end CellClass

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
