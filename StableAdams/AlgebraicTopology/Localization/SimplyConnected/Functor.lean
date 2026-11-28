module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The reduced localization is an actual pointed functor

`T` is an actual pointed functor with a natural inclusion `X → T(X)`. It preserves
the one-point object and zero maps. Consequently `L_S` is an actual pointed functor,
`L_S(*) = *`, and `η` is a natural transformation. Identity and composition laws hold before
passing to homotopy classes.

All constructions are those of `StableAdams.ArithmeticFractureSquare.SphereDegree`:
`T S x₀`, `tIncl`, `tCell`, `tDesc`, `stageSp`, `stageIncl`,
`LS` (`CWHEP.Colim`), `lsStage`, `eta`. Nothing is redefined.

## Route

For a pointed map `f : X → Y`, `T(f)` is `tDesc` of `incl ∘ f` on the old part and, on the cell
indexed by a nonzero `a : A_j → X`, of the identity onto the cell indexed by `f ∘ a` when
`f ∘ a ≠ 0` (`cellLabel`), and of the collapse to the basepoint when `f ∘ a = 0` (`tCellMap`). The
compatibility on `A_j` is `tCell_J` resp. `f ∘ a = 0`. Identity, composition, zero maps and the
one-point object are proved by extensionality on `X` and on every cell (`t_ext`), with the case
split above. The stage maps are iterated (`stageHom`), and `L_S(f)` is `colimDesc` of
the stage maps (`lsMap`); the functor laws, naturality of `η`, of the stage inclusions and of the
stage maps follow by induction on the stage and `CWHEP.stage_surjective`. No homotopy-class choice
is made: all equations are equalities of continuous maps.

The pointed category is the type synonym `PtCat` of `SphereDegree.PtSp` with morphisms `PtHom`
(continuous basepoint-preserving maps); `lFunctor` is a Mathlib functor `PtCat ⥤ PtCat`, and
`etaHom`, `lsStageHom` are the unit `η_X` and the stage maps `X_r → L_S X` as pointed maps.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ReducedLocalization

/-! ### The cell-label action and `T` on maps -/

section OneStep

variable (S : Submonoid ℤ) {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]
  {Z : Type u} [TopologicalSpace Z]

/-- The label action `a ↦ f ∘ a` on the cells, for those `a` with `f ∘ a` nonzero. -/
def cellLabel {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (c : CellIdx.{u} S x₀)
    (h : f.comp c.2.1 ≠ ContinuousMap.const _ y₀) : CellIdx.{u} S y₀ :=
  ⟨c.1, f.comp c.2.1, by simp [c.2.2.1, hf], h⟩

@[simp] theorem cellLabel_fst {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : CellIdx.{u} S x₀) (h : f.comp c.2.1 ≠ ContinuousMap.const _ y₀) :
    (cellLabel.{u} S f hf c h).1 = c.1 := rfl

theorem cellLabel_snd {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : CellIdx.{u} S x₀) (h : f.comp c.2.1 ≠ ContinuousMap.const _ y₀) :
    (cellLabel.{u} S f hf c h).2.1 = f.comp c.2.1 := rfl

/-- `T(f)` on the cell indexed by `(j, a)`: the identity onto the cell `(j, f ∘ a)` if
`f ∘ a ≠ 0`, the collapse of `B_j` to the basepoint if `f ∘ a = 0`. -/
def tCellMap {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (c : CellIdx.{u} S x₀) :
    C(JIdx.Bj.{u} c.1, T.{u} S y₀) :=
  @dite _ (f.comp c.2.1 = ContinuousMap.const _ y₀) (Classical.propDecidable _)
    (fun _ => ContinuousMap.const _ (tBase.{u} S y₀))
    (fun h => tCell.{u} S y₀ (cellLabel.{u} S f hf c h))

theorem tCellMap_of_eq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (c : CellIdx.{u} S x₀)
    (h : f.comp c.2.1 = ContinuousMap.const _ y₀) :
    tCellMap.{u} S f hf c = ContinuousMap.const _ (tBase.{u} S y₀) := by
  exact @dite_eq_left _ (Classical.propDecidable _) h _ _ _

theorem tCellMap_of_ne {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (c : CellIdx.{u} S x₀)
    (h : f.comp c.2.1 ≠ ContinuousMap.const _ y₀) :
    tCellMap.{u} S f hf c = tCell.{u} S y₀ (cellLabel.{u} S f hf c h) := by
  exact @dite_eq_right _ (Classical.propDecidable _) h _ _ _

/-- On `A_j` the cell prescriptions agree with `f ∘ a`. -/
theorem tCellMap_J {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (c : CellIdx.{u} S x₀)
    (z : JIdx.A.{u} c.1) :
    tCellMap.{u} S f hf c (J S c.1 z) = tIncl.{u} S y₀ (f (c.2.1 z)) := by
  by_cases h : f.comp c.2.1 = ContinuousMap.const _ y₀
  · have hz : f (c.2.1 z) = y₀ := DFunLike.congr_fun h z
    have h1 : tCellMap.{u} S f hf c (J S c.1 z) = tBase.{u} S y₀ :=
      DFunLike.congr_fun (tCellMap_of_eq.{u} S f hf c h) (J S c.1 z)
    have h2 : tIncl.{u} S y₀ (f (c.2.1 z)) = tBase.{u} S y₀ := congrArg (tIncl.{u} S y₀) hz
    exact h1.trans h2.symm
  · have h1 : tCellMap.{u} S f hf c (J S c.1 z) =
        tCell.{u} S y₀ (cellLabel.{u} S f hf c h) (J S c.1 z) :=
      DFunLike.congr_fun (tCellMap_of_ne.{u} S f hf c h) (J S c.1 z)
    have h2 := tCell_J.{u} S y₀ (cellLabel.{u} S f hf c h) z
    exact h1.trans h2

/-- **`T` on pointed maps**: `T(f) : T(X) → T(Y)`. -/
def tMap {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) : C(T.{u} S x₀, T.{u} S y₀) :=
  tDesc.{u} S x₀ ((tIncl.{u} S y₀).comp f) (tCellMap.{u} S f hf) (tCellMap_J.{u} S f hf)

/-- **Naturality of the inclusion** `X → T(X)`: `T(f) ∘ incl = incl ∘ f`. -/
theorem tMap_tIncl {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) :
    tMap.{u} S f hf (tIncl.{u} S x₀ x) = tIncl.{u} S y₀ (f x) := rfl

theorem tMap_comp_tIncl {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    (tMap.{u} S f hf).comp (tIncl.{u} S x₀) = (tIncl.{u} S y₀).comp f := rfl

theorem tMap_tCell {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (c : CellIdx.{u} S x₀)
    (b : JIdx.Bj.{u} c.1) : tMap.{u} S f hf (tCell.{u} S x₀ c b) = tCellMap.{u} S f hf c b := rfl

/-- **Cell action, nonzero label**: the cell `(j, a)` goes identically to the cell `(j, f ∘ a)`. -/
theorem tMap_tCell_of_ne {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : CellIdx.{u} S x₀) (h : f.comp c.2.1 ≠ ContinuousMap.const _ y₀) (b : JIdx.Bj.{u} c.1) :
    tMap.{u} S f hf (tCell.{u} S x₀ c b) = tCell.{u} S y₀ (cellLabel.{u} S f hf c h) b :=
  DFunLike.congr_fun (tCellMap_of_ne.{u} S f hf c h) b

/-- **Cell action, zero label**: if `f ∘ a = 0`, the cell `(j, a)` collapses to the basepoint. -/
theorem tMap_tCell_of_eq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : CellIdx.{u} S x₀) (h : f.comp c.2.1 = ContinuousMap.const _ y₀) (b : JIdx.Bj.{u} c.1) :
    tMap.{u} S f hf (tCell.{u} S x₀ c b) = tBase.{u} S y₀ :=
  DFunLike.congr_fun (tCellMap_of_eq.{u} S f hf c h) b

/-- `T(f)` is pointed. -/
theorem tMap_base {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    tMap.{u} S f hf (tBase.{u} S x₀) = tBase.{u} S y₀ :=
  congrArg (tIncl.{u} S y₀) hf

/-- The identity relabels no cell. -/
theorem cellLabel_id {x₀ : X} (c : CellIdx.{u} S x₀)
    (h : (ContinuousMap.id X).comp c.2.1 ≠ ContinuousMap.const _ x₀) :
    cellLabel.{u} S (ContinuousMap.id X) rfl c h = c := rfl

/-- Relabelling along a composite is relabelling twice. -/
theorem cellLabel_comp {x₀ : X} {y₀ : Y} {z₀ : Z} (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, Z))
    (hg : g y₀ = z₀) (c : CellIdx.{u} S x₀) (h1 : f.comp c.2.1 ≠ ContinuousMap.const _ y₀)
    (h2 : g.comp (cellLabel.{u} S f hf c h1).2.1 ≠ ContinuousMap.const _ z₀) :
    cellLabel.{u} S (g.comp f) (by simp [hf, hg]) c h2 =
      cellLabel.{u} S g hg (cellLabel.{u} S f hf c h1) h2 := rfl

/-- **Identity law** for `T`. -/
theorem tMap_id (x₀ : X) :
    tMap.{u} S (ContinuousMap.id X) (rfl : (ContinuousMap.id X) x₀ = x₀) =
      ContinuousMap.id (T.{u} S x₀) := by
  refine t_ext.{u} S x₀ (ContinuousMap.ext fun _ => rfl) fun c => ContinuousMap.ext fun b => ?_
  have h : (ContinuousMap.id X).comp c.2.1 ≠ ContinuousMap.const _ x₀ := c.2.2.2
  exact tMap_tCell_of_ne.{u} S _ rfl c h b

/-- **Composition law** for `T`. -/
theorem tMap_comp {x₀ : X} {y₀ : Y} {z₀ : Z} (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, Z))
    (hg : g y₀ = z₀) :
    tMap.{u} S (g.comp f) (by simp [hf, hg]) = (tMap.{u} S g hg).comp (tMap.{u} S f hf) := by
  have hgf : (g.comp f) x₀ = z₀ := by simp [hf, hg]
  refine t_ext.{u} S x₀ (ContinuousMap.ext fun _ => rfl) fun c => ContinuousMap.ext fun b => ?_
  change tMap.{u} S (g.comp f) hgf (tCell.{u} S x₀ c b) =
    tMap.{u} S g hg (tMap.{u} S f hf (tCell.{u} S x₀ c b))
  by_cases h1 : f.comp c.2.1 = ContinuousMap.const _ y₀
  · have h12 : (g.comp f).comp c.2.1 = ContinuousMap.const _ z₀ := ContinuousMap.ext fun z => by
      have hz : f (c.2.1 z) = y₀ := DFunLike.congr_fun h1 z
      change g (f (c.2.1 z)) = z₀
      rw [hz, hg]
    exact (tMap_tCell_of_eq.{u} S _ hgf c h12 b).trans
      ((congrArg (tMap.{u} S g hg) (tMap_tCell_of_eq.{u} S f hf c h1 b)).trans
        (tMap_base.{u} S g hg)).symm
  · have e1 : tMap.{u} S g hg (tMap.{u} S f hf (tCell.{u} S x₀ c b)) =
        tMap.{u} S g hg (tCell.{u} S y₀ (cellLabel.{u} S f hf c h1) b) :=
      congrArg (tMap.{u} S g hg) (tMap_tCell_of_ne.{u} S f hf c h1 b)
    by_cases h2 : (g.comp f).comp c.2.1 = ContinuousMap.const _ z₀
    · have h2' : g.comp (cellLabel.{u} S f hf c h1).2.1 = ContinuousMap.const _ z₀ := h2
      exact (tMap_tCell_of_eq.{u} S _ hgf c h2 b).trans
        (e1.trans (tMap_tCell_of_eq.{u} S g hg _ h2' b)).symm
    · have h2' : g.comp (cellLabel.{u} S f hf c h1).2.1 ≠ ContinuousMap.const _ z₀ := h2
      exact (tMap_tCell_of_ne.{u} S _ hgf c h2 b).trans
        (e1.trans (tMap_tCell_of_ne.{u} S g hg _ h2' b)).symm

/-- **`T` preserves zero maps**: `T(0) = 0`. -/
theorem tMap_zero (x₀ : X) (y₀ : Y) :
    tMap.{u} S (ContinuousMap.const X y₀) (rfl : ContinuousMap.const X y₀ x₀ = y₀) =
      ContinuousMap.const _ (tBase.{u} S y₀) :=
  t_ext.{u} S x₀ (ContinuousMap.ext fun _ => rfl) fun c => ContinuousMap.ext fun b =>
    tMap_tCell_of_eq.{u} S _ rfl c rfl b

/-- A one-point space has no cells: every pointed map into it is zero. -/
theorem isEmpty_cellIdx_of_subsingleton [Subsingleton X] (x₀ : X) :
    IsEmpty (CellIdx.{u} S x₀) :=
  ⟨fun c => c.2.2.2 (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- **`T` preserves the one-point object**: `T(*) = *`. -/
theorem subsingleton_T [Subsingleton X] (x₀ : X) : Subsingleton (T.{u} S x₀) := by
  have := isEmpty_cellIdx_of_subsingleton.{u} S x₀
  constructor
  intro p q
  induction p using Quot.ind with | mk p => ?_
  induction q using Quot.ind with | mk q => ?_
  rcases p with x | p
  · rcases q with y | q
    · exact congrArg _ (congrArg Sum.inl (Subsingleton.elim x y))
    · exact isEmptyElim q.1
  · exact isEmptyElim p.1

end OneStep

/-! ### The pointed category -/

/-- A pointed continuous map. -/
@[ext]
structure PtHom (X Y : PtSp.{u}) : Type u where
  /-- The underlying continuous map. -/
  toFun : C(X.carrier, Y.carrier)
  /-- It preserves the basepoint. -/
  map_base : toFun X.base = Y.base

namespace PtHom

/-- The identity pointed map. -/
def id (X : PtSp.{u}) : PtHom X X := ⟨ContinuousMap.id _, rfl⟩

/-- Composition of pointed maps (`g ∘ f`). -/
def comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) : PtHom X Z :=
  ⟨g.toFun.comp f.toFun, by simp [f.map_base, g.map_base]⟩

/-- The zero pointed map. -/
def zero (X Y : PtSp.{u}) : PtHom X Y := ⟨ContinuousMap.const _ Y.base, rfl⟩

@[simp] theorem id_toFun (X : PtSp.{u}) : (id X).toFun = ContinuousMap.id _ := rfl

@[simp] theorem comp_toFun {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) :
    (comp g f).toFun = g.toFun.comp f.toFun := rfl

@[simp] theorem zero_toFun (X Y : PtSp.{u}) : (zero X Y).toFun = ContinuousMap.const _ Y.base :=
  rfl

end PtHom

/-- The category of pointed spaces (universe `u`) and pointed continuous maps. -/
def PtCat : Type (u + 1) := PtSp.{u}

instance : LargeCategory PtCat.{u} where
  Hom X Y := PtHom (X : PtSp.{u}) (Y : PtSp.{u})
  id X := PtHom.id X
  comp f g := PtHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A pointed space as an object of `PtCat`. -/
def PtCat.of (X : PtSp.{u}) : PtCat.{u} := X

@[ext] theorem PtCat.hom_ext {X Y : PtCat.{u}} {f g : X ⟶ Y}
    (h : (f : PtHom (X : PtSp.{u}) Y).toFun = (g : PtHom (X : PtSp.{u}) Y).toFun) : f = g :=
  PtHom.ext h

/-! ### `T` as a functor -/

section TFunctor

variable (S : Submonoid ℤ)

/-- `T` on pointed maps. -/
def tHom {X Y : PtSp.{u}} (f : PtHom X Y) : PtHom (tPt.{u} S X) (tPt.{u} S Y) :=
  ⟨tMap.{u} S f.toFun f.map_base, tMap_base.{u} S f.toFun f.map_base⟩

theorem tHom_toFun {X Y : PtSp.{u}} (f : PtHom X Y) :
    (tHom.{u} S f).toFun = tMap.{u} S f.toFun f.map_base := rfl

theorem tHom_id (X : PtSp.{u}) : tHom.{u} S (PtHom.id X) = PtHom.id (tPt.{u} S X) :=
  PtHom.ext (tMap_id.{u} S X.base)

theorem tHom_comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) :
    tHom.{u} S (PtHom.comp g f) = PtHom.comp (tHom.{u} S g) (tHom.{u} S f) :=
  PtHom.ext (tMap_comp.{u} S f.toFun f.map_base g.toFun g.map_base)

theorem tHom_zero (X Y : PtSp.{u}) :
    tHom.{u} S (PtHom.zero X Y) = PtHom.zero (tPt.{u} S X) (tPt.{u} S Y) :=
  PtHom.ext (tMap_zero.{u} S X.base Y.base)

end TFunctor

/-! ### Stages -/

section Stages

variable (S : Submonoid ℤ)

/-- The stage maps `X_r → Y_r` of a pointed map: `f_0 = f`, `f_{r+1} = T(f_r)`. -/
def stageHom {X Y : PtSp.{u}} (f : PtHom X Y) : ∀ r : ℕ, PtHom (stageSp.{u} S X r) (stageSp.{u} S Y r)
  | 0 => f
  | r + 1 => tHom.{u} S (stageHom f r)

theorem stageHom_zero {X Y : PtSp.{u}} (f : PtHom X Y) : stageHom.{u} S f 0 = f := rfl

theorem stageHom_succ {X Y : PtSp.{u}} (f : PtHom X Y) (r : ℕ) :
    stageHom.{u} S f (r + 1) = tHom.{u} S (stageHom.{u} S f r) := rfl

/-- **Naturality of the stage inclusions**: `f_{r+1} ∘ (X_r → X_{r+1}) = (Y_r → Y_{r+1}) ∘ f_r`. -/
theorem stageHom_comp_stageIncl {X Y : PtSp.{u}} (f : PtHom X Y) (r : ℕ) :
    (stageHom.{u} S f (r + 1)).toFun.comp (stageIncl.{u} S X r) =
      (stageIncl.{u} S Y r).comp (stageHom.{u} S f r).toFun := rfl

theorem stageHom_id (X : PtSp.{u}) (r : ℕ) :
    stageHom.{u} S (PtHom.id X) r = PtHom.id (stageSp.{u} S X r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [stageHom_succ, ih]; exact tHom_id.{u} S _

theorem stageHom_comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) (r : ℕ) :
    stageHom.{u} S (PtHom.comp g f) r = PtHom.comp (stageHom.{u} S g r) (stageHom.{u} S f r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [stageHom_succ, ih]; exact tHom_comp.{u} S _ _

theorem stageHom_zeroMap (X Y : PtSp.{u}) (r : ℕ) :
    stageHom.{u} S (PtHom.zero X Y) r = PtHom.zero (stageSp.{u} S X r) (stageSp.{u} S Y r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [stageHom_succ, ih]; exact tHom_zero.{u} S _ _

/-- Every stage of a one-point space is a point. -/
theorem subsingleton_Xr (X : PtSp.{u}) [Subsingleton X.carrier] (r : ℕ) :
    Subsingleton (Xr.{u} S X r) := by
  induction r with
  | zero => assumption
  | succ r ih => exact subsingleton_T.{u} S (X := Xr.{u} S X r) (stageSp.{u} S X r).base

end Stages

/-! ### `L_S` as a functor -/

section LSFunctor

variable (S : Submonoid ℤ)

/-- **`L_S` on pointed maps**, induced on the colimit by the stage maps. -/
def lsMap {X Y : PtSp.{u}} (f : PtHom X Y) : C(LS.{u} S X, LS.{u} S Y) :=
  colimDesc (stageIncl.{u} S X) (fun r => (lsStage.{u} S Y r).comp (stageHom.{u} S f r).toFun)
    (fun r z => (congrArg (lsStage.{u} S Y (r + 1))
      (DFunLike.congr_fun (stageHom_comp_stageIncl.{u} S f r) z)).trans
      (DFunLike.congr_fun (lsStage_comp_stageIncl.{u} S Y r) ((stageHom.{u} S f r).toFun z)))

/-- **Naturality of the stage maps** `X_r → L_S X`. -/
theorem lsMap_lsStage {X Y : PtSp.{u}} (f : PtHom X Y) (r : ℕ) (z : Xr.{u} S X r) :
    lsMap.{u} S f (lsStage.{u} S X r z) = lsStage.{u} S Y r ((stageHom.{u} S f r).toFun z) := rfl

theorem lsMap_comp_lsStage {X Y : PtSp.{u}} (f : PtHom X Y) (r : ℕ) :
    (lsMap.{u} S f).comp (lsStage.{u} S X r) =
      (lsStage.{u} S Y r).comp (stageHom.{u} S f r).toFun := rfl

/-- **Naturality of `η`**: `L_S(f) ∘ η_X = η_Y ∘ f`. -/
theorem lsMap_comp_eta {X Y : PtSp.{u}} (f : PtHom X Y) :
    (lsMap.{u} S f).comp (eta.{u} S X) = (eta.{u} S Y).comp f.toFun := rfl

/-- `L_S(f)` is pointed. -/
theorem lsMap_base {X Y : PtSp.{u}} (f : PtHom X Y) :
    lsMap.{u} S f (lsBase.{u} S X) = lsBase.{u} S Y := by
  change lsStage.{u} S Y 0 (f.toFun X.base) = lsStage.{u} S Y 0 Y.base
  rw [f.map_base]

theorem lsMap_ext {X : PtSp.{u}} {W : Type*} [TopologicalSpace W] {φ ψ : C(LS.{u} S X, W)}
    (h : ∀ r z, φ (lsStage.{u} S X r z) = ψ (lsStage.{u} S X r z)) : φ = ψ := by
  ext p
  obtain ⟨r, z, rfl⟩ := stage_surjective (stageIncl.{u} S X) p
  exact h r z

/-- **Identity law** for `L_S`. -/
theorem lsMap_id (X : PtSp.{u}) : lsMap.{u} S (PtHom.id X) = ContinuousMap.id _ :=
  lsMap_ext.{u} S fun r z => by
    rw [lsMap_lsStage, stageHom_id]; rfl

/-- **Composition law** for `L_S`. -/
theorem lsMap_comp {X Y Z : PtSp.{u}} (g : PtHom Y Z) (f : PtHom X Y) :
    lsMap.{u} S (PtHom.comp g f) = (lsMap.{u} S g).comp (lsMap.{u} S f) :=
  lsMap_ext.{u} S fun r z => by
    rw [lsMap_lsStage, stageHom_comp]; rfl

/-- **`L_S` preserves zero maps**. -/
theorem lsMap_zero (X Y : PtSp.{u}) :
    lsMap.{u} S (PtHom.zero X Y) = ContinuousMap.const _ (lsBase.{u} S Y) :=
  lsMap_ext.{u} S fun r z => by
    rw [lsMap_lsStage, stageHom_zeroMap]
    exact lsStage_base.{u} S Y r

/-- **`L_S(*) = *`**. -/
theorem subsingleton_LS (X : PtSp.{u}) [Subsingleton X.carrier] : Subsingleton (LS.{u} S X) := by
  have := subsingleton_Xr.{u} S X
  constructor
  intro p q
  induction p using Quotient.ind with | _ p => ?_
  induction q using Quotient.ind with | _ q => ?_
  exact Quotient.sound ⟨max p.1 q.1, le_max_left _ _, le_max_right _ _, Subsingleton.elim _ _⟩

/-- `L_S` on pointed maps, as a pointed map. -/
def lsHom {X Y : PtSp.{u}} (f : PtHom X Y) : PtHom (lsPt.{u} S X) (lsPt.{u} S Y) :=
  ⟨lsMap.{u} S f, lsMap_base.{u} S f⟩

/-- **`L_S` is an actual functor** on pointed spaces. -/
def lFunctor : PtCat.{u} ⥤ PtCat.{u} where
  obj X := PtCat.of (lsPt.{u} S X)
  map f := lsHom.{u} S f
  map_id X := PtCat.hom_ext (lsMap_id.{u} S X)
  map_comp f g := PtCat.hom_ext (lsMap_comp.{u} S g f)

/-- `η_X` as a pointed map. -/
def etaHom (X : PtSp.{u}) : PtHom X (lsPt.{u} S X) := ⟨eta.{u} S X, rfl⟩

/-- The stage map `X_r → L_S X` as a pointed map. -/
def lsStageHom (X : PtSp.{u}) (r : ℕ) : PtHom (stageSp.{u} S X r) (lsPt.{u} S X) :=
  ⟨lsStage.{u} S X r, lsStage_base.{u} S X r⟩

end LSFunctor

end StableAdams.ArithmeticFractureSquare.ReducedLocalization
