module

public import TauCeti.Topology.CWComplex.Abstract.CellAttachment
import all Mathlib.CategoryTheory.Limits.HasLimits
import all TauCeti.Topology.CWComplex.Abstract.CellAttachment
public import StableAdams.Topology.CWComplex.Abstract.DiskAttachment
public import TauCeti.AlgebraicTopology.RelativeCellComplex.AttachCells

@[expose] public section

/-!
# Recognizing one-cell attachments and two-step relative CW complexes

* `oneCellAttachCells`: let `f : X → Y` be an injective continuous map from a compact space to a
  Hausdorff space and `χ : D^m → Y` a continuous map of the (sup-norm) closed unit ball, sending the
  boundary sphere into the range of `f`, injective on the open ball, with the open ball disjoint
  from the range of `f`, such that `Y` is the union of the ranges of `f` and `χ`. Then `f` is
  obtained by attaching one `m`-cell in the sense of Mathlib's categorical `AttachCells`, with
  characteristic map `χ` (`oneCellAttachCells_cell_apply`).
* `twoStepRelCW`: two consecutive attachments, of `d`-cells and of `(d + 1)`-cells, form a
  categorical relative CW complex `TopCat.RelativeCWComplex (f₁ ≫ f₂)` (the stage functor is
  `X₀` up to stage `d`, `X₁` at stage `d + 1`, `X₂` afterwards), whose attached cells are exactly
  those of the two steps (`twoStepRelCW_attachCells_d`, `twoStepRelCW_attachCells_succ`,
  `isEmpty_twoStepRelCW_attachCells`).

The stage functor and its colimit follow the Tau Ceti one-step construction
`HomotopicalAlgebra.AttachCells.toRelativeCWComplex`, with `ComposableArrows.mk₂` in place of `mk₁`.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Metric Set

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### The two-step stage functor -/

/-- The step function `ℕ → Fin 3`: `0` up to `d`, `1` at `d + 1`, `2` afterwards. -/
def twoStageIndex (d k : ℕ) : Fin 3 := if k ≤ d then 0 else if k ≤ d + 1 then 1 else 2

theorem twoStageIndex_of_le {d k : ℕ} (h : k ≤ d) : twoStageIndex d k = 0 := by
  simp [twoStageIndex, h]

theorem twoStageIndex_succ_self (d : ℕ) : twoStageIndex d (d + 1) = 1 := by
  simp [twoStageIndex]

theorem twoStageIndex_of_lt {d k : ℕ} (h : d + 1 < k) : twoStageIndex d k = 2 := by
  simp [twoStageIndex, show ¬ k ≤ d by omega, show ¬ k ≤ d + 1 by omega]

theorem monotone_twoStageIndex (d : ℕ) : Monotone (twoStageIndex d) := by
  intro k l hkl
  unfold twoStageIndex
  split_ifs <;> first | decide | omega

theorem twoStageIndex_succ_of_ne {d k : ℕ} (h₁ : k ≠ d) (h₂ : k ≠ d + 1) :
    twoStageIndex d (k + 1) = twoStageIndex d k := by
  unfold twoStageIndex
  split_ifs <;> first | rfl | omega

instance final_monotone_twoStageIndex_functor (d : ℕ) :
    (monotone_twoStageIndex d).functor.Final :=
  (Monotone.final_functor_iff _).2 fun _ => ⟨d + 2, by
    rw [twoStageIndex_of_lt (by omega)]
    exact Fin.le_last _⟩

section Functor

variable {C : Type v} [Category.{u} C] {X₀ X₁ X₂ : C} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (d : ℕ)

/-- The sequence `X₀ = ⋯ = X₀ → X₁ → X₂ = X₂ = ⋯`, with `f₁` from stage `d` to `d + 1` and `f₂`
from stage `d + 1` to `d + 2`. -/
abbrev twoStageFunctor : ℕ ⥤ C :=
  (monotone_twoStageIndex d).functor ⋙ ComposableArrows.mk₂ f₁ f₂

theorem isIso_mk₂_map_of_eq {a b : Fin 3} (hab : a ≤ b) (h : a = b) :
    IsIso ((ComposableArrows.mk₂ f₁ f₂).map (homOfLE hab)) := by
  subst h
  rw [Subsingleton.elim (homOfLE hab) (𝟙 a), CategoryTheory.Functor.map_id]
  infer_instance

theorem isIso_twoStageFunctor_map {k : ℕ} (h₁ : k ≠ d) (h₂ : k ≠ d + 1) :
    IsIso ((twoStageFunctor f₁ f₂ d).map (homOfLE (Order.le_succ k))) :=
  isIso_mk₂_map_of_eq f₁ f₂ (monotone_twoStageIndex d (Order.le_succ k))
    (twoStageIndex_succ_of_ne h₁ h₂).symm

/-- `f₁` as a step of `mk₂ f₁ f₂`. -/
def mk₂ArrowIso₁ {a b : Fin 3} (hab : a ≤ b) (ha : a = 0) (hb : b = 1) :
    Arrow.mk f₁ ≅ Arrow.mk ((ComposableArrows.mk₂ f₁ f₂).map (homOfLE hab)) := by
  subst ha hb
  exact Iso.refl _

/-- `f₂` as a step of `mk₂ f₁ f₂`. -/
def mk₂ArrowIso₂ {a b : Fin 3} (hab : a ≤ b) (ha : a = 1) (hb : b = 2) :
    Arrow.mk f₂ ≅ Arrow.mk ((ComposableArrows.mk₂ f₁ f₂).map (homOfLE hab)) := by
  subst ha hb
  exact Iso.refl _

/-- The step of the stage functor from `d` to `d + 1` is `f₁`. -/
def twoStageArrowIso₁ :
    Arrow.mk f₁ ≅ Arrow.mk ((twoStageFunctor f₁ f₂ d).map (homOfLE (Order.le_succ d))) :=
  mk₂ArrowIso₁ f₁ f₂ (monotone_twoStageIndex d (Order.le_succ d)) (twoStageIndex_of_le le_rfl)
    (twoStageIndex_succ_self d)

/-- The step of the stage functor from `d + 1` to `d + 2` is `f₂`. -/
def twoStageArrowIso₂ :
    Arrow.mk f₂ ≅ Arrow.mk ((twoStageFunctor f₁ f₂ d).map (homOfLE (Order.le_succ (d + 1)))) :=
  mk₂ArrowIso₂ f₁ f₂ (monotone_twoStageIndex d (Order.le_succ (d + 1))) (twoStageIndex_succ_self d)
    (twoStageIndex_of_lt (Order.lt_succ (d + 1)))

end Functor

/-! ### Two consecutive attachments form a relative CW complex -/

section TwoStep

variable {X₀ X₁ X₂ : TopCat.{u}} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f : X₀ ⟶ X₂} (d : ℕ)
  (hf : f₁ ≫ f₂ = f)
  (c₁ : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell d) f₁)
  (c₂ : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell (d + 1)) f₂)

/-- **Two consecutive cell attachments, of `d`-cells and then of `(d + 1)`-cells, form a
categorical relative CW complex.** -/
def twoStepRelCW : TopCat.RelativeCWComplex.{u} f where
  F := twoStageFunctor f₁ f₂ d
  isoBot := Iso.refl _
  incl := Functor.whiskerLeft (monotone_twoStageIndex d).functor
    (coconeOfDiagramTerminal (Fin.isTerminalLast 2) (ComposableArrows.mk₂ f₁ f₂)).ι
  isColimit := (Functor.Final.isColimitWhiskerEquiv (monotone_twoStageIndex d).functor _).symm
    (colimitOfDiagramTerminal (Fin.isTerminalLast 2) (ComposableArrows.mk₂ f₁ f₂))
  fac := by
    rw [← hf]
    exact (Category.id_comp _).trans rfl
  attachCells k _ :=
    if hk : k = d then hk ▸ c₁.ofArrowIso (twoStageArrowIso₁ f₁ f₂ d)
    else if hk' : k = d + 1 then hk' ▸ c₂.ofArrowIso (twoStageArrowIso₂ f₁ f₂ d)
    else
      have := isIso_twoStageFunctor_map f₁ f₂ d hk hk'
      AttachCells.ofIsIso _ _

theorem twoStepRelCW_F : (twoStepRelCW d hf c₁ c₂).F = twoStageFunctor f₁ f₂ d := rfl

theorem twoStepRelCW_attachCells_d :
    (twoStepRelCW d hf c₁ c₂).attachCells d (not_isMax d) =
      c₁.ofArrowIso (twoStageArrowIso₁ f₁ f₂ d) := by
  simp [twoStepRelCW]

theorem twoStepRelCW_attachCells_succ :
    (twoStepRelCW d hf c₁ c₂).attachCells (d + 1) (not_isMax (d + 1)) =
      c₂.ofArrowIso (twoStageArrowIso₂ f₁ f₂ d) := by
  simp [twoStepRelCW]

/-- The cells attached at stage `d` are those of the first step. -/
def twoStepRelCWCellsEquiv₁ :
    ((twoStepRelCW d hf c₁ c₂).attachCells d (not_isMax d)).ι ≃ c₁.ι :=
  Equiv.cast (congrArg AttachCells.ι (twoStepRelCW_attachCells_d d hf c₁ c₂))

/-- The cells attached at stage `d + 1` are those of the second step. -/
def twoStepRelCWCellsEquiv₂ :
    ((twoStepRelCW d hf c₁ c₂).attachCells (d + 1) (not_isMax (d + 1))).ι ≃ c₂.ι :=
  Equiv.cast (congrArg AttachCells.ι (twoStepRelCW_attachCells_succ d hf c₁ c₂))

/-- No cells are attached at the other stages. -/
theorem isEmpty_twoStepRelCW_attachCells {k : ℕ} (h₁ : k ≠ d) (h₂ : k ≠ d + 1) (h : ¬ IsMax k) :
    IsEmpty ((twoStepRelCW d hf c₁ c₂).attachCells k h).ι := by
  simp only [twoStepRelCW, h₁, h₂, dite_false]
  infer_instance

end TwoStep

/-! ### Recognizing a one-cell attachment -/

section OneCell

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
  (f : C(X, Y)) (hf : Function.Injective f) {m : ℕ}
  (χ : C(closedBall (0 : Fin m → ℝ) 1, Y))
  (hbd : ∀ b : closedBall (0 : Fin m → ℝ) 1, ‖(b : Fin m → ℝ)‖ = 1 → χ b ∈ range f)

/-- `X ≃ₜ range f`. -/
def cellEmb : X ≃ₜ range f := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph

theorem cellEmb_apply (x : X) : (cellEmb f hf x : Y) = f x := rfl

/-- The attaching map `S^{m-1} → X`, `z ↦ f⁻¹ (χ z)`. -/
def attMap : C(sphere (0 : Fin m → ℝ) 1, X) :=
  ((cellEmb f hf).symm : C(range f, X)).comp
    ⟨fun z => ⟨χ ⟨z.1, sphere_subset_closedBall z.2⟩, hbd _ (mem_sphere_zero_iff_norm.1 z.2)⟩,
      (χ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

theorem f_attMap (z : sphere (0 : Fin m → ℝ) 1) :
    f (attMap f hf χ hbd z) = χ ⟨z.1, sphere_subset_closedBall z.2⟩ :=
  congrArg Subtype.val ((cellEmb f hf).apply_symm_apply _)

/-- The categorical attaching map `∂𝔻 m ⟶ X`. -/
def attPhi : PUnit.{u + 1} → (TopCat.diskBoundary.{u} m ⟶ TopCat.of X) := fun _ =>
  TopCat.ofHom ((attMap f hf χ hbd).comp
    ((CWCat.sphereHomeo.{u} m).symm : C(TopCat.diskBoundary.{u} m, sphere (0 : Fin m → ℝ) 1)))

/-- The categorical characteristic map `𝔻 m ⟶ Y`. -/
def attChar : PUnit.{u + 1} → (TopCat.disk.{u} m ⟶ TopCat.of Y) := fun _ =>
  TopCat.ofHom (χ.comp
    ((CWCat.diskHomeo.{u} m).symm : C(TopCat.disk.{u} m, closedBall (0 : Fin m → ℝ) 1)))

theorem att_comm (i : PUnit.{u + 1}) : attPhi f hf χ hbd i ≫ TopCat.ofHom f =
    TopCat.diskBoundaryInclusion m ≫ attChar χ i := by
  ext x
  obtain ⟨z, rfl⟩ := (CWCat.sphereHomeo.{u} m).surjective x
  change f (attMap f hf χ hbd ((CWCat.sphereHomeo.{u} m).symm (CWCat.sphereHomeo.{u} m z))) =
    χ ((CWCat.diskHomeo.{u} m).symm
      (TopCat.diskBoundaryInclusion m (CWCat.sphereHomeo.{u} m z)))
  rw [← CWCat.diskHomeo_incl, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    f_attMap]

/-- The comparison map from the categorical attachment to `Y`. -/
def attLift : TauCeti.cellAttachment (attPhi f hf χ hbd) ⟶ TopCat.of Y :=
  TauCeti.cellAttachmentLift (attPhi f hf χ hbd) (TopCat.ofHom f) (attChar χ)
    (att_comm f hf χ hbd)

theorem attLift_incl (x : X) :
    attLift f hf χ hbd (TauCeti.cellAttachmentIncl (attPhi f hf χ hbd) x) = f x :=
  ConcreteCategory.congr_hom (TauCeti.cellAttachmentIncl_lift (attPhi f hf χ hbd) (TopCat.ofHom f)
    (attChar χ) (att_comm f hf χ hbd)) x

theorem attLift_cell (i : PUnit.{u + 1}) (x : TopCat.disk.{u} m) :
    attLift f hf χ hbd (TauCeti.cellAttachmentCell (attPhi f hf χ hbd) i x) =
      χ ((CWCat.diskHomeo.{u} m).symm x) :=
  ConcreteCategory.congr_hom (TauCeti.cellAttachmentCell_lift (attPhi f hf χ hbd) (TopCat.ofHom f)
    (attChar χ) (att_comm f hf χ hbd) i) x

variable (hinj : ∀ b b' : closedBall (0 : Fin m → ℝ) 1, ‖(b : Fin m → ℝ)‖ < 1 →
    ‖(b' : Fin m → ℝ)‖ < 1 → χ b = χ b' → b = b')
  (hdisj : ∀ b : closedBall (0 : Fin m → ℝ) 1, ‖(b : Fin m → ℝ)‖ < 1 → χ b ∉ range f)
  (hcov : ∀ y : Y, y ∈ range f ∨ y ∈ range χ)

/-- The concrete model of the categorical attachment. -/
abbrev attDisk := CWCat.diskAttachHomeo.{u}
  (TauCeti.cellAttachmentAttachCells (attPhi f hf χ hbd))

theorem attLift_symm_base (x : X) :
    attLift f hf χ hbd ((attDisk f hf χ hbd).symm (CWHEP.diskBase _ x)) = f x := by
  rw [← CWCat.diskAttachHomeo_base, Homeomorph.symm_apply_apply]
  exact attLift_incl f hf χ hbd x

theorem attLift_symm_cell (i : (TauCeti.cellAttachmentAttachCells (attPhi f hf χ hbd)).ι)
    (b : closedBall (0 : Fin m → ℝ) 1) :
    attLift f hf χ hbd ((attDisk f hf χ hbd).symm (CWHEP.diskCell _ i b)) = χ b := by
  change attLift f hf χ hbd (TauCeti.cellAttachmentCell (attPhi f hf χ hbd) i
    (CWCat.diskHomeo.{u} m b)) = χ b
  exact (attLift_cell f hf χ hbd i _).trans
    (congrArg χ ((CWCat.diskHomeo.{u} m).symm_apply_apply b))

include hinj hdisj hcov in
theorem bijective_attLift : Function.Bijective (attLift f hf χ hbd) := by
  have hΨ : Function.Bijective (attLift f hf χ hbd ∘ (attDisk f hf χ hbd).symm) := by
    constructor
    · intro p q hpq
      simp only [Function.comp_apply] at hpq
      rcases CWHEP.disk_cases _ p with ⟨x, rfl⟩ | ⟨i, b, hb, rfl⟩ <;>
        rcases CWHEP.disk_cases _ q with ⟨x', rfl⟩ | ⟨i', b', hb', rfl⟩
      · rw [attLift_symm_base, attLift_symm_base] at hpq
        rw [hf hpq]
      · rw [attLift_symm_base, attLift_symm_cell] at hpq
        exact absurd ⟨x, hpq⟩ (hdisj b' hb')
      · rw [attLift_symm_base, attLift_symm_cell] at hpq
        exact absurd ⟨x', hpq.symm⟩ (hdisj b hb)
      · rw [attLift_symm_cell, attLift_symm_cell] at hpq
        rw [hinj b b' hb hb' hpq]
        rfl
    · intro y
      rcases hcov y with ⟨x, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨_, attLift_symm_base f hf χ hbd x⟩
      · exact ⟨_, attLift_symm_cell f hf χ hbd PUnit.unit b⟩
  have : ⇑(attLift f hf χ hbd) = (attLift f hf χ hbd ∘ (attDisk f hf χ hbd).symm) ∘
      (attDisk f hf χ hbd) := by
    funext p; simp
  rw [this]
  exact hΨ.comp (attDisk f hf χ hbd).bijective

theorem compactSpace_attDisk :
    CompactSpace (CWHEP.DiskAttach (fun _ : (TauCeti.cellAttachmentAttachCells
      (attPhi f hf χ hbd)).ι => m)
      (CWCat.attachMaps (TauCeti.cellAttachmentAttachCells (attPhi f hf χ hbd)))) := by
  refine ⟨?_⟩
  have h : (univ : Set (CWHEP.DiskAttach (fun _ : (TauCeti.cellAttachmentAttachCells
      (attPhi f hf χ hbd)).ι => m)
      (CWCat.attachMaps (TauCeti.cellAttachmentAttachCells (attPhi f hf χ hbd))))) ⊆
      range (CWHEP.diskBase _) ∪ range (CWHEP.diskCell _ PUnit.unit) := by
    intro p _
    rcases CWHEP.disk_cases _ p with ⟨x, rfl⟩ | ⟨i, b, -, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  exact ((isCompact_range (CWHEP.diskBase _).continuous).union
    (isCompact_range (CWHEP.diskCell _ PUnit.unit).continuous)).of_isClosed_subset isClosed_univ h

theorem compactSpace_cellAttachment :
    CompactSpace (TauCeti.cellAttachment (attPhi f hf χ hbd)) := by
  have := compactSpace_attDisk f hf χ hbd
  exact (attDisk f hf χ hbd).symm.surjective.compactSpace (attDisk f hf χ hbd).symm.continuous

/-- The comparison is a homeomorphism. -/
def attHomeo : TauCeti.cellAttachment (attPhi f hf χ hbd) ≃ₜ Y :=
  have := compactSpace_cellAttachment f hf χ hbd
  (attLift f hf χ hbd).hom.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_attLift f hf χ hbd hinj hdisj hcov))

theorem attHomeo_apply (p : TauCeti.cellAttachment (attPhi f hf χ hbd)) :
    attHomeo f hf χ hbd hinj hdisj hcov p = attLift f hf χ hbd p := rfl

/-- The arrow isomorphism from the categorical attachment to `f`. -/
def attArrowIso : Arrow.mk (TauCeti.cellAttachmentIncl (attPhi f hf χ hbd)) ≅
    Arrow.mk (TopCat.ofHom f) :=
  Arrow.isoMk (Iso.refl _) (TopCat.isoOfHomeo (attHomeo f hf χ hbd hinj hdisj hcov)) (by
    ext x
    exact (attLift_incl f hf χ hbd x).symm)

/-- **One-cell attachment recognized from point-set data.** -/
def oneCellAttachCells : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell m) (TopCat.ofHom f) :=
  (TauCeti.cellAttachmentAttachCells (attPhi f hf χ hbd)).ofArrowIso
    (attArrowIso f hf χ hbd hinj hdisj hcov)

theorem oneCellAttachCells_ι :
    (oneCellAttachCells f hf χ hbd hinj hdisj hcov).ι = PUnit.{u + 1} := rfl

/-- The characteristic map of the attached cell is `χ` (read through the radial disk model). -/
theorem oneCellAttachCells_cell_apply (i : (oneCellAttachCells f hf χ hbd hinj hdisj hcov).ι)
    (x : TopCat.disk.{u} m) :
    (oneCellAttachCells f hf χ hbd hinj hdisj hcov).cell i x =
      χ ((CWCat.diskHomeo.{u} m).symm x) :=
  attLift_cell f hf χ hbd i x

end OneCell

/-! ### Finiteness of the cells -/

/-- A categorical relative CW complex with finitely many cells at each stage and no cells from
stage `N` on has finitely many cells. -/
theorem finite_cells_of_bounded {X Y : TopCat.{u}} {f : X ⟶ Y}
    (c : TopCat.RelativeCWComplex.{u} f) (N : ℕ)
    (hN : ∀ (m : ℕ) (h : ¬ IsMax m), N ≤ m → IsEmpty (c.attachCells m h).ι)
    (hfin : ∀ (m : ℕ) (h : ¬ IsMax m), Finite (c.attachCells m h).ι) : Finite c.Cells := by
  have := fun m : Fin N => hfin m.1 (not_isMax _)
  let φ : c.Cells → Σ m : Fin N, (c.attachCells m.1 (not_isMax _)).ι := fun γ =>
    ⟨⟨γ.j, by
      by_contra h
      exact (hN γ.j γ.hj (not_lt.1 h)).false γ.k⟩, γ.k⟩
  refine Finite.of_injective φ ?_
  rintro ⟨j, hj, k⟩ ⟨j', hj', k'⟩ h
  simp only [φ, Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [heq_iff_eq] at h
  subst h
  rfl

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
