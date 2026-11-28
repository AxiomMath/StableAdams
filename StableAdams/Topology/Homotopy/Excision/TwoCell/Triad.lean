module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
public import StableAdams.Topology.CWComplex.Classical.CellAttachmentTopology
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The two-cell triad and its comparison isomorphisms

Setting of `two-cell-relative-excision`: a space `A`, `B = A ∪_α ⊔_{k ∈ K} D^{r+1}`
(`hB : CellAttach A B`, cells of the inner product space `E`), `C = A ∪ D^{s+1}`
(`hC : CellAttach A C`, one cell of `F`), and `D = B ∪_A C` (an actual pushout square
`sq : IsPushout hB.j hC.j iB iC` in `TopCat`). The excision map is the actual pair inclusion
`e = iB : (B, A) → (D, C)` (`eMap`), the subspaces being the actual images `range hB.j`,
`range iC`.

* `attachDC`, `attachDB`: by pasting, `D` is the attachment of the `K`-cells to `C` and of the
  one cell to `B`; hence `D` is Hausdorff when `A` is (`t2Space_D`).
* For interior points `v k` of the first cells (punctures `P`) and `w` of the second cell
  (puncture `q`), the radial deformations identify `(D, C)` with `(D, D \ P)` (`vMap_bijective`)
  and `(B, A)` with `(D \ q, D \ (P ∪ q))` (`uMap_bijective`) on relative groups, through the
  pair five lemma; the two comparisons commute with `e` and the inclusion `wMap`
  (`vMap_comp_eMap`).
-/

open Set Metric Topology CategoryTheory Limits
open scoped unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Type u}
  {A B C D : TopCat.{u}}
  (hB : CellAttach (E := E) (K := K) A B) (hC : CellAttach (E := F) (K := PUnit.{u + 1}) A C)
  {iB : B ⟶ D} {iC : C ⟶ D} (sq : IsPushout hB.j hC.j iB iC)

/-- `D` as the attachment of the first cells to `C`. -/
def attachDC : CellAttach (E := E) (K := K) C D :=
  ⟨hB.α ≫ hC.j, hB.Φ ≫ iB, iC, hB.isPushout.paste_vert sq⟩

/-- `D` as the attachment of the second cell to `B`. -/
def attachDB : CellAttach (E := F) (K := PUnit.{u + 1}) B D :=
  ⟨hC.α ≫ hB.j, hC.Φ ≫ iC, iB, hC.isPushout.paste_vert sq.flip⟩

lemma attachDC_j : (attachDC hB hC sq).j = iC := rfl
lemma attachDB_j : (attachDB hB hC sq).j = iB := rfl
lemma attachDC_Φ (d : Disk E K) : (attachDC hB hC sq).Φ d = iB (hB.Φ d) := rfl
lemma attachDB_Φ (d : Disk F PUnit.{u + 1}) : (attachDB hB hC sq).Φ d = iC (hC.Φ d) := rfl

include hB hC sq in
lemma t2Space_D [T2Space A] : T2Space D := by
  have : T2Space B := hB.t2Space
  exact (attachDB hB hC sq).t2Space

include sq in
lemma sq_apply (a : A) : iB (hB.j a) = iC (hC.j a) :=
  ConcreteCategory.congr_hom sq.w a

/-- First open cells lie in the image of `B`. -/
lemma openCellDC_subset (k : K) : (attachDC hB hC sq).openCell k ⊆ range iB := by
  rintro _ ⟨d, -, rfl⟩; exact ⟨_, rfl⟩

/-- The second open cell lies in the image of `C`. -/
lemma openCellDB_subset (k : PUnit.{u + 1}) : (attachDB hB hC sq).openCell k ⊆ range iC := by
  rintro _ ⟨d, -, rfl⟩; exact ⟨_, rfl⟩

lemma range_Φ_DB_subset : range (attachDB hB hC sq).Φ ⊆ range iC := by
  rintro _ ⟨d, rfl⟩; exact ⟨_, rfl⟩

lemma openCellDC_disjoint_C (k : K) : Disjoint ((attachDC hB hC sq).openCell k) (range iC) :=
  (attachDC hB hC sq).openCell_disjoint_range_j k

lemma openCellDB_disjoint_B (k : PUnit.{u + 1}) :
    Disjoint ((attachDB hB hC sq).openCell k) (range iB) :=
  (attachDB hB hC sq).openCell_disjoint_range_j k

/-! ### The pair maps -/

variable (a₀ : A)

/-- The basepoint of `D`. -/
def d₀ : D := iC (hC.j a₀)

include sq in
lemma d₀_eq : d₀ hC a₀ (iC := iC) = iB (hB.j a₀) := (sq_apply hB hC sq a₀).symm

/-- **The excision map** `e = iB : (B, A) → (D, C)` (actual images of `A` and `C`). -/
def eMap : BasedPairMap (range hB.j) (range iC) ⟨hB.j a₀, a₀, rfl⟩ ⟨iC (hC.j a₀), _, rfl⟩ where
  toContinuousMap := iB.hom
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨hC.j a, (sq_apply hB hC sq a).symm⟩
  map_basepoint' := sq_apply hB hC sq a₀

variable {hB hC sq}

section Punct

variable (v : K → E) (hv : ∀ k, ‖v k‖ < 1) (w : PUnit.{u + 1} → F) (hw : ∀ k, ‖w k‖ < 1)

/-- The punctures `P` of the first cells, in `D`. -/
abbrev P := (attachDC hB hC sq).punct v hv

/-- The puncture `q` of the second cell, in `D`. -/
abbrev Q := (attachDB hB hC sq).punct w hw

lemma C_subset_compl_P : range iC ⊆ (P (sq := sq) v hv)ᶜ :=
  (attachDC hB hC sq).range_j_subset v hv

lemma B_subset_compl_Q : range iB ⊆ (Q (sq := sq) w hw)ᶜ :=
  (attachDB hB hC sq).range_j_subset w hw

lemma P_disjoint_C : Disjoint (P (sq := sq) v hv) (range iC) :=
  Set.disjoint_left.2 fun _ hz hC' => C_subset_compl_P v hv hC' hz

/-- The comparison `(D, C) → (D, D \ P)` (identity of `D`). -/
def vMap : BasedPairMap (range iC) (P (sq := sq) v hv)ᶜ ⟨iC (hC.j a₀), _, rfl⟩
    ⟨iC (hC.j a₀), C_subset_compl_P v hv ⟨_, rfl⟩⟩ where
  toContinuousMap := ContinuousMap.id D
  mapsTo' := fun _ hz => C_subset_compl_P v hv hz
  map_basepoint' := rfl

/-- The points of `D \ q` not in `P`. -/
def Pq : Set ((Q (sq := sq) w hw)ᶜ : Set D) := {z | (z : D) ∉ P (sq := sq) v hv}

/-- The basepoint of `D \ q`. -/
def dq : ((Q (sq := sq) w hw)ᶜ : Set D) := ⟨iB (hB.j a₀), B_subset_compl_Q w hw ⟨_, rfl⟩⟩

lemma dq_mem : dq (sq := sq) a₀ w hw ∈ Pq (sq := sq) v hv w hw := by
  change iB (hB.j a₀) ∉ _
  rw [← d₀_eq hB hC sq]
  exact C_subset_compl_P v hv ⟨_, rfl⟩

/-- The inclusion `(D \ q, D \ (P ∪ q)) → (D, D \ P)`. -/
def wMap : BasedPairMap (Pq (sq := sq) v hv w hw) (P (sq := sq) v hv)ᶜ
    ⟨dq a₀ w hw, dq_mem a₀ v hv w hw⟩ ⟨iC (hC.j a₀), C_subset_compl_P v hv ⟨_, rfl⟩⟩ where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo' := fun _ hz => hz
  map_basepoint' := d₀_eq hB hC sq a₀ |>.symm

lemma iB_not_mem_Q (b : B) : iB b ∉ Q (sq := sq) w hw := B_subset_compl_Q w hw ⟨b, rfl⟩

/-- The corestriction of `iB` to `D \ q`. -/
def iBq : C(B, ((Q (sq := sq) w hw)ᶜ : Set D)) :=
  ⟨fun b => ⟨iB b, iB_not_mem_Q w hw b⟩, iB.hom.continuous.subtype_mk _⟩

lemma iB_A_not_mem_P (a : A) : iB (hB.j a) ∉ P (sq := sq) v hv := by
  rw [sq_apply hB hC sq]
  exact C_subset_compl_P v hv ⟨_, rfl⟩

/-- The comparison `(B, A) → (D \ q, D \ (P ∪ q))` (corestriction of `iB`). -/
def uMap : BasedPairMap (range hB.j) (Pq (sq := sq) v hv w hw) ⟨hB.j a₀, a₀, rfl⟩
    ⟨dq a₀ w hw, dq_mem a₀ v hv w hw⟩ where
  toContinuousMap := iBq w hw
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    exact iB_A_not_mem_P v hv a
  map_basepoint' := rfl

/-- The comparisons commute with `e`: `v ∘ e = w ∘ u` (both are `iB`). -/
lemma vMap_comp_eMap :
    (vMap (sq := sq) a₀ v hv).comp (eMap hB hC sq a₀) =
      (wMap (sq := sq) a₀ v hv w hw).comp (uMap (sq := sq) a₀ v hv w hw) := by
  apply BasedPairMap.ext
  ext b
  rfl

end Punct

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell
