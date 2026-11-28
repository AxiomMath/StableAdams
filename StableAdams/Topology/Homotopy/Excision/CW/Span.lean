module

public import StableAdams.Topology.CWComplex.Classical.ReducedMappingCylinder.ExcisionTriad
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Excision for the actual pair inclusions of a CW span

In the setting (`A = E ⊆ B = S`
Hausdorff CW, `C = T` Hausdorff CW, `f : A → C` based cellular, zero-cell basepoints), if every
cell of `B` outside `A`, every non-basepoint cell of `A` and every non-basepoint cell of `C` has
dimension `≥ k`, `k ≥ 3`, then

* `inclPair_range`: the actual pair inclusion `(B, A) → (D̃, M_f)` (`inclPair`) is
  bijective on `π_j` for `3 ≤ j < 2k - 2` and surjective for `j = 2k - 2`;
* `inclPairD_range`: so is the actual pair inclusion `(B, A) → (D, C)`, `D = B ⊔_A C`
  (`inclPairD = collapse ∘ inclPair`, the collapse being bijective in all degrees).

The proof identifies `(B, A)` with the subcomplex pair `(subB, subA')` of `D̃` (through the
closed embedding `B → D̃`) and `(D̃, M_f)` with `(subB ∪ subM, subM)`, and applies the triad
excision `dtExcision`.
-/

open Set Topology Topology.RelCWComplex
open scoped unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl
  StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl.Cyl StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.CylCW StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [CWComplex S]
  {E : Subcomplex S}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [CWComplex T]
  (a₀ : ASub E) (f : C(ASub E, T))
  (j₀ : cell (E : Set X) 0) (hj₀ : aX a₀ ∈ openCell (C := (E : Set X)) 0 j₀)
  (hf : ∀ (n : ℕ) (a : ASub E), ((a : S) : X) ∈ (skeleton (E : Set X) n : Set X) →
    ((f a : T) : Y) ∈ (skeleton T n : Set Y))
  (i₀ : cell T 0) (hi₀ : ((f a₀ : T) : Y) ∈ openCell (C := T) 0 i₀)

/-- The sets of the triad. -/
abbrev PA : Set (Dt a₀ f) := letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; subA' a₀ f j₀ hj₀ hf i₀ hi₀
/-- The copy of `B`. -/
abbrev PB : Set (Dt a₀ f) := letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; subB a₀ f j₀ hj₀ hf i₀ hi₀
/-- The copy of `M_f`. -/
abbrev PM : Set (Dt a₀ f) := letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; subM a₀ f j₀ hj₀ hf i₀ hi₀
/-- The union. -/
abbrev PU : Set (Dt a₀ f) := letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  ((subB a₀ f j₀ hj₀ hf i₀ hi₀ ⊔ subM a₀ f j₀ hj₀ hf i₀ hi₀ :
    Subcomplex (univ : Set (Dt a₀ f))) : Set (Dt a₀ f))

lemma PU_eq : PU a₀ f j₀ hj₀ hf i₀ hi₀ = univ := by
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  change ((subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)) ∪ subM a₀ f j₀ hj₀ hf i₀ hi₀) = univ
  exact subB_union_subM a₀ f j₀ hj₀ hf i₀ hi₀

lemma inB_mem_PB (b : S) : Pushout.inB (inc0 a₀ f) b ∈ PB a₀ f j₀ hj₀ hf i₀ hi₀ := by
  change _ ∈ (letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
  rw [coe_subB]; exact mem_range_self b

lemma inB_mem_PA (a : ASub E) : Pushout.inB (inc0 a₀ f) a.1 ∈ PA a₀ f j₀ hj₀ hf i₀ hi₀ := by
  change _ ∈ (letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; (subA' a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
  rw [coe_subA']
  exact ⟨inc0 a₀ f a, mem_range_self _, (Pushout.inB_eq_inX a).symm⟩

lemma PA_sub_PB : PA a₀ f j₀ hj₀ hf i₀ hi₀ ⊆ PB a₀ f j₀ hj₀ hf i₀ hi₀ :=
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  SetLike.coe_subset_coe.2 (subA'_le_subB a₀ f j₀ hj₀ hf i₀ hi₀)

lemma PA_sub_PM : PA a₀ f j₀ hj₀ hf i₀ hi₀ ⊆ PM a₀ f j₀ hj₀ hf i₀ hi₀ :=
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  SetLike.coe_subset_coe.2 (subA'_le_subM a₀ f j₀ hj₀ hf i₀ hi₀)

lemma PM_eq : PM a₀ f j₀ hj₀ hf i₀ hi₀ = subDt a₀ f := by
  change (letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; (subM a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f))) = _
  exact coe_subM a₀ f j₀ hj₀ hf i₀ hi₀

lemma PB_eq : PB a₀ f j₀ hj₀ hf i₀ hi₀ = range (Pushout.inB (inc0 a₀ f)) := by
  change (letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f))) = _
  exact coe_subB a₀ f j₀ hj₀ hf i₀ hi₀

/-- The basepoint `[a₀] ∈ A ⊆ D̃`. -/
abbrev p₀ : Dt a₀ f := Pushout.inB (inc0 a₀ f) (a₀ : S)

/-- `(B, A) → (subB, subA')`, `b ↦ [b]`. -/
def ι₁ : BasedPairMap (ASub E) (rel (PA a₀ f j₀ hj₀ hf i₀ hi₀) (PB a₀ f j₀ hj₀ hf i₀ hi₀)) a₀
    (bp (PA_sub_PB a₀ f j₀ hj₀ hf i₀ hi₀) (p₀ a₀ f) (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀)) where
  toContinuousMap := ⟨fun b => ⟨Pushout.inB (inc0 a₀ f) b, inB_mem_PB a₀ f j₀ hj₀ hf i₀ hi₀ b⟩,
    (Pushout.inB (inc0 a₀ f)).continuous.subtype_mk _⟩
  mapsTo' := fun b hb => inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ ⟨b, hb⟩
  map_basepoint' := rfl

/-- `B ≃ₜ range (B → D̃)`. -/
def eB : S ≃ₜ range (Pushout.inB (inc0 a₀ f)) :=
  (isClosedEmbedding_inB_Dt a₀ f).isEmbedding.toHomeomorph

lemma eB_symm_inB (b : S) : (eB a₀ f).symm ⟨Pushout.inB (inc0 a₀ f) b, mem_range_self b⟩ = b :=
  IsEmbedding.toHomeomorph_symm_apply _ b

/-- The inverse `(subB, subA') → (B, A)`. -/
def ι₁inv : BasedPairMap (rel (PA a₀ f j₀ hj₀ hf i₀ hi₀) (PB a₀ f j₀ hj₀ hf i₀ hi₀)) (ASub E)
    (bp (PA_sub_PB a₀ f j₀ hj₀ hf i₀ hi₀) (p₀ a₀ f) (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀)) a₀ where
  toContinuousMap := ⟨fun z => (eB a₀ f).symm ⟨z.1, PB_eq a₀ f j₀ hj₀ hf i₀ hi₀ ▸ z.2⟩,
    (eB a₀ f).symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  mapsTo' := by
    rintro ⟨_z, hzB⟩ hz
    change _z ∈ (letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀;
      (subA' a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f))) at hz
    rw [coe_subA'] at hz
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hz
    change ((eB a₀ f).symm ⟨Pushout.inX (inc0 a₀ f) (inc0 a₀ f a), _⟩ : S) ∈ ASub E
    have : (⟨Pushout.inX (inc0 a₀ f) (inc0 a₀ f a), PB_eq a₀ f j₀ hj₀ hf i₀ hi₀ ▸ hzB⟩ :
        range (Pushout.inB (inc0 a₀ f))) = ⟨Pushout.inB (inc0 a₀ f) a.1, mem_range_self _⟩ :=
      Subtype.ext (Pushout.inB_eq_inX a).symm
    rw [this, eB_symm_inB]
    exact a.2
  map_basepoint' := eB_symm_inB a₀ f a₀.1

lemma ι₁inv_comp_ι₁ : (ι₁inv a₀ f j₀ hj₀ hf i₀ hi₀).comp (ι₁ a₀ f j₀ hj₀ hf i₀ hi₀) =
    BasedPairMap.id := by
  apply BasedPairMap.ext; ext b
  exact congrArg Subtype.val (eB_symm_inB a₀ f b)

lemma ι₁_comp_ι₁inv : (ι₁ a₀ f j₀ hj₀ hf i₀ hi₀).comp (ι₁inv a₀ f j₀ hj₀ hf i₀ hi₀) =
    BasedPairMap.id := by
  apply BasedPairMap.ext; ext z
  change Pushout.inB (inc0 a₀ f) ((eB a₀ f).symm ⟨z.1, _⟩) = z.1
  have := congrArg Subtype.val ((eB a₀ f).apply_symm_apply ⟨z.1, PB_eq a₀ f j₀ hj₀ hf i₀ hi₀ ▸ z.2⟩)
  exact this

theorem p₀_eq_ptDt : p₀ a₀ f = (ptDt a₀ f : Dt a₀ f) := (inclPair a₀ f).map_basepoint'

/-- `(subB ∪ subM, subM) → (D̃, M_f)`, the identity. -/
def ι₂ : BasedPairMap (rel (PM a₀ f j₀ hj₀ hf i₀ hi₀) (PU a₀ f j₀ hj₀ hf i₀ hi₀)) (subDt a₀ f)
    (bp (subset_union_right.trans (subset_of_eq rfl) : PM a₀ f j₀ hj₀ hf i₀ hi₀ ⊆ PU a₀ f j₀ hj₀ hf i₀ hi₀)
      (p₀ a₀ f) (PA_sub_PM a₀ f j₀ hj₀ hf i₀ hi₀ (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀)))
    (ptDt a₀ f) where
  toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo' := fun z hz => PM_eq a₀ f j₀ hj₀ hf i₀ hi₀ ▸ hz
  map_basepoint' := p₀_eq_ptDt a₀ f

/-- The inverse `(D̃, M_f) → (subB ∪ subM, subM)`. -/
def ι₂inv : BasedPairMap (subDt a₀ f) (rel (PM a₀ f j₀ hj₀ hf i₀ hi₀) (PU a₀ f j₀ hj₀ hf i₀ hi₀))
    (ptDt a₀ f)
    (bp (subset_union_right.trans (subset_of_eq rfl) : PM a₀ f j₀ hj₀ hf i₀ hi₀ ⊆ PU a₀ f j₀ hj₀ hf i₀ hi₀)
      (p₀ a₀ f) (PA_sub_PM a₀ f j₀ hj₀ hf i₀ hi₀ (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀))) where
  toContinuousMap := ⟨fun x => ⟨x, PU_eq a₀ f j₀ hj₀ hf i₀ hi₀ ▸ mem_univ x⟩,
    continuous_id.subtype_mk _⟩
  mapsTo' := fun x hx => (PM_eq a₀ f j₀ hj₀ hf i₀ hi₀).symm ▸ hx
  map_basepoint' := Subtype.ext (p₀_eq_ptDt a₀ f).symm

lemma ι₂inv_comp_ι₂ : (ι₂inv a₀ f j₀ hj₀ hf i₀ hi₀).comp (ι₂ a₀ f j₀ hj₀ hf i₀ hi₀) =
    BasedPairMap.id := by
  apply BasedPairMap.ext; ext z; exact rfl

lemma ι₂_comp_ι₂inv : (ι₂ a₀ f j₀ hj₀ hf i₀ hi₀).comp (ι₂inv a₀ f j₀ hj₀ hf i₀ hi₀) =
    BasedPairMap.id := by
  apply BasedPairMap.ext; ext z; exact rfl

/-- The triad inclusion. -/
abbrev inclT : BasedPairMap (rel (PA a₀ f j₀ hj₀ hf i₀ hi₀) (PB a₀ f j₀ hj₀ hf i₀ hi₀))
    (rel (PM a₀ f j₀ hj₀ hf i₀ hi₀) (PU a₀ f j₀ hj₀ hf i₀ hi₀))
    (bp (PA_sub_PB a₀ f j₀ hj₀ hf i₀ hi₀) (p₀ a₀ f) (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀))
    (bp (subset_union_right.trans (subset_of_eq rfl) : PM a₀ f j₀ hj₀ hf i₀ hi₀ ⊆ PU a₀ f j₀ hj₀ hf i₀ hi₀)
      (p₀ a₀ f) (PA_sub_PM a₀ f j₀ hj₀ hf i₀ hi₀ (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀))) :=
  incl (PA_sub_PB a₀ f j₀ hj₀ hf i₀ hi₀) subset_union_right subset_union_left
    (PA_sub_PM a₀ f j₀ hj₀ hf i₀ hi₀) (p₀ a₀ f) (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀)

/-- **The actual pair inclusion factors through the triad, literally.** -/
theorem inclPair_eq : inclPair a₀ f =
    (ι₂ a₀ f j₀ hj₀ hf i₀ hi₀).comp ((inclT a₀ f j₀ hj₀ hf i₀ hi₀).comp
      (ι₁ a₀ f j₀ hj₀ hf i₀ hi₀)) := by
  apply BasedPairMap.ext; ext b; rfl

theorem bij_comp3 {α β γ δ : Type*} {g₁ : α → β} {g₂ : β → γ} {g₃ : γ → δ}
    (h₁ : Function.Bijective g₁) (h₂ : Function.Bijective g₂) (h₃ : Function.Bijective g₃) :
    Function.Bijective (g₃ ∘ g₂ ∘ g₁) := h₃.comp (h₂.comp h₁)

include j₀ hj₀ hf i₀ hi₀ in
/-- **Excision range of the actual pair inclusion `(B, A) → (D̃, M_f)`.** -/
theorem inclPair_range (k : ℕ) (hk : 3 ≤ k)
    (hBk : ∀ (n : ℕ) (c : cell S n), c ∉ E.I n → k ≤ n)
    (hA0 : ∀ j : cell (E : Set X) 0, openCell (C := (E : Set X)) 0 j = {aX a₀})
    (hAk : ∀ (n : ℕ) (_j : cell (E : Set X) n), n ≠ 0 → k ≤ n)
    (hC0 : ∀ j : cell T 0, openCell (C := T) 0 j = {((f a₀ : T) : Y)})
    (hCk : ∀ (n : ℕ) (_j : cell T n), n ≠ 0 → k ≤ n) :
    (∀ n : ℕ, n + 3 < 2 * k - 2 →
      Function.Bijective (RelHomotopyGroup.mapHom (n + 1) (inclPair a₀ f))) ∧
    (∀ n : ℕ, n + 3 = 2 * k - 2 →
      Function.Surjective (RelHomotopyGroup.mapHom (n + 1) (inclPair a₀ f))) := by
  obtain ⟨E1, E2⟩ := dtExcision a₀ f j₀ hj₀ hf i₀ hi₀ k hk hBk hA0 hAk hC0 hCk (p₀ a₀ f)
    (inB_mem_PA a₀ f j₀ hj₀ hf i₀ hi₀ a₀)
  have hfac : ∀ n, RelHomotopyGroup.mapHom (n + 1) (inclPair a₀ f) =
      (RelHomotopyGroup.mapHom (n + 1) (ι₂ a₀ f j₀ hj₀ hf i₀ hi₀)).comp
        ((RelHomotopyGroup.mapHom (n + 1) (inclT a₀ f j₀ hj₀ hf i₀ hi₀)).comp
          (RelHomotopyGroup.mapHom (n + 1) (ι₁ a₀ f j₀ hj₀ hf i₀ hi₀))) := by
    intro n
    rw [RelHomotopyGroup.mapHom_comp, RelHomotopyGroup.mapHom_comp, ← inclPair_eq]
  have b1 : ∀ n, Function.Bijective (RelHomotopyGroup.mapHom (n + 1) (ι₁ a₀ f j₀ hj₀ hf i₀ hi₀)) :=
    fun n => mapHom_bijective_of_inverse _ _ (ι₁inv_comp_ι₁ a₀ f j₀ hj₀ hf i₀ hi₀)
      (ι₁_comp_ι₁inv a₀ f j₀ hj₀ hf i₀ hi₀) _
  have b2 : ∀ n, Function.Bijective (RelHomotopyGroup.mapHom (n + 1) (ι₂ a₀ f j₀ hj₀ hf i₀ hi₀)) :=
    fun n => mapHom_bijective_of_inverse _ _ (ι₂inv_comp_ι₂ a₀ f j₀ hj₀ hf i₀ hi₀)
      (ι₂_comp_ι₂inv a₀ f j₀ hj₀ hf i₀ hi₀) _
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hfac, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact bij_comp3 (b1 n) (E1 n (by omega)) (b2 n)
  · rw [hfac, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact (b2 n).2.comp ((E2 n (by omega)).comp (b1 n).2)

include j₀ hj₀ hf i₀ hi₀ in
/-- **Excision range of the actual pair inclusion `(B, A) → (D, C)`**, `D = B ⊔_A C`. -/
theorem inclPairD_range (k : ℕ) (hk : 3 ≤ k)
    (hBk : ∀ (n : ℕ) (c : cell S n), c ∉ E.I n → k ≤ n)
    (hA0 : ∀ j : cell (E : Set X) 0, openCell (C := (E : Set X)) 0 j = {aX a₀})
    (hAk : ∀ (n : ℕ) (_j : cell (E : Set X) n), n ≠ 0 → k ≤ n)
    (hC0 : ∀ j : cell T 0, openCell (C := T) 0 j = {((f a₀ : T) : Y)})
    (hCk : ∀ (n : ℕ) (_j : cell T n), n ≠ 0 → k ≤ n) :
    (∀ n : ℕ, n + 3 < 2 * k - 2 →
      Function.Bijective (RelHomotopyGroup.mapHom (n + 1) (inclPairD a₀ f))) ∧
    (∀ n : ℕ, n + 3 = 2 * k - 2 →
      Function.Surjective (RelHomotopyGroup.mapHom (n + 1) (inclPairD a₀ f))) := by
  obtain ⟨E1, E2⟩ := inclPair_range a₀ f j₀ hj₀ hf i₀ hi₀ k hk hBk hA0 hAk hC0 hCk
  have hc := collapse_relative_bijective a₀ f (subcomplex_isClosedHEP E)
  have hfac : ∀ n, RelHomotopyGroup.mapHom (n + 1) (inclPairD a₀ f) =
      (RelHomotopyGroup.mapHom (n + 1) (collapsePair a₀ f)).comp
        (RelHomotopyGroup.mapHom (n + 1) (inclPair a₀ f)) := by
    intro n
    rw [RelHomotopyGroup.mapHom_comp, collapsePair_comp_inclPair]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hfac, MonoidHom.coe_comp]; exact (hc n).comp (E1 n hn)
  · rw [hfac, MonoidHom.coe_comp]; exact (hc n).2.comp (E2 n hn)

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
