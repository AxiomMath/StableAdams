module

public import StableAdams.Topology.CWComplex.Classical.ReducedMappingCylinder.CWStructure
public import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
public import StableAdams.Topology.Homotopy.Excision.SubspacePair
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Homotopy.Excision.CW.HighCell
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The CW structure on `D̃ = B ∪_A M_f` and its excision triad

Setting: a Hausdorff CW complex `S` with a subcomplex `E`
(`A = E`, read in `B = S`), a Hausdorff CW complex `T` (`C = T`), a based cellular map
`f : A → C` with zero-cell basepoints, `M_f = Cyl a₀ f` with its CW structure `cylCW` and the
actual `D̃ = Dt a₀ f = B ∪_{A × 0} M_f`.

* `inc0` is a closed embedding (`isClosedEmbedding_inc0`), hence so is `B → D̃`
  (`isClosedEmbedding_inB_of`, for any pushout along a closed embedding);
* `dtCW`: `D̃` is the CW adjunction space `M_f ∪_{inc0} B` (`AdjCW`), with cells the cells
  of `M_f` and the cells of `B` not in `A`; the copies of `B`, `M_f` and `A` are subcomplexes
  `subB`, `subM`, `subA'` with `subB ∩ subM = subA'` and `subB ∪ subM = D̃`;
* `dtExcision`: if all non-basepoint cells of `B`, `C` (and so of `A`) have dimension `≥ k`,
  `k ≥ 3`, the high-cell theorem applies with `r = s = k - 1`.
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

/-! ### Pushouts along closed embeddings -/

section PushoutEmb

variable {B : Type u} [TopologicalSpace B] {A : Set B} {Z : Type u} [TopologicalSpace Z]
  {g : C(A, Z)}

theorem inB_injective_of (hg : Function.Injective g) : Function.Injective (Pushout.inB g) := by
  intro b b' h
  by_cases hb : b ∈ A
  · have h1 : Pushout.inB g b' = Pushout.inX g (g ⟨b, hb⟩) := h.symm.trans (Pushout.inB_eq_inX ⟨b, hb⟩)
    obtain ⟨hb', h2⟩ := Pushout.inB_eq_inX_iff.1 h1
    exact (congrArg Subtype.val (hg h2)).symm
  · exact Pushout.eq_of_inB_eq hb h

/-- **`B → B ⊔_A Z` is a closed embedding when `g : A → Z` is.** -/
theorem isClosedEmbedding_inB_of (hg : IsClosedEmbedding g) :
    IsClosedEmbedding (Pushout.inB g) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (Pushout.inB g).continuous
    (inB_injective_of hg.injective) ?_
  intro F hF
  rw [← Pushout.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  constructor
  · have : Sum.inl ⁻¹' (Pushout.mk ⁻¹' (Pushout.inB g '' F)) = F := by
      ext b
      change Pushout.inB g b ∈ Pushout.inB g '' F ↔ b ∈ F
      exact (inB_injective_of hg.injective).mem_set_image
    rw [this]; exact hF
  · have : Sum.inr ⁻¹' (Pushout.mk ⁻¹' (Pushout.inB g '' F)) = g '' (Subtype.val ⁻¹' F) := by
      ext z
      change Pushout.inX g z ∈ Pushout.inB g '' F ↔ _
      constructor
      · rintro ⟨b, hb, h⟩
        obtain ⟨hbA, rfl⟩ := Pushout.inB_eq_inX_iff.1 h
        exact ⟨⟨b, hbA⟩, hb, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.1, ha, Pushout.inB_eq_inX a⟩
    rw [this]
    exact hg.isClosedMap _ (hF.preimage continuous_subtype_val)

end PushoutEmb

/-! ### `inc0 : A → M_f` is a closed embedding -/

section Inc0

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [CWComplex S]
  {E : Subcomplex S}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [CWComplex T]
  (a₀ : ASub E) (f : C(ASub E, T))

theorem inCyl_of_mem_LCyl {p : ASub E × I} (hp : p ∈ LCyl a₀) :
    inCyl a₀ f p = inC a₀ f (f p.1) := by
  rcases hp with h | h
  · rw [show p = (p.1, 1) from Prod.ext rfl h, inCyl_one]
  · rw [show p = (a₀, p.2) from Prod.ext h rfl, inCyl_base]

theorem inc0_apply (a : ASub E) : inc0 a₀ f a = inCyl a₀ f (a, 0) := rfl

theorem inc0_injective : Function.Injective (inc0 a₀ f) := by
  intro a a' h
  rw [inc0_apply, inc0_apply] at h
  by_cases ha : a = a₀
  · by_cases ha' : a' = a₀
    · rw [ha, ha']
    · have hp : (a', (0 : I)) ∉ LCyl a₀ := by
        rintro (h1 | h1)
        · exact absurd (congrArg Subtype.val (h1 : (0 : I) = 1)) (by norm_num)
        · exact ha' h1
      exact congrArg Prod.fst (inCyl_eq_of_notMem a₀ f hp h)
  · have hp : (a, (0 : I)) ∉ LCyl a₀ := by
      rintro (h1 | h1)
      · exact absurd (congrArg Subtype.val (h1 : (0 : I) = 1)) (by norm_num)
      · exact ha h1
    exact (congrArg Prod.fst (inCyl_eq_of_notMem a₀ f hp h.symm)).symm

theorem isClosed_LCyl : IsClosed (LCyl a₀) :=
  (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_fst continuous_const)

/-- **The incoming copy `inc0 : A → M_f` is a closed embedding.** -/
theorem isClosedEmbedding_inc0 : IsClosedEmbedding (inc0 a₀ f) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (inc0 a₀ f).continuous
    (inc0_injective a₀ f) ?_
  intro G hG
  rw [← Cyl.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  constructor
  · apply Set.Subsingleton.isClosed
    rintro c ⟨g, hg, hc⟩ c' ⟨g', hg', hc'⟩
    have key : ∀ (c : T) (g : ASub E), inc0 a₀ f g = Cyl.mk (Sum.inl c) → c = f a₀ := by
      intro c g h
      change inCyl a₀ f (g, 0) = inC a₀ f c at h
      have hL : (g, (0 : I)) ∈ LCyl a₀ := by
        by_contra hL; exact inCyl_ne_inC a₀ f hL c h
      have hg0 : g = a₀ := by
        rcases hL with h1 | h1
        · exact absurd (congrArg Subtype.val (h1 : (0 : I) = 1)) (by norm_num)
        · exact h1
      rw [hg0, inCyl_base] at h
      exact (inC_injective a₀ f h).symm
    exact (key c g hc).trans (key c' g' hc').symm
  · have : Sum.inr ⁻¹' (Cyl.mk ⁻¹' (inc0 a₀ f '' G)) =
        G ×ˢ {0} ∪ ({p | p ∈ LCyl a₀ ∧ f p.1 = f a₀} ∩ {_p | a₀ ∈ G}) := by
      ext ⟨a, t⟩
      change inCyl a₀ f (a, t) ∈ inc0 a₀ f '' G ↔ _
      constructor
      · rintro ⟨g, hg, h⟩
        rw [inc0_apply] at h
        by_cases hga : g = a₀
        · subst hga
          right
          rw [inCyl_base] at h
          have hL : (a, t) ∈ LCyl g := by
            by_contra hL; exact inCyl_ne_inC g f hL _ h.symm
          refine ⟨⟨hL, ?_⟩, hg⟩
          rw [inCyl_of_mem_LCyl g f hL] at h
          exact (inC_injective g f h).symm
        · have hp : (g, (0 : I)) ∉ LCyl a₀ := by
            rintro (h1 | h1)
            · exact absurd (congrArg Subtype.val (h1 : (0 : I) = 1)) (by norm_num)
            · exact hga h1
          have := inCyl_eq_of_notMem a₀ f hp h.symm
          rw [this]
          exact Or.inl ⟨hg, rfl⟩
      · rintro (⟨hg, ht⟩ | ⟨⟨hL, hf⟩, h0⟩)
        · change t = 0 at ht
          subst ht
          exact ⟨a, hg, rfl⟩
        · refine ⟨a₀, h0, ?_⟩
          change inCyl a₀ f (a₀, 0) = inCyl a₀ f (a, t)
          rw [inCyl_base, inCyl_of_mem_LCyl a₀ f hL]
          exact congrArg _ hf.symm
    rw [this]
    refine (hG.prod isClosed_singleton).union (IsClosed.inter ?_ ?_)
    · exact (isClosed_LCyl a₀).inter (isClosed_eq (f.continuous.comp continuous_fst)
        continuous_const)
    · by_cases h0 : a₀ ∈ G
      · simp only [h0, ofPred_true, isClosed_univ]
      · simp only [h0, ofPred_false, isClosed_empty]

/-- **`B → D̃` is a closed embedding.** -/
theorem isClosedEmbedding_inB_Dt : IsClosedEmbedding (Pushout.inB (inc0 a₀ f)) :=
  isClosedEmbedding_inB_of (isClosedEmbedding_inc0 a₀ f)

end Inc0

/-! ### The adjunction presentation of `D̃` -/

section DtAdj

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [CWComplex S]
  {E : Subcomplex S}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [CWComplex T]
  (a₀ : ASub E) (f : C(ASub E, T))

open Classical in
/-- Reading a point of `X` in `S` (the basepoint off `S`). -/
def toS (x : X) : S := if h : x ∈ S then ⟨x, h⟩ else (a₀ : S)

lemma toS_of_mem {x : X} (h : x ∈ S) : toS a₀ x = ⟨x, h⟩ := by simp only [toS, h, ↓reduceDIte]

lemma toS_coe (b : S) : toS a₀ (b : X) = b := toS_of_mem a₀ b.2

lemma continuousOn_toS : ContinuousOn (toS a₀) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : S.domRestrict (toS a₀) = fun x => x := by
    funext x; exact toS_of_mem a₀ x.2
  rw [this]; exact continuous_id

lemma toS_eq_toA {x : X} (hx : x ∈ (E : Set X)) : toS a₀ x = (toA a₀ x : S) := by
  apply Subtype.ext
  rw [toS_of_mem a₀ (E.subset_complex hx), toA_val a₀ hx]

/-- `S → D̃`. -/
def dK (x : X) : Dt a₀ f := Pushout.inB (inc0 a₀ f) (toS a₀ x)

/-- `M_f → D̃`. -/
def dC (m : Cyl a₀ f) : Dt a₀ f := Pushout.inX (inc0 a₀ f) m

/-- The gluing map `x ↦ [x, 0]` on `E`. -/
def dφ (x : X) : Cyl a₀ f := inc0 a₀ f (toA a₀ x)

variable (j₀ : cell (E : Set X) 0) (hj₀ : aX a₀ ∈ openCell (C := (E : Set X)) 0 j₀)
  (hf : ∀ (n : ℕ) (a : ASub E), ((a : S) : X) ∈ (skeleton (E : Set X) n : Set X) →
    ((f a : T) : Y) ∈ (skeleton T n : Set Y))

include j₀ hj₀ hf in
theorem dIsAdjunction : letI := cylCW a₀ f j₀ hj₀ hf
    ReducedCylinderCWStructure.AdjCW.IsAdjunction (K := S) (Cs := (univ : Set (Cyl a₀ f))) E (dφ a₀ f) (dK a₀ f)
      (dC a₀ f) := by
  letI := cylCW a₀ f j₀ hj₀ hf
  exact
  { contK := (Pushout.inB (inc0 a₀ f)).continuous.comp_continuousOn (continuousOn_toS a₀)
    contC := (Pushout.inX (inc0 a₀ f)).continuous.continuousOn
    contφ := (inc0 a₀ f).continuous.comp_continuousOn (continuousOn_toA a₀)
    mapsφ := fun _ _ => mem_univ _
    glue := by
      intro x hx
      change Pushout.inB (inc0 a₀ f) (toS a₀ x) = Pushout.inX (inc0 a₀ f) (inc0 a₀ f (toA a₀ x))
      rw [toS_eq_toA a₀ hx]
      exact Pushout.inB_eq_inX _
    injC := Pushout.inX_injective.injOn
    injK := by
      rintro x ⟨hxS, hxE⟩ y ⟨hyS, hyE⟩ h
      have h' : toS a₀ x = toS a₀ y :=
        Pushout.eq_of_inB_eq (by rw [toS_of_mem a₀ hxS]; exact hxE) h
      rw [toS_of_mem a₀ hxS, toS_of_mem a₀ hyS] at h'
      exact congrArg Subtype.val h'
    disj := by
      rintro x ⟨hxS, hxE⟩ m - h
      obtain ⟨hA, -⟩ := Pushout.inB_eq_inX_iff.1 h
      rw [toS_of_mem a₀ hxS] at hA
      exact hxE hA
    cover := by
      intro q
      induction q using Pushout.ind with
      | hB b => exact Or.inl ⟨b, b.2, congrArg _ (toS_coe a₀ b)⟩
      | hX m => exact Or.inr ⟨m, mem_univ _, rfl⟩
    closed := by
      intro F hK hC
      rw [← Pushout.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
      constructor
      · have : Sum.inl ⁻¹' (Pushout.mk ⁻¹' F) = Subtype.val ⁻¹' (dK a₀ f ⁻¹' F ∩ S) := by
          ext b
          change Pushout.inB (inc0 a₀ f) b ∈ F ↔ dK a₀ f b.1 ∈ F ∧ b.1 ∈ S
          rw [dK, toS_coe]
          exact ⟨fun h => ⟨h, b.2⟩, fun h => h.1⟩
        rw [this]
        exact hK.preimage continuous_subtype_val
      · have : Sum.inr ⁻¹' (Pushout.mk ⁻¹' F) = dC a₀ f ⁻¹' F ∩ univ := by
          rw [inter_univ]; rfl
        rw [this]; exact hC }

variable (i₀ : cell T 0) (hi₀ : ((f a₀ : T) : Y) ∈ openCell (C := T) 0 i₀)

include j₀ hj₀ hf hi₀ in
theorem dIsCellular : letI := cylCW a₀ f j₀ hj₀ hf
    haveI := t2Space_cyl a₀ f j₀ hj₀
    ReducedCylinderCWStructure.AdjCW.IsCellularOn (K := S) (L := E) (dφ a₀ f) (univ : Set (Cyl a₀ f)) := by
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  intro n j hj x hx
  let jE : cell (E : Set X) n := ⟨j, hj⟩
  have hxE : x ∈ closedCell (C := (E : Set X)) n jE := hx
  by_cases hc : (Sum.inl (jE, false) : ProdCell (E : Set X) n) ∈ (LSub a₀ j₀ hj₀).I n
  · rcases (mem_LSub_I a₀ j₀ hj₀ _).1 hc with hk | hb
    · exact absurd hk (by simp [kind])
    · have hn : n = 0 := congrArg Sigma.fst hb
      subst hn
      have hjj : jE = j₀ := eq_of_heq (Sigma.mk.inj_iff.1 hb).2
      rw [hjj, closedCell_j₀ a₀ j₀ hj₀, mem_singleton_iff] at hxE
      subst hxE
      have h1 : dφ a₀ f (aX a₀) = πC a₀ f ((f a₀ : T) : Y) := by
        change inc0 a₀ f (toA a₀ (aX a₀)) = _
        rw [toA_coe, inc0_apply, inCyl_base, πC_mem a₀ f (f a₀).2]
      rw [h1]
      have h2 : πC a₀ f ((f a₀ : T) : Y) ∈ closedCell (C := (univ : Set (Cyl a₀ f))) 0
          (Sum.inl i₀ : ReducedCylinderCWStructure.AdjCW.QCell T (LSub a₀ j₀ hj₀) 0) := by
        rw [ReducedCylinderCWStructure.AdjCW.closedCell_cwComplex_inl]
        exact mem_image_of_mem _ (openCell_subset_closedCell _ _ hi₀)
      exact closedCell_subset_skeleton _ _ h2
  · have h2 : dφ a₀ f x ∈ closedCell (C := (univ : Set (Cyl a₀ f))) n
        (Sum.inr ⟨Sum.inl (jE, false), hc⟩ : ReducedCylinderCWStructure.AdjCW.QCell T (LSub a₀ j₀ hj₀) n) := by
      rw [ReducedCylinderCWStructure.AdjCW.closedCell_cwComplex_inr]
      refine ⟨(x, 0), ?_, ?_⟩
      · rw [closedCell_prod_inl]
        exact ⟨hxE, rfl⟩
      · rfl
    exact closedCell_subset_skeleton _ _ h2

end DtAdj

/-! ### The CW structure on `D̃` and the excision triad -/

section DtTriad

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [CWComplex S]
  {E : Subcomplex S}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [CWComplex T]
  (a₀ : ASub E) (f : C(ASub E, T))
  (j₀ : cell (E : Set X) 0) (hj₀ : aX a₀ ∈ openCell (C := (E : Set X)) 0 j₀)
  (hf : ∀ (n : ℕ) (a : ASub E), ((a : S) : X) ∈ (skeleton (E : Set X) n : Set X) →
    ((f a : T) : Y) ∈ (skeleton T n : Set Y))
  (i₀ : cell T 0) (hi₀ : ((f a₀ : T) : Y) ∈ openCell (C := T) 0 i₀)

include j₀ hj₀ in
/-- **`D̃` is Hausdorff.** -/
theorem t2Space_Dt : T2Space (Dt a₀ f) := by
  haveI := t2Space_cyl a₀ f j₀ hj₀
  exact Pushout.t2Space_pushout (subcomplex_isClosedHEP E)

/-- **The CW structure on `D̃ = M_f ∪_{inc0} B`**: the cells of `M_f` and the cells of `B` not in
`A`. -/
@[instance_reducible]
def dtCW : CWComplex (univ : Set (Dt a₀ f)) :=
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  ReducedCylinderCWStructure.AdjCW.cwComplex (dIsAdjunction a₀ f j₀ hj₀ hf) (dIsCellular a₀ f j₀ hj₀ hf i₀ hi₀)

variable (S) in
/-- The whole complex `S` as a subcomplex. -/
def topS : Subcomplex S := skeleton S ⊤

lemma coe_topS : (topS S : Set X) = S := by rw [topS, skeleton_top]

/-- The whole complex `M_f` as a subcomplex. -/
def topM : letI := cylCW a₀ f j₀ hj₀ hf; Subcomplex (univ : Set (Cyl a₀ f)) :=
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  skeleton (univ : Set (Cyl a₀ f)) ⊤

lemma coe_topM : letI := cylCW a₀ f j₀ hj₀ hf
    (topM a₀ f j₀ hj₀ hf : Set (Cyl a₀ f)) = univ := by
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  rw [topM, skeleton_top]

lemma dφ_mem_subA {x : X} (_hx : x ∈ (E : Set X)) :
    letI := cylCW a₀ f j₀ hj₀ hf
    dφ a₀ f x ∈ (subA a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Cyl a₀ f)) := by
  rw [coe_subA]; exact mem_range_self _

/-- **The copy of `B` in `D̃`.** -/
def subB : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; Subcomplex (univ : Set (Dt a₀ f)) :=
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  ReducedCylinderCWStructure.AdjCW.imageSubcomplex (dIsAdjunction a₀ f j₀ hj₀ hf) (dIsCellular a₀ f j₀ hj₀ hf i₀ hi₀)
    (topS S) (subA a₀ f j₀ hj₀ hf i₀ hi₀) (fun _ hx => dφ_mem_subA a₀ f j₀ hj₀ hf i₀ hi₀ hx.2)

/-- **The copy of `M_f` in `D̃`.** -/
def subM : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; Subcomplex (univ : Set (Dt a₀ f)) :=
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  ReducedCylinderCWStructure.AdjCW.imageSubcomplex (dIsAdjunction a₀ f j₀ hj₀ hf) (dIsCellular a₀ f j₀ hj₀ hf i₀ hi₀)
    E (topM a₀ f j₀ hj₀ hf) (fun _ _ => by rw [coe_topM]; exact mem_univ _)

/-- **The copy of `A` in `D̃`.** -/
def subA' : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀; Subcomplex (univ : Set (Dt a₀ f)) :=
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  ReducedCylinderCWStructure.AdjCW.imageSubcomplex (dIsAdjunction a₀ f j₀ hj₀ hf) (dIsCellular a₀ f j₀ hj₀ hf i₀ hi₀)
    E (subA a₀ f j₀ hj₀ hf i₀ hi₀) (fun _ hx => dφ_mem_subA a₀ f j₀ hj₀ hf i₀ hi₀ hx.1)

lemma dK_mem {x : X} (hx : x ∈ (E : Set X)) : dK a₀ f x = dC a₀ f (dφ a₀ f x) := by
  change Pushout.inB (inc0 a₀ f) (toS a₀ x) = Pushout.inX (inc0 a₀ f) (inc0 a₀ f (toA a₀ x))
  rw [toS_eq_toA a₀ hx]
  exact Pushout.inB_eq_inX _

lemma coe_subB : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)) = range (Pushout.inB (inc0 a₀ f)) := by
  change dK a₀ f '' (topS S : Set X) ∪ dC a₀ f '' (subA a₀ f j₀ hj₀ hf i₀ hi₀ : Set _) = _
  rw [coe_topS, coe_subA]
  apply Subset.antisymm
  · rintro _ (⟨x, -, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact mem_range_self _
    · exact ⟨a.1, Pushout.inB_eq_inX a⟩
  · rintro _ ⟨b, rfl⟩
    exact Or.inl ⟨b.1, b.2, congrArg _ (toS_coe a₀ b)⟩

lemma coe_subM : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    (subM a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)) = subDt a₀ f := by
  change dK a₀ f '' (E : Set X) ∪ dC a₀ f '' (topM a₀ f j₀ hj₀ hf : Set _) = _
  rw [coe_topM]
  apply Subset.antisymm
  · rintro _ (⟨x, hx, rfl⟩ | ⟨m, -, rfl⟩)
    · rw [dK_mem a₀ f hx]; exact mem_range_self _
    · exact mem_range_self _
  · rintro _ ⟨m, rfl⟩
    exact Or.inr ⟨m, mem_univ _, rfl⟩

lemma coe_subA' : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    (subA' a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)) =
      Pushout.inX (inc0 a₀ f) '' range (inc0 a₀ f) := by
  change dK a₀ f '' (E : Set X) ∪ dC a₀ f '' (subA a₀ f j₀ hj₀ hf i₀ hi₀ : Set _) = _
  rw [coe_subA]
  apply Subset.antisymm
  · rintro _ (⟨x, hx, rfl⟩ | ⟨m, hm, rfl⟩)
    · rw [dK_mem a₀ f hx]; exact mem_image_of_mem _ (mem_range_self _)
    · exact mem_image_of_mem _ hm
  · rintro _ ⟨m, hm, rfl⟩
    exact Or.inr ⟨m, hm, rfl⟩

lemma subB_inter_subM : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)) ∩ subM a₀ f j₀ hj₀ hf i₀ hi₀ =
      subA' a₀ f j₀ hj₀ hf i₀ hi₀ := by
  rw [coe_subB, coe_subM, coe_subA']
  apply Subset.antisymm
  · rintro _ ⟨⟨b, rfl⟩, ⟨m, hm⟩⟩
    obtain ⟨hb, rfl⟩ := Pushout.inB_eq_inX_iff.1 hm.symm
    exact ⟨_, mem_range_self _, hm⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨a.1, Pushout.inB_eq_inX a⟩, mem_range_self _⟩

lemma subB_union_subM : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)) ∪ subM a₀ f j₀ hj₀ hf i₀ hi₀ = univ := by
  rw [coe_subB, coe_subM]
  refine eq_univ_of_forall fun q => ?_
  induction q using Pushout.ind with
  | hB b => exact Or.inl (mem_range_self _)
  | hX m => exact Or.inr (mem_range_self _)

lemma subA'_le_subB : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    subA' a₀ f j₀ hj₀ hf i₀ hi₀ ≤ subB a₀ f j₀ hj₀ hf i₀ hi₀ := by
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  rw [← SetLike.coe_subset_coe, ← subB_inter_subM]
  exact inter_subset_left

lemma subA'_le_subM : letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    subA' a₀ f j₀ hj₀ hf i₀ hi₀ ≤ subM a₀ f j₀ hj₀ hf i₀ hi₀ := by
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  rw [← SetLike.coe_subset_coe, ← subB_inter_subM]
  exact inter_subset_right

end DtTriad

/-! ### Excision for the triad -/

section DtExcision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [CWComplex S]
  {E : Subcomplex S}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [CWComplex T]
  (a₀ : ASub E) (f : C(ASub E, T))
  (j₀ : cell (E : Set X) 0) (hj₀ : aX a₀ ∈ openCell (C := (E : Set X)) 0 j₀)
  (hf : ∀ (n : ℕ) (a : ASub E), ((a : S) : X) ∈ (skeleton (E : Set X) n : Set X) →
    ((f a : T) : Y) ∈ (skeleton T n : Set Y))
  (i₀ : cell T 0) (hi₀ : ((f a₀ : T) : Y) ∈ openCell (C := T) 0 i₀)
  (k : ℕ)

theorem dt_hdimB (hk1 : 1 ≤ k) (hBk : ∀ (n : ℕ) (c : cell S n), c ∉ E.I n → k ≤ n) :
    letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    ∀ (n : ℕ) (i : cell (univ : Set (Dt a₀ f)) n), i ∈ (subB a₀ f j₀ hj₀ hf i₀ hi₀).I n →
      i ∉ (subA' a₀ f j₀ hj₀ hf i₀ hi₀).I n → k - 1 + 1 ≤ n := by
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  intro n i hi hi'
  rcases i with c | c
  · exact absurd hi hi'
  · have := hBk n c.1 c.2
    omega

theorem dt_hdimC (hk1 : 1 ≤ k)
    (hA0 : ∀ j : cell (E : Set X) 0, openCell (C := (E : Set X)) 0 j = {aX a₀})
    (hAk : ∀ (n : ℕ) (_j : cell (E : Set X) n), n ≠ 0 → k ≤ n)
    (hC0 : ∀ j : cell T 0, openCell (C := T) 0 j = {((f a₀ : T) : Y)})
    (hCk : ∀ (n : ℕ) (_j : cell T n), n ≠ 0 → k ≤ n) :
    letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    ∀ (n : ℕ) (i : cell (univ : Set (Dt a₀ f)) n), i ∈ (subM a₀ f j₀ hj₀ hf i₀ hi₀).I n →
      i ∉ (subA' a₀ f j₀ hj₀ hf i₀ hi₀).I n → k - 1 + 1 ≤ n := by
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  intro n i hi hi'
  rcases i with c | c
  · have hc : ¬ openCell n c ⊆ (subA a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Cyl a₀ f)) := by
      intro hsub
      apply hi'
      by_contra hc'
      obtain ⟨x, hx⟩ := openCell_nonempty (C := (univ : Set (Cyl a₀ f))) n c
      exact (Subcomplex.disjoint_openCell_subcomplex_of_not_mem
        (subA a₀ f j₀ hj₀ hf i₀ hi₀) hc').le_bot ⟨hx, hsub hx⟩
    have := relative_cells_ge a₀ f j₀ hj₀ hf i₀ hi₀ k hA0 hAk hC0 hCk n c hc
    omega
  · exact absurd hi c.2

/-- **Excision in the CW triad `(D̃; B, M_f)`** (high-cell theorem, `r = s = k - 1`). -/
theorem dtExcision (hk : 3 ≤ k) (hBk : ∀ (n : ℕ) (c : cell S n), c ∉ E.I n → k ≤ n)
    (hA0 : ∀ j : cell (E : Set X) 0, openCell (C := (E : Set X)) 0 j = {aX a₀})
    (hAk : ∀ (n : ℕ) (j : cell (E : Set X) n), n ≠ 0 → k ≤ n)
    (hC0 : ∀ j : cell T 0, openCell (C := T) 0 j = {((f a₀ : T) : Y)})
    (hCk : ∀ (n : ℕ) (j : cell T n), n ≠ 0 → k ≤ n)
    (p : Dt a₀ f) (hp : p ∈ (letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀;
      (subA' a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))) :
    letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
    (∀ n : ℕ, n + 3 < (k - 1) + (k - 1) → Function.Bijective (RelHomotopyGroup.mapHom (n + 1)
        (incl (P := (subA' a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
          (Q := (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
          (P' := (subM a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
          (Q' := ((subB a₀ f j₀ hj₀ hf i₀ hi₀ ⊔ subM a₀ f j₀ hj₀ hf i₀ hi₀ :
            Subcomplex (univ : Set (Dt a₀ f))) : Set (Dt a₀ f)))
          (SetLike.coe_subset_coe.2 (subA'_le_subB a₀ f j₀ hj₀ hf i₀ hi₀))
          subset_union_right subset_union_left
          (SetLike.coe_subset_coe.2 (subA'_le_subM a₀ f j₀ hj₀ hf i₀ hi₀)) p hp))) ∧
      ∀ n : ℕ, n + 3 = (k - 1) + (k - 1) → Function.Surjective (RelHomotopyGroup.mapHom (n + 1)
        (incl (P := (subA' a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
          (Q := (subB a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
          (P' := (subM a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Dt a₀ f)))
          (Q' := ((subB a₀ f j₀ hj₀ hf i₀ hi₀ ⊔ subM a₀ f j₀ hj₀ hf i₀ hi₀ :
            Subcomplex (univ : Set (Dt a₀ f))) : Set (Dt a₀ f)))
          (SetLike.coe_subset_coe.2 (subA'_le_subB a₀ f j₀ hj₀ hf i₀ hi₀))
          subset_union_right subset_union_left
          (SetLike.coe_subset_coe.2 (subA'_le_subM a₀ f j₀ hj₀ hf i₀ hi₀)) p hp)) := by
  letI := dtCW a₀ f j₀ hj₀ hf i₀ hi₀
  haveI := t2Space_Dt a₀ f j₀ hj₀
  exact highCellRelativeExcision_cw _ _ _ (subA'_le_subB a₀ f j₀ hj₀ hf i₀ hi₀)
    (subA'_le_subM a₀ f j₀ hj₀ hf i₀ hi₀) (subB_inter_subM a₀ f j₀ hj₀ hf i₀ hi₀)
    (by omega) (by omega) (dt_hdimB a₀ f j₀ hj₀ hf i₀ hi₀ k (by omega) hBk)
    (dt_hdimC a₀ f j₀ hj₀ hf i₀ hi₀ k (by omega) hA0 hAk hC0 hCk) p hp

end DtExcision

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
