module

public import StableAdams.Topology.CWComplex.Abstract.HomotopyPushout
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Point-set input for the relative homology of a CW attachment

For categorical relative CW pairs `j_i : A_i → B_i` and maps `a_i : A_i → X`, let
`M = X ∪_{A × 0} (A × I) ∪_{A × 1} B` be the double mapping cylinder (`DoubleCyl`) and
`N = X ∪ A × I ⊂ M` the cylinder. This file constructs, on the actual quotient topology:

* the open set `W = B ∪ A × (1/2, 1]` (`dcW`) and an open set `O = X ∪ A × [0, 1)` (`dcO`) with
  `M ∖ W ⊆ O ⊆ N`, so that `int W ∪ int N = M` (`dc_interior_union`), the excision input;
* the stretch homotopy `r_t : M → M`, `[p, s] ↦ [p, min (s (1 + t)) 1]`, fixed on `X` and `B`
  (`dcStretch`), preserving `W` and `N`, with `r_0 = 1`, and `r_1` carrying `W` into `B`;
* the retraction `ρ : W → Σ i, B_i` (`dcRetr`), continuous on the open subspace `W` by two
  open-subspace quotient restrictions, with `ρ ∘ (B → W) = 1` and `B ∘ ρ = r_1` on `W`.
-/

open CategoryTheory Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.AttachRelHom

/-! ### Continuity on open subsets of a pushout -/

section PushoutContinuity

variable {B : Type*} {X : Type*} [TopologicalSpace B] [TopologicalSpace X] {Z : Type*}
  [TopologicalSpace Z]

/-- A function on a sum is continuous on an open set when it is so on both pieces. -/
theorem continuousOn_sum_of_isOpen {S : Set (B ⊕ X)} (hS : IsOpen S) {F : B ⊕ X → Z}
    (hB : ContinuousOn (F ∘ Sum.inl) (Sum.inl ⁻¹' S))
    (hX : ContinuousOn (F ∘ Sum.inr) (Sum.inr ⁻¹' S)) : ContinuousOn F S := by
  refine hS.continuousOn_iff.2 ?_
  rintro (b | x) hs
  · have h := hB.continuousAt ((hS.preimage continuous_inl).mem_nhds hs)
    exact (IsOpenEmbedding.inl.isInducing.continuousAt_iff' (by
      exact IsOpenEmbedding.inl.isOpen_range.mem_nhds ⟨b, rfl⟩)).1 h
  · have h := hX.continuousAt ((hS.preimage continuous_inr).mem_nhds hs)
    exact (IsOpenEmbedding.inr.isInducing.continuousAt_iff' (by
      exact IsOpenEmbedding.inr.isOpen_range.mem_nhds ⟨x, rfl⟩)).1 h

variable {A : Set B} {f : C(A, X)}

/-- **Ordinary continuity on an open subspace of a pushout** (open-subspace quotient
restriction): a function on `B ⊔_A X` is continuous on an open set `W` when its restrictions to
`B` and `X` are continuous on the preimages of `W`. -/
theorem pushout_continuousOn_of {W : Set (Pushout f)} (hW : IsOpen W) {F : Pushout f → Z}
    (hB : ContinuousOn (fun b => F (Pushout.inB f b)) (Pushout.inB f ⁻¹' W))
    (hX : ContinuousOn (fun x => F (Pushout.inX f x)) (Pushout.inX f ⁻¹' W)) :
    ContinuousOn F W := by
  have hq := (Pushout.isQuotientMap_mk (f := f)).restrictPreimage_isOpen hW
  rw [continuousOn_iff_continuous_domRestrict]
  refine hq.continuous_iff.2 ?_
  have h2 : ContinuousOn (F ∘ Pushout.mk) (Pushout.mk ⁻¹' W) :=
    continuousOn_sum_of_isOpen (hW.preimage Pushout.isQuotientMap_mk.continuous) hB hX
  rw [continuousOn_iff_continuous_domRestrict] at h2
  exact h2

end PushoutContinuity

/-! ### The stretch of the unit interval -/

/-- `st t s = min (s (1 + t)) 1`. -/
def st (t s : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) * (1 + t))

theorem continuous_st : Continuous fun q : I × I => st q.1 q.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem st_zero_right (t : I) : st t 0 = 0 := by
  apply Subtype.ext
  simp [st]

theorem st_one_right (t : I) : st t 1 = 1 := by
  apply Subtype.ext
  rw [st, projIcc_of_right_le]
  · rfl
  · have := t.2.1
    simp only [Icc.coe_one, one_mul]
    linarith

theorem st_zero_left (s : I) : st 0 s = s := by
  apply Subtype.ext
  rw [st, Icc.coe_zero, add_zero, mul_one, projIcc_val]

theorem st_one_left {s : I} (hs : (1 / 2 : ℝ) < s) : st 1 s = 1 := by
  apply Subtype.ext
  rw [st, projIcc_of_right_le]
  · rfl
  · simp only [Icc.coe_one]
    linarith

theorem lt_st {s : I} (hs : (1 / 2 : ℝ) < s) (t : I) : (1 / 2 : ℝ) < st t s := by
  rw [st, coe_projIcc]
  have h1 := s.2.2
  have h2 := s.2.1
  have h3 := t.2.1
  refine lt_of_lt_of_le hs (le_max_of_le_right (le_min h1 ?_))
  nlinarith

/-! ### The open sets -/

section Sets

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

/-- Every point of `catBase` is `j_i z`, and the attaching map sends it to `cylTop a i z`. -/
theorem catSigmaAttach_cylTop_cases (b : catBase j) :
    ∃ (i : ι) (z : A i), b.1 = ⟨i, j i z⟩ ∧
      catSigmaAttach hj (cylTop a) b = cylTop a i z := by
  refine ⟨((catBaseHomeo hj).symm b).1, ((catBaseHomeo hj).symm b).2, ?_, rfl⟩
  exact (congrArg Subtype.val ((catBaseHomeo hj).apply_symm_apply b)).symm

/-- The open cylinder part `A × (1/2, 1]` of `N`. -/
def cylV : Set (Cyl a) :=
  Pushout.mkSet {p : (Σ i, A i) × I | (1 / 2 : ℝ) < p.2} (∅ : Set X) (by
    rintro ⟨⟨p, s⟩, hs⟩
    change s = 0 at hs
    subst hs
    simp)

/-- The cylinder part `A × [0, 1)` together with `X`. -/
def cylO : Set (Cyl a) :=
  Pushout.mkSet {p : (Σ i, A i) × I | (p.2 : ℝ) < 1} (univ : Set X) (by
    rintro ⟨⟨p, s⟩, hs⟩
    change s = 0 at hs
    subst hs
    simp)

theorem mem_cylV_pt (p : Σ i, A i) (s : I) : cylPt a p s ∈ cylV a ↔ (1 / 2 : ℝ) < s := Iff.rfl

theorem notMem_cylV_inX (x : X) : Pushout.inX (cylBotMap a) x ∉ cylV a := fun h => h

theorem cylTop_mem_cylV (i : ι) (z : A i) : cylTop a i z ∈ cylV a := by
  change (1 / 2 : ℝ) < ((1 : I) : ℝ)
  norm_num

theorem cylTop_notMem_cylO (i : ι) (z : A i) : cylTop a i z ∉ cylO a := by
  change ¬ ((1 : I) : ℝ) < 1
  simp

/-- **The open set** `W = B ∪ A × (1/2, 1]` of the double mapping cylinder. -/
def dcW : Set (DoubleCyl c a) :=
  Pushout.mkSet (univ : Set (Σ i, B i)) (cylV a) (by
    intro b
    obtain ⟨i, z, -, h⟩ := catSigmaAttach_cylTop_cases c a b
    rw [h]
    exact ⟨fun _ => cylTop_mem_cylV a i z, fun _ => trivial⟩)

/-- **The open set** `O = X ∪ A × [0, 1)` of the double mapping cylinder. -/
def dcO : Set (DoubleCyl c a) :=
  Pushout.mkSet (∅ : Set (Σ i, B i)) (cylO a) (by
    intro b
    obtain ⟨i, z, -, h⟩ := catSigmaAttach_cylTop_cases c a b
    rw [h]
    exact ⟨fun h => h.elim, fun h => cylTop_notMem_cylO a i z h⟩)

/-- The cylinder `N ⊂ M`, as a subset. -/
abbrev dcN : Set (DoubleCyl c a) := range (dcInN c a)

theorem isOpen_cylV : IsOpen (cylV a) :=
  Pushout.isOpen_mkSet _ (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    isOpen_empty

theorem isOpen_cylO : IsOpen (cylO a) :=
  Pushout.isOpen_mkSet _ (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    isOpen_univ

theorem isOpen_dcW : IsOpen (dcW c a) :=
  Pushout.isOpen_mkSet _ isOpen_univ (isOpen_cylV a)

theorem isOpen_dcO : IsOpen (dcO c a) :=
  Pushout.isOpen_mkSet _ isOpen_empty (isOpen_cylO a)

theorem mem_dcW_inX (n : Cyl a) : Pushout.inX _ n ∈ dcW c a ↔ n ∈ cylV a := Iff.rfl

theorem dcO_subset_dcN : dcO c a ⊆ dcN c a := by
  intro p hp
  induction p using Pushout.ind with
  | hB b => exact hp.elim
  | hX n => exact ⟨n, rfl⟩

theorem compl_dcW_subset_dcO : (dcW c a)ᶜ ⊆ dcO c a := by
  intro p hp
  induction p using Pushout.ind with
  | hB b => exact (hp trivial).elim
  | hX n =>
    change n ∈ cylO a
    change n ∉ cylV a at hp
    induction n using Pushout.ind with
    | hB p =>
      change ¬ (1 / 2 : ℝ) < p.2 at hp
      change (p.2 : ℝ) < 1
      linarith
    | hX x => trivial

/-- **The excision cover**: `int W ∪ int N = M`. -/
theorem dc_interior_union : interior (dcW c a) ∪ interior (dcN c a) = univ := by
  refine eq_univ_of_forall fun p => ?_
  by_cases hp : p ∈ dcW c a
  · exact Or.inl ((isOpen_dcW c a).interior_eq.symm ▸ hp)
  · exact Or.inr (interior_mono (dcO_subset_dcN c a)
      ((isOpen_dcO c a).interior_eq.symm ▸ compl_dcW_subset_dcO c a hp))

end Sets

/-! ### The stretch homotopy -/

section Stretch

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

theorem cylStretch_compat (t : I) (s : cylBot A) :
    Pushout.inB (cylBotMap a) (s.1.1, st t s.1.2) =
      Pushout.inX (cylBotMap a) (cylBotMap a s) := by
  obtain ⟨⟨p, s⟩, hs⟩ := s
  change s = 0 at hs
  subst hs
  change cylPt a p (st t 0) = _
  rw [st_zero_right]
  exact cylPt_zero a p

/-- The stretch `N × I → N`, `[p, s] ↦ [p, st t s]`, fixed on `X`. -/
def cylStretch : C(Cyl a × I, Cyl a) :=
  ⟨fun q => Pushout.desc (fun p => Pushout.inB (cylBotMap a) (p.1, st q.2 p.2))
      (Pushout.inX (cylBotMap a)) (cylStretch_compat a q.2) q.1,
    Pushout.continuous_prod_of
      ((Pushout.inB (cylBotMap a)).continuous.comp (continuous_fst.fst.prodMk
        (continuous_st.comp (continuous_snd.prodMk continuous_fst.snd))))
      ((Pushout.inX (cylBotMap a)).continuous.comp continuous_fst)⟩

theorem cylStretch_pt (p : Σ i, A i) (s t : I) :
    cylStretch a (cylPt a p s, t) = cylPt a p (st t s) := rfl

theorem cylStretch_top (i : ι) (z : A i) (t : I) :
    cylStretch a (cylTop a i z, t) = cylTop a i z := by
  change cylPt a ⟨i, z⟩ (st t 1) = cylPt a ⟨i, z⟩ 1
  rw [st_one_right]

theorem dcStretch_compat (t : I) (b : catBase j) :
    Pushout.inB (catSigmaAttach hj (cylTop a)) b.1 =
      Pushout.inX (catSigmaAttach hj (cylTop a))
        (cylStretch a (catSigmaAttach hj (cylTop a) b, t)) := by
  rw [Pushout.inB_eq_inX b]
  obtain ⟨i, z, -, h⟩ := catSigmaAttach_cylTop_cases c a b
  rw [h, cylStretch_top]

/-- **The stretch homotopy** `M × I → M`: `[p, s] ↦ [p, min (s (1 + t)) 1]` on the cylinder, fixed
on `X` and on `B`. -/
def dcStretch : C(DoubleCyl c a × I, DoubleCyl c a) :=
  ⟨fun q => Pushout.desc (fun b => Pushout.inB (catSigmaAttach hj (cylTop a)) b)
      (fun n => Pushout.inX (catSigmaAttach hj (cylTop a)) (cylStretch a (n, q.2)))
      (dcStretch_compat c a q.2) q.1,
    Pushout.continuous_prod_of
      ((Pushout.inB (catSigmaAttach hj (cylTop a))).continuous.comp continuous_fst)
      ((Pushout.inX (catSigmaAttach hj (cylTop a))).continuous.comp (cylStretch a).continuous)⟩

theorem dcStretch_inB (b : Σ i, B i) (t : I) :
    dcStretch c a (Pushout.inB _ b, t) = Pushout.inB _ b := rfl

theorem dcStretch_inX (n : Cyl a) (t : I) :
    dcStretch c a (Pushout.inX _ n, t) = Pushout.inX _ (cylStretch a (n, t)) := rfl

theorem dcStretch_zero (m : DoubleCyl c a) : dcStretch c a (m, 0) = m := by
  induction m using Pushout.ind with
  | hB b => rfl
  | hX n =>
    rw [dcStretch_inX]
    congr 1
    induction n using Pushout.ind with
    | hB p =>
      change cylPt a p.1 (st 0 p.2) = cylPt a p.1 p.2
      rw [st_zero_left]
    | hX x => rfl

theorem dcStretch_mem_dcW {m : DoubleCyl c a} (hm : m ∈ dcW c a) (t : I) :
    dcStretch c a (m, t) ∈ dcW c a := by
  induction m using Pushout.ind with
  | hB b => trivial
  | hX n =>
    rw [dcStretch_inX, mem_dcW_inX]
    rw [mem_dcW_inX] at hm
    induction n using Pushout.ind with
    | hB p => exact lt_st hm t
    | hX x => exact (notMem_cylV_inX a x hm).elim

theorem dcStretch_mem_dcN {m : DoubleCyl c a} (hm : m ∈ dcN c a) (t : I) :
    dcStretch c a (m, t) ∈ dcN c a := by
  obtain ⟨n, rfl⟩ := hm
  exact ⟨_, (dcStretch_inX c a n t).symm⟩

end Stretch

/-! ### The retraction of `W` onto `B` -/

section Retraction

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

/-- The sliding retraction on the cylinder, valued in `B ⊕ X`: `[p, s] ↦ j p` for `s > 1/2`. -/
def cylRetrB (j : ∀ i, A i ⟶ B i) (a : ∀ i, C(A i, X)) : Cyl a → (Σ i, B i) ⊕ X :=
  Pushout.desc (fun p => if (1 / 2 : ℝ) < p.2 then Sum.inl ⟨p.1.1, j p.1.1 p.1.2⟩
      else Sum.inr (a p.1.1 p.1.2)) Sum.inr (by
    rintro ⟨⟨p, s⟩, hs⟩
    change s = 0 at hs
    subst hs
    simp only [Icc.coe_zero]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by norm_num))]
    rfl)

/-- The sliding retraction on `M`, valued in `B ⊕ X`; it takes values in `B` on `W`. -/
def dcRetrB : DoubleCyl c a → (Σ i, B i) ⊕ X :=
  Pushout.desc Sum.inl (cylRetrB j a) (by
    intro b
    obtain ⟨i, z, hb, h⟩ := catSigmaAttach_cylTop_cases c a b
    rw [h, hb]
    change _ = if (1 / 2 : ℝ) < ((1 : I) : ℝ) then _ else _
    rw [ite_eq_left_iff.2 (fun h => absurd (by norm_num) h)]
    rfl)

theorem dcRetrB_inX_pt {p : (Σ i, A i) × I} (hs : (1 / 2 : ℝ) < p.2) :
    dcRetrB c a (Pushout.inX _ (Pushout.inB (cylBotMap a) p)) = Sum.inl ⟨p.1.1, j p.1.1 p.1.2⟩ := by
  change (if (1 / 2 : ℝ) < p.2 then _ else _) = _
  exact ite_eq_left_iff.2 (fun h => absurd hs h)

theorem dcRetrB_isLeft {m : DoubleCyl c a} (hm : m ∈ dcW c a) : (dcRetrB c a m).isLeft := by
  induction m using Pushout.ind with
  | hB b => rfl
  | hX n =>
    rw [mem_dcW_inX] at hm
    induction n using Pushout.ind with
    | hB p =>
      rw [dcRetrB_inX_pt c a (p := p) hm]
      rfl
    | hX x => exact (notMem_cylV_inX a x hm).elim

theorem continuousOn_dcRetrB : ContinuousOn (dcRetrB c a) (dcW c a) := by
  refine pushout_continuousOn_of (isOpen_dcW c a) continuous_inl.continuousOn ?_
  refine pushout_continuousOn_of ((isOpen_dcW c a).preimage (Pushout.inX _).continuous) ?_ ?_
  · have hc : Continuous (fun p : (Σ i, A i) × I =>
        (Sum.inl (⟨p.1.1, j p.1.1 p.1.2⟩ : Σ i, B i) : (Σ i, B i) ⊕ X)) :=
      continuous_inl.comp ((continuous_sigma fun i =>
        (@continuous_sigmaMk ι (fun k => B k) _ i).comp (j i).hom.continuous :
          Continuous (fun q : Σ i, A i => (⟨q.1, j q.1 q.2⟩ : Σ i, B i))).comp continuous_fst)
    refine hc.continuousOn.congr ?_
    intro p hp
    exact dcRetrB_inX_pt c a (p := p) hp
  · have : Pushout.inX (cylBotMap a) ⁻¹' (Pushout.inX (catSigmaAttach hj (cylTop a)) ⁻¹'
        dcW c a) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => notMem_cylV_inX a x hx
    rw [this]
    exact continuousOn_empty _

/-- **The retraction** `ρ : W → Σ i, B_i`, `ρ(b) = b`, `ρ[p, s] = j p` (`s > 1/2`). -/
def dcRetr : C(dcW c a, Σ i, B i) :=
  ⟨fun w => (dcRetrB c a w.1).getLeft (dcRetrB_isLeft c a w.2), by
    refine (IsEmbedding.inl : IsEmbedding (Sum.inl : (Σ i, B i) → (Σ i, B i) ⊕ X)).continuous_iff.2 ?_
    have h : (Sum.inl ∘ fun w : dcW c a => (dcRetrB c a w.1).getLeft (dcRetrB_isLeft c a w.2)) =
        (dcW c a).domRestrict (dcRetrB c a) := by
      funext w
      exact Sum.inl_getLeft _ _
    rw [h]
    exact (continuousOn_iff_continuous_domRestrict).1 (continuousOn_dcRetrB c a)⟩

theorem inl_dcRetr (w : dcW c a) : (Sum.inl (dcRetr c a w) : (Σ i, B i) ⊕ X) = dcRetrB c a w.1 :=
  Sum.inl_getLeft _ _

/-- The inclusion `Σ i, B_i → W`. -/
def dcCellW : C(Σ i, B i, dcW c a) :=
  ⟨fun b => ⟨Pushout.inB _ b, trivial⟩,
    (Pushout.inB (catSigmaAttach hj (cylTop a))).continuous.subtype_mk _⟩

theorem dcRetr_dcCellW (b : Σ i, B i) : dcRetr c a (dcCellW c a b) = b := rfl

theorem dcStretch_one {w : DoubleCyl c a} (hw : w ∈ dcW c a) :
    dcStretch c a (w, 1) = Pushout.inB _ (dcRetr c a ⟨w, hw⟩) := by
  have key : ∀ b : Σ i, B i, dcRetrB c a w = Sum.inl b →
      dcStretch c a (w, 1) = Pushout.inB _ b := by
    intro b hb
    induction w using Pushout.ind with
    | hB b' =>
      cases hb
      rfl
    | hX n =>
      rw [mem_dcW_inX] at hw
      induction n using Pushout.ind with
      | hB p =>
        rw [dcRetrB_inX_pt c a (p := p) hw] at hb
        cases hb
        rw [dcStretch_inX]
        change Pushout.inX _ (cylPt a p.1 (st 1 p.2)) = _
        rw [st_one_left hw]
        exact (catInCell_j hj (cylTop a) p.1.1 p.1.2).symm
      | hX x => exact (notMem_cylV_inX a x hw).elim
  exact key _ (inl_dcRetr c a ⟨w, hw⟩).symm

/-- On `W ∩ N`, the retraction lands in `Σ i, j_i(A_i)`. -/
theorem dcRetr_mem_range {w : dcW c a} (hw : w.1 ∈ dcN c a) :
    dcRetr c a w ∈ range (Sigma.map id fun i => (j i : A i → B i)) := by
  obtain ⟨w, hwW⟩ := w
  obtain ⟨n, rfl⟩ := hw
  have hn := hwW
  rw [mem_dcW_inX] at hn
  induction n using Pushout.ind with
  | hB p =>
    refine ⟨p.1, ?_⟩
    apply Sum.inl_injective
    rw [inl_dcRetr]
    exact (dcRetrB_inX_pt c a (p := p) hn).symm
  | hX x => exact (notMem_cylV_inX a x hn).elim

end Retraction

end StableAdams.ArithmeticFractureSquare.AttachRelHom
