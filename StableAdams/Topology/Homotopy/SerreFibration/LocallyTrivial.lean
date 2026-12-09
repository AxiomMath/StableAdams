module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.FiberBundle.Trivialization
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence

@[expose] public section

/-!
# Locally trivial maps are Serre fibrations

* `isCubicalWeakEquivalence_toUnit_of_contractible`: a contractible space is weakly contractible
  (the map to a point is a cubical weak homotopy equivalence); every map `∂I^k → X` extends over
  `I^k` by coning along a contraction.
* `isSerreFibration_of_locallyTrivial`: if every point of `B` lies in the base set of a
  `Trivialization F p`, then `p` is a Serre fibration. No paracompactness or CW assumption on `B`.
  The proof subdivides the cube by the Lebesgue number of the trivializing cover, one coordinate at
  a time, and lifts box by box relative to a union of lower faces; on a single box mapped into one
  trivializing base set, the lift extends the fiber coordinate along the corner retraction
  `x ↦ x - (min_{i ∈ S} (x_i - a_i)) · 1_S` of the box onto the union of its lower faces in `S`.
-/

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.PathModels Bundle

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### Contractible spaces are weakly contractible -/

theorem mem_cubeBoundary_of_dev_eq {k : ℕ} {x : Cube k} (hx : dev x = 1 / 2) :
    x ∈ cubeBoundary k := by
  by_contra h
  simp only [cubeBoundary, mem_ofPred_eq, not_exists, not_or] at h
  have hlt : dev x < 1 / 2 := by
    unfold dev
    rw [dist_pi_lt_iff (by norm_num)]
    intro i
    rw [dist_half, abs_lt]
    have h0 : (x i : ℝ) ≠ 0 := fun h' => (h i).1 (Subtype.ext h')
    have h1 : (x i : ℝ) ≠ 1 := fun h' => (h i).2 (Subtype.ext h')
    have h0' := lt_of_le_of_ne (x i).2.1 (Ne.symm h0)
    have h1' := lt_of_le_of_ne (x i).2.2 h1
    constructor <;> linarith
  linarith

/-- Away from the center, the first coordinate of `capRet` is the radial projection to `∂I^k`. -/
theorem capRet_fst_mem_cubeBoundary {k : ℕ} {w : Cube k} (hw : 1 / 4 ≤ dev w) :
    (capRet k w).1 ∈ cubeBoundary k := by
  apply mem_cubeBoundary_of_dev_eq
  have hd : 0 < dev w := by linarith
  have hmax : max (dev w) (1 / 4) = dev w := max_eq_left hw
  have hcoe : ∀ i, ((capRet k w).1 i : ℝ) = 1 / 2 + ((w i : ℝ) - 1 / 2) / (2 * dev w) := by
    intro i
    simp only [capRet, ContinuousMap.coe_mk, hmax]
    have hab := abs_le_dev w i
    have hq : |((w i : ℝ) - 1 / 2) / (2 * dev w)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * dev w), div_le_iff₀ (by linarith)]
      linarith
    rw [abs_le] at hq
    exact coe_projI (by linarith) (by linarith)
  have := dev_scale (w := (capRet k w).1) (x := w) (c := 1 / (2 * dev w)) (by positivity)
    fun i => by rw [hcoe]; ring
  rw [this]; field_simp

theorem capRet_snd_of_dev_le {k : ℕ} {w : Cube k} (hw : dev w ≤ 1 / 4) : (capRet k w).2 = 1 := by
  simp only [capRet, ContinuousMap.coe_mk]
  exact Subtype.ext (by
    simp only [projI, Set.projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 2 - 4 * dev w)]
    rfl)

/-- Coning along a contraction: every map `∂I^k → X` into a contractible space extends over
`I^k`. -/
theorem hasRLPSet_cubeBoundary_toUnit (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (k : ℕ) : HasRLPSet (cubeBoundary k) (ContinuousMap.const X ()) := by
  obtain ⟨c, ⟨Hc⟩⟩ := id_nullhomotopic X
  intro α h _
  let f : Cube k → X := fun w =>
    if hw : 1 / 4 ≤ dev w then Hc ((capRet k w).2, α ⟨(capRet k w).1, capRet_fst_mem_cubeBoundary hw⟩)
    else c
  have hT1 : ContinuousOn f {w | dev w ≤ 1 / 4} :=
    continuousOn_const.congr fun w (hw : dev w ≤ 1 / 4) => by
      simp only [f]
      split_ifs with h'
      · rw [capRet_snd_of_dev_le hw, Hc.apply_one]; rfl
      · rfl
  have hT2 : ContinuousOn f {w | 1 / 4 ≤ dev w} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ρ : C({w : Cube k | 1 / 4 ≤ dev w}, cubeBoundary k) :=
      ⟨fun w => ⟨(capRet k w).1, capRet_fst_mem_cubeBoundary w.2⟩,
        ((capRet k).continuous.fst.comp continuous_subtype_val).subtype_mk _⟩
    have : {w : Cube k | 1 / 4 ≤ dev w}.domRestrict f =
        fun w : {w : Cube k | 1 / 4 ≤ dev w} => Hc ((capRet k w).2, α (ρ w)) := by
      funext w
      simp only [domRestrict_apply, f]
      simp only [show 1 / 4 ≤ dev (w : Cube k) from w.2, ↓reduceDIte]; rfl
    rw [this]
    exact Hc.continuous.comp (((capRet k).continuous.snd.comp continuous_subtype_val).prodMk
      (α.continuous.comp ρ.continuous))
  have hcont : Continuous f := by
    rw [← continuousOn_univ]
    have hu : (univ : Set (Cube k)) = {w | dev w ≤ 1 / 4} ∪ {w | 1 / 4 ≤ dev w} := by
      ext w; simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]; exact le_total _ _
    rw [hu]
    exact hT1.union_of_isClosed hT2 (isClosed_le (continuous_dev k) continuous_const)
      (isClosed_le continuous_const (continuous_dev k))
  refine ⟨⟨f, hcont⟩, fun s => ?_, by ext⟩
  have hd := dev_of_mem_cubeBoundary s.2
  have hd' : 1 / 4 ≤ dev (s : Cube k) := by rw [hd]; norm_num
  show f s = α s
  simp only [f, dite_eq_left hd']
  have hr := capRet_of_mem_cubeBoundary s.2
  have : (⟨(capRet k s).1, capRet_fst_mem_cubeBoundary hd'⟩ : cubeBoundary k) = s :=
    Subtype.ext (congrArg Prod.fst hr)
  rw [this, hr, Hc.apply_zero]
  rfl

/-- **A contractible space is weakly contractible**: the map to a point is a cubical weak homotopy
equivalence. -/
theorem isCubicalWeakEquivalence_toUnit_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : IsCubicalWeakEquivalence (ContinuousMap.const X ()) :=
  ((hasRLPSet_cubeBoundary_iff _).1 (hasRLPSet_cubeBoundary_toUnit X)).2

/-! ### Boxes and lower faces -/

/-- The box `∏ [a_i, b_i]` inside `I^n`. -/
def cubeBox {n : ℕ} (a b : Fin n → ℝ) : Set (Cube n) := {x | ∀ i, a i ≤ x i ∧ (x i : ℝ) ≤ b i}

/-- The union of the lower faces `x_i = a_i`, `i ∈ S`, of the box `∏ [a_i, b_i]`. -/
def boxLower {n : ℕ} (a b : Fin n → ℝ) (S : Finset (Fin n)) : Set (Cube n) :=
  {x | x ∈ cubeBox a b ∧ ∃ i ∈ S, (x i : ℝ) = a i}

theorem isClosed_cubeBox {n : ℕ} (a b : Fin n → ℝ) : IsClosed (cubeBox a b) := by
  have : cubeBox a b = ⋂ i, ({x : Cube n | a i ≤ x i} ∩ {x | (x i : ℝ) ≤ b i}) := by
    ext x; simp [cubeBox]
  rw [this]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply i))).inter
      (isClosed_le (continuous_subtype_val.comp (continuous_apply i)) continuous_const)

theorem isClosed_boxLower {n : ℕ} (a b : Fin n → ℝ) (S : Finset (Fin n)) :
    IsClosed (boxLower a b S) := by
  have : boxLower a b S = cubeBox a b ∩ ⋃ i ∈ S, {x : Cube n | (x i : ℝ) = a i} := by
    ext x; simp [boxLower]
  rw [this]
  exact (isClosed_cubeBox a b).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_eq (continuous_subtype_val.comp (continuous_apply i)) continuous_const)

section Lifting

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- Every lifting problem for `H` on the box `∏ [a_i, b_i]` relative to a nonempty union of
lower faces is solvable. -/
def BoxSolvable (p : C(E, B)) {n : ℕ} (H : C(Cube n, B)) (a b : Fin n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∀ ℓ : Cube n → E, ContinuousOn ℓ (boxLower a b S) →
    (∀ x ∈ boxLower a b S, p (ℓ x) = H x) →
    ∃ L : Cube n → E, ContinuousOn L (cubeBox a b) ∧ (∀ x ∈ boxLower a b S, L x = ℓ x) ∧
      ∀ x ∈ cubeBox a b, p (L x) = H x

/-! ### The corner retraction -/

/-- `min_{i ∈ S} (x_i - a_i)`. -/
def cornerMin {n : ℕ} (a : Fin n → ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) (x : Cube n) : ℝ :=
  S.inf' hS fun i => (x i : ℝ) - a i

theorem continuous_cornerMin {n : ℕ} (a : Fin n → ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    Continuous (cornerMin a hS) :=
  Continuous.finset_inf'_apply hS fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).sub continuous_const

/-- The corner retraction `x ↦ x - (min_{i ∈ S} (x_i - a_i)) · 1_S` of a box onto the union of its
lower faces in `S`. -/
def cornerRet {n : ℕ} (a : Fin n → ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    C(Cube n, Cube n) :=
  ⟨fun x i => if i ∈ S then projI ((x i : ℝ) - cornerMin a hS x) else x i,
    continuous_pi fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact continuous_projI.comp ((continuous_subtype_val.comp (continuous_apply i)).sub
          (continuous_cornerMin a hS))
      · simp only [hi, ↓reduceIte]
        exact continuous_apply i⟩

section Corner

variable {n : ℕ} {a b : Fin n → ℝ} {S : Finset (Fin n)} (hS : S.Nonempty)

theorem cornerMin_nonneg {x : Cube n} (hx : x ∈ cubeBox a b) : 0 ≤ cornerMin a hS x :=
  Finset.le_inf' hS _ fun i _ => by linarith [(hx i).1]

theorem cornerMin_le {x : Cube n} {i : Fin n} (hi : i ∈ S) : cornerMin a hS x ≤ x i - a i :=
  Finset.inf'_le _ hi

theorem coe_cornerRet_of_mem {x : Cube n} (ha : ∀ i, 0 ≤ a i) (hx : x ∈ cubeBox a b) {i : Fin n}
    (hi : i ∈ S) : (cornerRet a hS x i : ℝ) = x i - cornerMin a hS x := by
  have h1 := cornerMin_le (a := a) hS (x := x) hi
  have h2 := cornerMin_nonneg hS hx
  simp only [cornerRet, ContinuousMap.coe_mk, hi, ↓reduceIte]
  exact coe_projI (by linarith [ha i]) (by linarith [(x i).2.2])

theorem cornerRet_of_notMem {x : Cube n} {i : Fin n} (hi : i ∉ S) : cornerRet a hS x i = x i := by
  simp only [cornerRet, ContinuousMap.coe_mk, hi, ↓reduceIte]

theorem cornerRet_mem (ha : ∀ i, 0 ≤ a i) {x : Cube n} (hx : x ∈ cubeBox a b) :
    cornerRet a hS x ∈ boxLower a b S := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ S
    · rw [coe_cornerRet_of_mem hS ha hx hi]
      have h1 := cornerMin_le (a := a) hS (x := x) hi
      have h2 := cornerMin_nonneg hS hx
      constructor <;> linarith [(hx i).2]
    · rw [cornerRet_of_notMem hS hi]; exact hx i
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hS fun i => (x i : ℝ) - a i
    refine ⟨i, hi, ?_⟩
    rw [coe_cornerRet_of_mem hS ha hx hi]
    simp only [cornerMin] at *
    rw [heq]; ring

theorem cornerRet_eq_self (ha : ∀ i, 0 ≤ a i) {x : Cube n} (hx : x ∈ boxLower a b S) :
    cornerRet a hS x = x := by
  obtain ⟨hxb, j, hj, hxj⟩ := hx
  have h0 : cornerMin a hS x = 0 :=
    le_antisymm ((cornerMin_le hS hj).trans (by rw [hxj, sub_self])) (cornerMin_nonneg hS hxb)
  funext i
  by_cases hi : i ∈ S
  · exact Subtype.ext (by rw [coe_cornerRet_of_mem hS ha hxb hi, h0, sub_zero])
  · exact cornerRet_of_notMem hS hi

end Corner

/-! ### Lifting over one trivializing box -/

variable {F : Type w} [TopologicalSpace F] {p : C(E, B)}

/-- A box mapped into the base set of one trivialization: lift by extending the fiber coordinate
along the corner retraction. -/
theorem boxSolvable_of_trivialization (e : Trivialization F p) {n : ℕ} (H : C(Cube n, B))
    {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hH : ∀ x ∈ cubeBox a b, H x ∈ e.baseSet) :
    BoxSolvable p H a b := by
  intro S hS ℓ hℓ hpℓ
  let r := cornerRet a hS
  have hrbox : ∀ x ∈ cubeBox a b, r x ∈ boxLower a b S := fun x hx => cornerRet_mem hS ha hx
  have hsrc : ∀ x ∈ cubeBox a b, ℓ (r x) ∈ e.source := fun x hx =>
    e.mem_source.2 (by rw [hpℓ _ (hrbox x hx)]; exact hH _ (hrbox x hx).1)
  refine ⟨fun x => e.toOpenPartialHomeomorph.symm (H x, (e (ℓ (r x))).2), ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun x => ℓ (r x)) (cubeBox a b) :=
      hℓ.comp r.continuous.continuousOn hrbox
    have h2 : ContinuousOn (fun x => e (ℓ (r x))) (cubeBox a b) :=
      e.toOpenPartialHomeomorph.continuousOn.comp h1 hsrc
    exact e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (H.continuous.continuousOn.prodMk (continuous_snd.comp_continuousOn h2))
      fun x hx => e.mem_target.2 (hH x hx)
  · intro x hx
    simp only [r, cornerRet_eq_self hS ha hx]
    have hs : ℓ x ∈ e.source := e.mem_source.2 (by rw [hpℓ x hx]; exact hH x hx.1)
    rw [← hpℓ x hx, e.mk_proj_snd hs]
    exact e.toOpenPartialHomeomorph.left_inv hs
  · intro x hx
    exact e.proj_symm_apply' (hH x hx)

/-! ### Gluing two boxes along a hyperplane -/

section Glue

variable {n : ℕ} {a b : Fin n → ℝ} {j : Fin n} {t : ℝ}

theorem mem_cubeBox_update_right (htb : t ≤ b j) {x : Cube n} :
    x ∈ cubeBox a (Function.update b j t) ↔ x ∈ cubeBox a b ∧ (x j : ℝ) ≤ t := by
  constructor
  · intro h
    have hj := h j
    simp only [Function.update_self] at hj
    refine ⟨fun i => ?_, hj.2⟩
    by_cases hij : i = j
    · subst hij; exact ⟨hj.1, hj.2.trans htb⟩
    · have := h i; rwa [Function.update_of_ne hij] at this
  · rintro ⟨h, hxt⟩ i
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact ⟨(h i).1, hxt⟩
    · rw [Function.update_of_ne hij]; exact h i

theorem mem_cubeBox_update_left (hat : a j ≤ t) {x : Cube n} :
    x ∈ cubeBox (Function.update a j t) b ↔ x ∈ cubeBox a b ∧ t ≤ (x j : ℝ) := by
  constructor
  · intro h
    have hj := h j
    simp only [Function.update_self] at hj
    refine ⟨fun i => ?_, hj.1⟩
    by_cases hij : i = j
    · subst hij; exact ⟨hat.trans hj.1, hj.2⟩
    · have := h i; rwa [Function.update_of_ne hij] at this
  · rintro ⟨h, hxt⟩ i
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self]; exact ⟨hxt, (h i).2⟩
    · rw [Function.update_of_ne hij]; exact h i

theorem mem_boxLower_update_left (hat : a j ≤ t) {S : Finset (Fin n)} {x : Cube n} :
    x ∈ boxLower (Function.update a j t) b (insert j S) ↔
      x ∈ cubeBox a b ∧ t ≤ (x j : ℝ) ∧ ((x j : ℝ) = t ∨ ∃ i ∈ S, (x i : ℝ) = a i) := by
  simp only [boxLower, mem_ofPred_eq, mem_cubeBox_update_left hat, and_assoc]
  refine and_congr_right fun hx => and_congr_right fun hxt => ?_
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases hij : i = j
    · subst hij; left; simpa using hxi
    · right
      rw [Function.update_of_ne hij] at hxi
      exact ⟨i, (Finset.mem_insert.1 hi).resolve_left hij, hxi⟩
  · rintro (h | ⟨i, hi, hxi⟩)
    · exact ⟨j, Finset.mem_insert_self _ _, by simpa using h⟩
    · by_cases hij : i = j
      · subst hij
        refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
        simp only [Function.update_self]
        exact le_antisymm (hxi ▸ hat) hxt
      · exact ⟨i, Finset.mem_insert_of_mem hi, by rw [Function.update_of_ne hij]; exact hxi⟩

theorem BoxSolvable.glue {H : C(Cube n, B)} (hat : a j ≤ t) (htb : t ≤ b j)
    (h1 : BoxSolvable p H a (Function.update b j t))
    (h2 : BoxSolvable p H (Function.update a j t) b) : BoxSolvable p H a b := by
  classical
  intro S hS ℓ hℓ hpℓ
  have sub1 : boxLower a (Function.update b j t) S ⊆ boxLower a b S := fun x hx =>
    ⟨((mem_cubeBox_update_right htb).1 hx.1).1, hx.2⟩
  obtain ⟨L1, hL1c, hL1e, hL1p⟩ := h1 S hS ℓ (hℓ.mono sub1) fun x hx => hpℓ x (sub1 hx)
  let ℓ2 : Cube n → E := fun x => if (x j : ℝ) ≤ t then L1 x else ℓ x
  have hjcont : Continuous fun x : Cube n => (x j : ℝ) :=
    continuous_subtype_val.comp (continuous_apply j)
  have hsplit : boxLower (Function.update a j t) b (insert j S) =
      (cubeBox (Function.update a j t) b ∩ {x | (x j : ℝ) = t}) ∪
        (boxLower a b S ∩ {x | t ≤ (x j : ℝ)}) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_boxLower_update_left hat,
      mem_cubeBox_update_left hat]
    constructor
    · rintro ⟨hx, hxt, h | h⟩
      exacts [Or.inl ⟨⟨hx, hxt⟩, h⟩, Or.inr ⟨⟨hx, h⟩, hxt⟩]
    · rintro (⟨⟨hx, hxt⟩, h⟩ | ⟨⟨hx, h⟩, hxt⟩)
      exacts [⟨hx, hxt, Or.inl h⟩, ⟨hx, hxt, Or.inr h⟩]
  have hP1 : ∀ x ∈ cubeBox (Function.update a j t) b ∩ {x | (x j : ℝ) = t},
      x ∈ cubeBox a (Function.update b j t) := fun x hx =>
    (mem_cubeBox_update_right htb).2 ⟨((mem_cubeBox_update_left hat).1 hx.1).1, hx.2.le⟩
  have hℓ2c : ContinuousOn ℓ2 (boxLower (Function.update a j t) b (insert j S)) := by
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosed_cubeBox _ _).inter (isClosed_eq hjcont continuous_const))
      ((isClosed_boxLower _ _ _).inter (isClosed_le continuous_const hjcont))
    · exact (hL1c.mono hP1).congr fun x hx => by
        simp only [ℓ2, show (x j : ℝ) ≤ t from hx.2.le, ↓reduceIte]
    · refine (hℓ.mono inter_subset_left).congr fun x hx => ?_
      simp only [ℓ2]
      split_ifs with hxt
      · exact hL1e x ⟨(mem_cubeBox_update_right htb).2 ⟨hx.1.1, hxt⟩, hx.1.2⟩
      · rfl
  have hpℓ2 : ∀ x ∈ boxLower (Function.update a j t) b (insert j S), p (ℓ2 x) = H x := by
    intro x hx
    obtain ⟨hxb, hxt, hor⟩ := (mem_boxLower_update_left hat).1 hx
    simp only [ℓ2]
    split_ifs with h
    · exact hL1p x ((mem_cubeBox_update_right htb).2 ⟨hxb, h⟩)
    · exact hpℓ x ⟨hxb, hor.resolve_left fun h' => h h'.le⟩
  obtain ⟨L2, hL2c, hL2e, hL2p⟩ := h2 (insert j S) (Finset.insert_nonempty _ _) ℓ2 hℓ2c hpℓ2
  refine ⟨fun x => if (x j : ℝ) ≤ t then L1 x else L2 x, ?_, ?_, ?_⟩
  · have hu : cubeBox a b = cubeBox a (Function.update b j t) ∪ cubeBox (Function.update a j t) b := by
      ext x
      simp only [mem_union, mem_cubeBox_update_right htb, mem_cubeBox_update_left hat]
      constructor
      · intro hx; rcases le_total (x j : ℝ) t with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      · rintro (h | h); exacts [h.1, h.1]
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_cubeBox _ _) (isClosed_cubeBox _ _)
    · exact hL1c.congr fun x hx => by
        simp only [((mem_cubeBox_update_right htb).1 hx).2, ↓reduceIte]
    · refine hL2c.congr fun x hx => ?_
      split_ifs with hxt
      · have hx' := (mem_cubeBox_update_left hat).1 hx
        have heq : (x j : ℝ) = t := le_antisymm hxt hx'.2
        rw [hL2e x ((mem_boxLower_update_left hat).2 ⟨hx'.1, hx'.2, Or.inl heq⟩)]
        simp only [ℓ2, hxt, ↓reduceIte]
      · rfl
  · intro x hx
    dsimp only
    split_ifs with hxt
    · exact hL1e x ⟨(mem_cubeBox_update_right htb).2 ⟨hx.1, hxt⟩, hx.2⟩
    · have hxt' : t ≤ (x j : ℝ) := (not_le.1 hxt).le
      rw [hL2e x ((mem_boxLower_update_left hat).2 ⟨hx.1, hxt', Or.inr hx.2⟩)]
      simp only [ℓ2, hxt, ↓reduceIte]
  · intro x hx
    dsimp only
    split_ifs with hxt
    · exact hL1p x ((mem_cubeBox_update_right htb).2 ⟨hx, hxt⟩)
    · exact hL2p x ((mem_cubeBox_update_left hat).2 ⟨hx, (not_le.1 hxt).le⟩)

end Glue

/-! ### Subdivision -/

/-- Subdividing one coordinate: if every box that is small in coordinate `j` and in the coordinates
outside `J` is solvable, so is every box small outside `insert j J`. -/
theorem boxSolvable_subdivide {n : ℕ} {H : C(Cube n, B)} {δ : ℝ} (hδ : 0 < δ) (j : Fin n)
    (J : Finset (Fin n))
    (hJ : ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i ∉ J, b i - a i < δ) →
      BoxSolvable p H a b)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hsmall : ∀ i ∉ insert j J, b i - a i < δ) : BoxSolvable p H a b := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b j - a j) / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 (hab j)) hδ.le) hN
  set d := (b j - a j) / N with hd
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.2 (hab j)) hN0.le
  have hdδ : d < δ := by
    rw [hd, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  let c : ℕ → ℝ := fun k => a j + k * d
  have hc : ∀ k : ℕ, a j ≤ c k := fun k => by
    simp only [c]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcN : c N = b j := by simp only [c, hd]; field_simp; ring
  have hcle : ∀ k ≤ N, c k ≤ b j := fun k hk => by
    rw [← hcN]; simp only [c]
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ N) hd0
    linarith
  have hsm : ∀ (a' b' : Fin n → ℝ), (∀ i, i ≠ j → a' i = a i ∧ b' i = b i) →
      b' j - a' j < δ → ∀ i ∉ J, b' i - a' i < δ := by
    intro a' b' hab' hj i hi
    by_cases hij : i = j
    · subst hij; exact hj
    · rw [(hab' i hij).1, (hab' i hij).2]
      exact hsmall i (by simp [hij, hi])
  have key : ∀ k, k ≤ N → BoxSolvable p H a (Function.update b j (c k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine hJ _ _ ha (fun i => ?_) (hsm _ _ (fun i hij => ⟨rfl, Function.update_of_ne hij _ _⟩)
        (by simp [c, hδ]))
      by_cases hij : i = j
      · subst hij; simp [c]
      · rw [Function.update_of_ne hij]; exact hab i
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      have hstep : c (k + 1) = c k + d := by simp only [c]; push_cast; ring
      refine BoxSolvable.glue (j := j) (t := c k) (hc k) (by simp [hstep, hd0]) ?_ ?_
      · rw [Function.update_idem]; exact ih hk'
      · refine hJ _ _ (fun i => ?_) (fun i => ?_) (hsm _ _ (fun i hij =>
          ⟨Function.update_of_ne hij _ _, Function.update_of_ne hij _ _⟩) ?_)
        · by_cases hij : i = j
          · subst hij; simp only [Function.update_self]; exact (ha i).trans (hc k)
          · rw [Function.update_of_ne hij]; exact ha i
        · by_cases hij : i = j
          · subst hij; simp [hstep, hd0]
          · rw [Function.update_of_ne hij, Function.update_of_ne hij]; exact hab i
        · simp only [Function.update_self, hstep]; linarith
  have := key N le_rfl
  rwa [hcN, Function.update_eq_self] at this

/-- Every lifting problem on the whole cube, relative to a nonempty union of lower faces, is
solvable over a base covered by trivializations. -/
theorem boxSolvable_univ_of_locallyTrivial
    (htriv : ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet) {n : ℕ} (H : C(Cube n, B)) :
    BoxSolvable p H 0 1 := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Cube n)))
    (c := fun e : Trivialization F p => H ⁻¹' e.baseSet) isCompact_univ
    (fun e => e.open_baseSet.preimage H.continuous)
    (fun x _ => by obtain ⟨e, he⟩ := htriv (H x); exact mem_iUnion.2 ⟨e, he⟩)
  have h0 : ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) →
      (∀ i ∉ (∅ : Finset (Fin n)), b i - a i < δ) → BoxSolvable p H a b := by
    intro a b ha _ hsmall
    by_cases hne : (cubeBox a b).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨e, he⟩ := hleb x₀ (mem_univ _)
      refine boxSolvable_of_trivialization e H ha fun x hx => he ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := hsmall i (Finset.notMem_empty i)
      constructor <;> linarith [(hx i).1, (hx i).2, (hx₀ i).1, (hx₀ i).2]
    · intro S _ ℓ _ _
      have hE : cubeBox a b = ∅ := not_nonempty_iff_eq_empty.1 hne
      refine ⟨ℓ, by rw [hE]; exact continuousOn_empty _, fun _ _ => rfl, fun x hx => ?_⟩
      rw [hE] at hx; exact hx.elim
  have hall : ∀ J : Finset (Fin n), ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) →
      (∀ i ∉ J, b i - a i < δ) → BoxSolvable p H a b := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact h0
    | insert j J _ ih => exact boxSolvable_subdivide hδ j J ih
  exact hall Finset.univ 0 1 (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- Right lifting against a nonempty union of lower faces `{x_i = 0, i ∈ S}` of `I^n`. -/
theorem hasRLPSet_boxLower_of_locallyTrivial
    (htriv : ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet) {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) : HasRLPSet (boxLower (0 : Fin n → ℝ) 1 S) p := by
  classical
  intro g h hgh
  obtain ⟨i₀, hi₀⟩ := hS
  have hx₀ : (fun _ => (0 : I)) ∈ (boxLower (0 : Fin n → ℝ) 1 S) :=
    ⟨fun i => ⟨le_rfl, zero_le_one⟩, i₀, hi₀, rfl⟩
  let ℓ : Cube n → E := fun x => if hx : x ∈ (boxLower (0 : Fin n → ℝ) 1 S) then g ⟨x, hx⟩ else g ⟨_, hx₀⟩
  have hℓ : ContinuousOn ℓ (boxLower (0 : Fin n → ℝ) 1 S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (boxLower (0 : Fin n → ℝ) 1 S).domRestrict ℓ = g := by
      funext x; simp only [domRestrict_apply, ℓ, x.2, ↓reduceDIte]
    rw [this]; exact g.continuous
  have hbox : ∀ x : Cube n, x ∈ cubeBox (0 : Fin n → ℝ) 1 := fun x i => ⟨(x i).2.1, (x i).2.2⟩
  obtain ⟨L, hLc, hLe, hLp⟩ := boxSolvable_univ_of_locallyTrivial htriv h S ⟨i₀, hi₀⟩ ℓ hℓ
    fun x hx => by simp only [ℓ, hx, ↓reduceDIte]; exact (hgh ⟨x, hx⟩).symm
  have hLc' : Continuous L := by
    rw [← continuousOn_univ]; exact hLc.mono fun x _ => hbox x
  refine ⟨⟨L, hLc'⟩, fun s => ?_, ?_⟩
  · show L s = g s
    rw [hLe s s.2]; simp only [ℓ, s.2, ↓reduceDIte]
  · ext x; exact hLp x (hbox x)

/-- **Locally trivial maps are Serre fibrations.** Let `p : E → B` be continuous and `F` a space.
If every `b ∈ B` lies in the base set of some `Trivialization F p`, then `p` is a Serre fibration.
No paracompactness or CW assumption on `B` is needed. -/
theorem isSerreFibration_of_locallyTrivial
    (htriv : ∀ b : B, ∃ e : Trivialization F p, b ∈ e.baseSet) : IsSerreFibration p := by
  refine isSerreFibration_iff_hasRLPSet_bottom.2 fun m => ?_
  refine (hasRLPSet_boxLower_of_locallyTrivial htriv (n := m + 1)
    (S := {Fin.last m}) (Finset.singleton_nonempty _)).of_homeomorph ins fun ⟨x, t⟩ => ?_
  simp only [boxLower, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, ins_apply_last,
    bottom, Pi.zero_apply]
  constructor
  · rintro ⟨_, h⟩; exact Subtype.ext h
  · intro h; exact ⟨fun i => ⟨(ins (x, t) i).2.1, (ins (x, t) i).2.2⟩, by rw [h]; rfl⟩

end Lifting

end StableAdams.ArithmeticFractureSquare.Serre
