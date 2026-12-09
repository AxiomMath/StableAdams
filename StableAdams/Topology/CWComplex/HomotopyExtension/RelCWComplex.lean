module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration

@[expose] public section

/-!
# The homotopy extension property of arbitrary relative CW complexes

* The weak topology of `C × T` for a relative CW complex `(C, D)` and a locally compact `T`:
  continuity on `C × T` is tested on `D × T` and on every closed cell `ē × T`.
* Relative lifting over arbitrary relative CW pairs (no finiteness), with compact parameter space,
  given lifting for every cell.
* For a relative CW complex `C` with base `D` in a Hausdorff space, the inclusion of `D` into `C`
  is a closed inclusion with the homotopy extension property, for targets in every universe.
* A subcomplex `E` of a relative CW complex `C` gives a relative CW complex `(C, E)`; hence every
  subcomplex inclusion is a closed inclusion with the homotopy extension property.
-/

open unitInterval Topology Set Metric StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CWHEP

/-! ### The weak topology of `C × T` -/

section Weak

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

variable (C) in
/-- The base together with the disjoint union of the closed cells. -/
abbrev RelCellSum := D ⊕ Σ c : (Σ m, RelCWComplex.cell C m), closedBall (0 : Fin c.1 → ℝ) 1

variable (C) in
/-- The inclusion of the base and the characteristic maps of the cells. -/
def relCellQuot : RelCellSum C → C
  | .inl d => ⟨d, RelCWComplex.base_subset_complex d.2⟩
  | .inr p => ⟨RelCWComplex.map p.1.1 p.1.2 p.2,
      RelCWComplex.closedCell_subset_complex _ _ (mem_image_of_mem _ p.2.2)⟩

theorem continuous_relCellQuot : Continuous (relCellQuot C) := by
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact (continuous_subtype_val (p := (· ∈ D))).subtype_mk _
  · exact continuous_sigma fun c =>
      (RelCWComplex.continuousOn c.1 c.2).domRestrict.subtype_mk _

variable [T2Space X]

/-- The weak topology: `C` is the quotient of its base and the disjoint union of its closed
cells. -/
theorem isQuotientMap_relCellQuot : IsQuotientMap (relCellQuot C) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun T => ⟨fun hT => hT.preimage continuous_relCellQuot, fun hT => ?_⟩⟩
  · rintro ⟨x, hx⟩
    rw [← RelCWComplex.union (C := C)] at hx
    rcases hx with hx | hx
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨n, j, y, hy, rfl⟩ : ∃ n j, x ∈ RelCWComplex.closedCell (C := C) n j := by
        simpa only [mem_iUnion] using hx
      exact ⟨.inr ⟨⟨n, j⟩, ⟨y, hy⟩⟩, rfl⟩
  · rw [isClosed_sum_iff] at hT
    have key : IsClosed (Subtype.val '' T : Set X) := by
      refine (RelCWComplex.closed C _ (Subtype.coe_image_subset _ _)).2 ⟨fun n j => ?_, ?_⟩
      · let K : Set (Fin n → ℝ) :=
          Subtype.val '' ((fun y => (⟨⟨n, j⟩, y⟩ : Σ c : (Σ m, RelCWComplex.cell C m),
            closedBall (0 : Fin c.1 → ℝ) 1)) ⁻¹' (Sum.inr ⁻¹' (relCellQuot C ⁻¹' T)))
        have hK : IsCompact K :=
          (isCompact_closedBall 0 1).of_isClosed_subset
            (isClosed_closedBall.isClosedMap_subtype_val _ (isClosed_sigma_iff.1 hT.2 _))
            (Subtype.coe_image_subset _ _)
        have hKT : Subtype.val '' T ∩ RelCWComplex.closedCell n j = RelCWComplex.map n j '' K := by
          ext x
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, y, hy, hyx⟩
            refine ⟨y, ⟨⟨y, hy⟩, ?_, rfl⟩, hyx⟩
            change relCellQuot C (.inr ⟨⟨n, j⟩, ⟨y, hy⟩⟩) ∈ T
            convert ha
            exact Subtype.ext hyx
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨⟨_, hy, rfl⟩, y.1, y.2, rfl⟩
        rw [hKT]
        exact (hK.image_of_continuousOn ((RelCWComplex.continuousOn n j).mono
          (Subtype.coe_image_subset _ _))).isClosed
      · have hDT : Subtype.val '' T ∩ D = Subtype.val '' (Sum.inl ⁻¹' (relCellQuot C ⁻¹' T)) := by
          ext x
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hx⟩
            exact ⟨⟨a, hx⟩, ha, rfl⟩
          · rintro ⟨d, hd, rfl⟩
            exact ⟨⟨_, hd, rfl⟩, d.2⟩
        rw [hDT]
        exact (RelCWComplex.isClosedBase C).isClosedEmbedding_subtypeVal.isClosedMap _ hT.1
    have := key.preimage (continuous_subtype_val (p := (· ∈ C)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this

/-- **The weak topology of `C × T`.** For a relative CW complex `(C, D)` in a Hausdorff space and
a locally compact `T`, a function on `X × T` is continuous on `C × T` as soon as it is continuous
on `D × T` and on every closed cell `ē × T`. -/
theorem continuousOn_prod_of_closedCell {T : Type v} [TopologicalSpace T] [LocallyCompactSpace T]
    {Z : Type w} [TopologicalSpace Z] (f : X × T → Z) (hD : ContinuousOn f (D ×ˢ univ))
    (hc : ∀ n (j : RelCWComplex.cell C n),
      ContinuousOn f (RelCWComplex.closedCell n j ×ˢ univ)) :
    ContinuousOn f (C ×ˢ univ) := by
  let g : C × T → Z := fun p => f (p.1, p.2)
  have hg : Continuous g := by
    refine continuous_of_prodMap_id isQuotientMap_relCellQuot g ?_
    let F₁ : D × T → Z := fun p => f (p.1, p.2)
    let F₂ : (Σ c : (Σ m, RelCWComplex.cell C m), closedBall (0 : Fin c.1 → ℝ) 1 × T) → Z :=
      fun p => f (RelCWComplex.map p.1.1 p.1.2 p.2.1, p.2.2)
    have hF₁ : Continuous F₁ :=
      hD.comp_continuous (by fun_prop) fun p => ⟨p.1.2, trivial⟩
    have hF₂ : Continuous F₂ := continuous_sigma fun c =>
      (hc c.1 c.2).comp_continuous
        (((RelCWComplex.continuousOn c.1 c.2).domRestrict.comp continuous_fst).prodMk
          continuous_snd) fun p => ⟨mem_image_of_mem _ p.1.2, trivial⟩
    have hF₂' : Continuous (F₂ ∘ Homeomorph.sigmaProdDistrib) :=
      hF₂.comp (Homeomorph.sigmaProdDistrib).continuous
    let F : D × T ⊕ (Σ c : (Σ m, RelCWComplex.cell C m), closedBall (0 : Fin c.1 → ℝ) 1) × T → Z :=
      Sum.elim F₁ (F₂ ∘ Homeomorph.sigmaProdDistrib)
    have hF : Continuous F := continuous_sum_dom.2 ⟨hF₁, hF₂'⟩
    have he : (fun p : RelCellSum C × T => g (relCellQuot C p.1, p.2)) =
        F ∘ Homeomorph.sumProdDistrib := by
      funext ⟨x, t⟩
      rcases x with a | b <;> rfl
    rw [he]
    exact hF.comp Homeomorph.sumProdDistrib.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hg.comp (show Continuous fun q : ↥(C ×ˢ (univ : Set T)) =>
    ((⟨q.1.1, q.2.1⟩ : C), q.1.2) by fun_prop) :)

end Weak

/-! ### Relative lifting over arbitrary relative CW pairs -/

section Lift

open RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {E : Type v} {B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T] {T₀ : Set T}

/-- Relative lifting over an arbitrary relative CW complex (any number of cells, any dimensions),
with a compact Hausdorff parameter space `T` and prescribed data on `C × T₀ ∪ D × T`, given lifting
for each cell `∂I^n × T ∪ I^n × T₀`. -/
theorem exists_lift_relCW_general (hT₀ : IsClosed T₀)
    (hcell : ∀ n, HasRLPSet (cubeBoundary n ×ˢ univ ∪ univ ×ˢ T₀ : Set (Cube n × T)) p)
    (G : X × T → E) (Hh : X × T → B) (hG : ContinuousOn G (C ×ˢ T₀ ∪ D ×ˢ univ))
    (hH : ContinuousOn Hh (C ×ˢ univ)) (hGH : ∀ q ∈ C ×ˢ T₀ ∪ D ×ˢ univ, Hh q = p (G q)) :
    ∃ L : X × T → E, ContinuousOn L (C ×ˢ univ) ∧ (∀ q ∈ C ×ˢ T₀ ∪ D ×ˢ univ, L q = G q) ∧
      ∀ q ∈ C ×ˢ (univ : Set T), p (L q) = Hh q := by
  classical
  set A₀ := C ×ˢ T₀ ∪ D ×ˢ (univ : Set T)
  let S : ℕ → Set X := fun n => (skeletonLT C (n : ℕ∞) : Set X)
  have hSC : ∀ n, S n ⊆ C := fun n => (skeletonLT C n).subset_complex
  have hDS : ∀ n, D ⊆ S n := fun n => (skeletonLT C n).base_subset
  have hSmono : ∀ {n m : ℕ}, n ≤ m → S n ⊆ S m := fun h =>
    skeletonLT_mono (C := C) (by exact_mod_cast h)
  have hS0 : S 0 = D := by
    simp only [S, Nat.cast_zero]; exact skeletonLT_zero_eq_base
  let P : ℕ → (X × T → E) → Prop := fun n L => ContinuousOn L (S n ×ˢ univ) ∧
    (∀ q ∈ A₀, q.1 ∈ S n → L q = G q) ∧ ∀ q ∈ S n ×ˢ (univ : Set T), p (L q) = Hh q
  have P0 : P 0 G := by
    refine ⟨?_, fun _ _ _ => rfl, fun q hq => (hGH q (Or.inr (hS0 ▸ hq))).symm⟩
    rw [hS0]; exact hG.mono subset_union_right
  have step : ∀ n L, P n L → ∃ L', P (n + 1) L' ∧ ∀ q : X × T, q.1 ∈ S n → L' q = L q := by
    intro n L ⟨hLc, hLG, hpL⟩
    -- the cell problems
    let ψ : cell C n → Cube n × T → X × T := fun j q => (cellMap n j q.1, q.2)
    have hψ : ∀ j, Continuous (ψ j) := fun j =>
      ((continuous_cellMap n j).comp continuous_fst).prodMk continuous_snd
    let Sc : Set (Cube n × T) := cubeBoundary n ×ˢ univ ∪ univ ×ˢ T₀
    let Φ : cell C n → Cube n × T → E := fun j q =>
      if q.1 ∈ cubeBoundary n then L (ψ j q) else G (ψ j q)
    have hLGb : ∀ y ∈ S n, ∀ t ∈ T₀, L (y, t) = G (y, t) := fun y hy t ht =>
      hLG (y, t) (Or.inl ⟨hSC n hy, ht⟩) hy
    have hΦc : ∀ j, ContinuousOn (Φ j) Sc := by
      intro j
      refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_cubeBoundary n).prod isClosed_univ)
        (isClosed_univ.prod hT₀)
      · refine (hLc.comp (hψ j).continuousOn fun q hq => ?_).congr fun q hq => ?_
        · exact ⟨cellMap_mem_skeletonLT j hq.1, trivial⟩
        · simp only [Φ, Function.comp_apply, hq.1, ite_true]
      · refine (hG.comp (hψ j).continuousOn fun q hq => ?_).congr fun q hq => ?_
        · exact Or.inl ⟨cellMap_mem_complex n j q.1, hq.2⟩
        · simp only [Φ, Function.comp_apply]
          split_ifs with h
          · exact hLGb _ (cellMap_mem_skeletonLT j h) _ hq.2
          · rfl
    let gc : cell C n → C(Sc, E) := fun j =>
      ⟨fun q => Φ j q, (continuousOn_iff_continuous_domRestrict.1 (hΦc j))⟩
    let hc : cell C n → C(Cube n × T, B) := fun j =>
      ⟨fun q => Hh (ψ j q), hH.comp_continuous (hψ j) fun q =>
        ⟨cellMap_mem_complex n j q.1, trivial⟩⟩
    have hcompat : ∀ j, ∀ s : Sc, hc j s = p (gc j s) := by
      rintro j ⟨q, hq⟩
      show Hh (ψ j q) = p (Φ j q)
      simp only [Φ]
      split_ifs with h
      · exact (hpL _ ⟨cellMap_mem_skeletonLT j h, trivial⟩).symm
      · exact hGH _ (Or.inl ⟨cellMap_mem_complex n j q.1, hq.resolve_left (fun h' => h h'.1)
          |>.2⟩)
    choose M hM hpM using fun j => hcell n (gc j) (hc j) (hcompat j)
    have hMb : ∀ j q, q.1 ∈ cubeBoundary n → M j q = L (ψ j q) := fun j q hq => by
      rw [hM j ⟨q, Or.inl ⟨hq, trivial⟩⟩]
      show Φ j q = _
      simp only [Φ, hq, ite_true]
    have hMT : ∀ j q, q.2 ∈ T₀ → M j q = G (ψ j q) := fun j q hq => by
      rw [hM j ⟨q, Or.inr ⟨trivial, hq⟩⟩]
      show Φ j q = _
      simp only [Φ]
      split_ifs with h
      · exact hLGb _ (cellMap_mem_skeletonLT j h) _ hq
      · rfl
    have hpMq : ∀ j q, p (M j q) = Hh (ψ j q) := fun j q =>
      congrArg (fun f : C(Cube n × T, B) => f q) (hpM j)
    -- the extended lift
    let L' : X × T → E := fun q =>
      if q.1 ∈ S n then L q else
        if h : ∃ (j : cell C n) (x : Cube n), x ∉ cubeBoundary n ∧ cellMap n j x = q.1 then
          M h.choose (h.choose_spec.choose, q.2)
        else G q
    have hL'S : ∀ q, q.1 ∈ S n → L' q = L q := fun q hq => ite_eq_left hq
    have hL'M : ∀ j (x : Cube n) (t : T), L' (cellMap n j x, t) = M j (x, t) := by
      intro j x t
      by_cases hx : x ∈ cubeBoundary n
      · rw [hL'S _ (cellMap_mem_skeletonLT j hx), hMb j (x, t) hx]
      · have hex : ∃ (j' : cell C n) (x' : Cube n), x' ∉ cubeBoundary n ∧
            cellMap n j' x' = cellMap n j x := ⟨j, x, hx, rfl⟩
        have huniq : ∀ (j' : cell C n) (x' : Cube n), x' ∉ cubeBoundary n →
            cellMap n j' x' = cellMap n j x → M j' (x', t) = M j (x, t) := by
          intro j' x' hx' he
          obtain ⟨rfl, rfl⟩ := cellMap_inj hx hx' he
          rfl
        have hnS : cellMap n j x ∉ S n := cellMap_notMem_skeletonLT j hx
        dsimp only [L']
        rw [ite_eq_right hnS, dite_eq_left hex]
        exact huniq _ _ hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2
    have hSsucc : S (n + 1) = S n ∪ ⋃ j : cell C n, closedCell n j := by
      simp only [S, Nat.cast_succ]
      exact (skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ n).symm
    have hmem : ∀ y ∈ S (n + 1), y ∈ S n ∨ ∃ (j : cell C n) (x : Cube n), cellMap n j x = y := by
      intro y hy
      rw [hSsucc] at hy
      rcases hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        rw [← range_cellMap] at hj
        obtain ⟨x, hx⟩ := hj
        exact Or.inr ⟨j, x, hx⟩
    have hcellc : ∀ j : cell C n, ContinuousOn L' (closedCell n j ×ˢ univ) := by
      intro j
      refine (continuousOn_range_of_comp (hψ j) L' ?_).mono ?_
      · have : L' ∘ ψ j = M j := funext fun q => hL'M j q.1 q.2
        rw [this]; exact (M j).continuous
      · rintro ⟨y, t⟩ ⟨hy, -⟩
        rw [← range_cellMap] at hy
        obtain ⟨x, rfl⟩ := hy
        exact ⟨(x, t), rfl⟩
    have hcont : ContinuousOn L' (S (n + 1) ×ˢ univ) := by
      refine continuousOn_prod_of_closedCell
        (C := (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) (D := D) L' ?_ ?_
      · exact (hLc.mono (prod_mono (hDS n) subset_rfl)).congr fun q hq => hL'S q (hDS n hq.1)
      · intro m j
        obtain ⟨j, hj⟩ := j
        change ContinuousOn L' (closedCell (C := C) m j ×ˢ univ)
        rcases lt_trichotomy m n with hmn | rfl | hmn
        · have hsub : closedCell m j ⊆ S n :=
            (closedCell_subset_skeletonLT m j).trans (hSmono hmn)
          exact (hLc.mono (prod_mono hsub subset_rfl)).congr fun q hq => hL'S q (hsub hq.1)
        · exact hcellc j
        · exfalso
          have h1 : closedCell m j ⊆ S (n + 1) := Subcomplex.closedCell_subset_of_mem _ hj
          obtain ⟨y, hy⟩ := openCell_nonempty m j
          exact (disjoint_skeletonLT_openCell (C := C) (n := ((n + 1 : ℕ) : ℕ∞))
            (j := j) (by exact_mod_cast hmn)).le_bot
            ⟨h1 (openCell_subset_closedCell _ _ hy), hy⟩
    refine ⟨L', ⟨hcont, ?_, ?_⟩, hL'S⟩
    · rintro ⟨y, t⟩ hq hy
      rcases hmem y hy with hy' | ⟨j, x, rfl⟩
      · rw [hL'S _ hy']; exact hLG _ hq hy'
      · rw [hL'M]
        rcases hq with ⟨-, ht⟩ | ⟨hD, -⟩
        · exact hMT j (x, t) ht
        · have hS := hDS n hD
          rw [← hL'M, hL'S _ hS]
          exact hLG _ (Or.inr ⟨hD, trivial⟩) hS
    · rintro ⟨y, t⟩ ⟨hy, -⟩
      rcases hmem y hy with hy' | ⟨j, x, rfl⟩
      · rw [hL'S _ hy']; exact hpL _ ⟨hy', trivial⟩
      · rw [hL'M]; exact hpMq j (x, t)
  -- the compatible sequence of stages
  choose st hst hstS using step
  let seq : (n : ℕ) → {L // P n L} := fun n =>
    Nat.rec (motive := fun n => {L // P n L}) ⟨G, P0⟩
      (fun n s => ⟨st n s.1 s.2, hst n s.1 s.2⟩) n
  have hseq : ∀ n k (q : X × T), q.1 ∈ S n → (seq (n + k)).1 q = (seq n).1 q := by
    intro n k q hq
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      exact hstS (n + k) (seq (n + k)).1 (seq (n + k)).2 q (hSmono (Nat.le_add_right n k) hq)
  have hex : ∀ y ∈ C, ∃ n, y ∈ S n := fun y hy => by
    rw [← iUnion_skeletonLT_eq_complex (C := C)] at hy
    exact mem_iUnion.1 hy
  let L : X × T → E := fun q =>
    if h : ∃ n, q.1 ∈ S n then (seq (Nat.find h)).1 q else G q
  have hL : ∀ n (q : X × T), q.1 ∈ S n → L q = (seq n).1 q := by
    intro n q hq
    have h : ∃ n, q.1 ∈ S n := ⟨n, hq⟩
    simp only [L, dite_eq_left h]
    have hle := Nat.find_min' h hq
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, hseq _ k q (Nat.find_spec h)]
  refine ⟨L, ?_, ?_, ?_⟩
  · refine continuousOn_prod_of_closedCell L ?_ fun m j => ?_
    · have h0 := (seq 0).2.1
      rw [hS0] at h0
      exact h0.congr fun q hq => hL 0 q (hS0 ▸ hq.1)
    · have hsub : closedCell m j ⊆ S (m + 1) := by
        simpa [S] using closedCell_subset_skeletonLT m j
      exact ((seq (m + 1)).2.1.mono (prod_mono hsub subset_rfl)).congr fun q hq =>
        hL (m + 1) q (hsub hq.1)
  · intro q hq
    have hqC : q.1 ∈ C := by
      rcases hq with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact base_subset_complex h
    obtain ⟨n, hn⟩ := hex q.1 hqC
    rw [hL n q hn]
    exact (seq n).2.2.1 q hq hn
  · intro q hq
    obtain ⟨n, hn⟩ := hex q.1 hq.1
    rw [hL n q hn]
    exact (seq n).2.2.2 q ⟨hn, trivial⟩

/-- Relative lifting over an arbitrary relative CW pair `(C, D)` with compact Hausdorff parameter
space `T`: right lifting against `C × T₀ ∪ D × T ⊆ C × T`, given right lifting against every
`∂I^n × T ∪ I^n × T₀ ⊆ I^n × T`. -/
theorem hasRLPSet_relCW_param_general (hT₀ : IsClosed T₀)
    (hcell : ∀ n, HasRLPSet (cubeBoundary n ×ˢ univ ∪ univ ×ˢ T₀ : Set (Cube n × T)) p) :
    HasRLPSet {q : C × T | q.2 ∈ T₀ ∨ (q.1 : X) ∈ D} p := by
  classical
  intro g h hgh
  rcases isEmpty_or_nonempty (C × T) with hE | ⟨⟨c, t⟩⟩
  · refine ⟨⟨fun q => isEmptyElim q, continuous_of_const fun x => isEmptyElim x⟩,
      fun s => isEmptyElim s.1, ?_⟩
    ext q; exact isEmptyElim q
  have hne : Nonempty E := by
    by_cases hT : ∃ t₀, t₀ ∈ T₀
    · exact ⟨g ⟨(c, hT.choose), Or.inl hT.choose_spec⟩⟩
    · have hSc : ∀ s : (cubeBoundary 0 ×ˢ univ ∪ univ ×ˢ T₀ : Set (Cube 0 × T)), False := by
        rintro ⟨⟨x, t'⟩, hs | hs⟩
        · rw [cubeBoundary_zero] at hs; exact hs.1
        · exact hT ⟨t', hs.2⟩
      obtain ⟨l, -, -⟩ := hcell 0 ⟨fun s => (hSc s).elim, continuous_of_const fun s => (hSc s).elim⟩
        (ContinuousMap.const _ (h (c, t))) fun s => (hSc s).elim
      exact ⟨l (Fin.elim0, t)⟩
  obtain ⟨e⟩ := hne
  set A₀ := C ×ˢ T₀ ∪ D ×ˢ (univ : Set T)
  have hDC : D ⊆ C := RelCWComplex.base_subset_complex
  have hA : ∀ q ∈ A₀, q.1 ∈ C ∧ (q.2 ∈ T₀ ∨ q.1 ∈ D) := by
    rintro q (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨hDC h1, Or.inr h1⟩
  let G : X × T → E := fun q =>
    if hq : q.1 ∈ C ∧ (q.2 ∈ T₀ ∨ q.1 ∈ D) then g ⟨(⟨q.1, hq.1⟩, q.2), hq.2⟩ else e
  let Hh : X × T → B := fun q => if hq : q.1 ∈ C then h (⟨q.1, hq⟩, q.2) else p e
  have hGv : ∀ (y : X) (hy : y ∈ C) (t : T) (ht : t ∈ T₀ ∨ y ∈ D),
      G (y, t) = g ⟨(⟨y, hy⟩, t), ht⟩ := fun y hy t ht => by
    simp only [G]; rw [dite_eq_left ⟨hy, ht⟩]
  have hHv : ∀ (y : X) (hy : y ∈ C) (t : T), Hh (y, t) = h (⟨y, hy⟩, t) := fun y hy t => by
    simp only [Hh]; rw [dite_eq_left hy]
  have hG : ContinuousOn G A₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : A₀ → {q : C × T | q.2 ∈ T₀ ∨ (q.1 : X) ∈ D} := fun q =>
      ⟨(⟨q.1.1, (hA q.1 q.2).1⟩, q.1.2), (hA q.1 q.2).2⟩
    have hk : Continuous k := by fun_prop
    refine (g.continuous.comp hk).congr fun q => ?_
    obtain ⟨⟨y, t⟩, hq⟩ := q
    exact (hGv y (hA _ hq).1 t (hA _ hq).2).symm
  have hH : ContinuousOn Hh (C ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : (C ×ˢ (univ : Set T)) → C × T := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
    have hk : Continuous k := by fun_prop
    refine (h.continuous.comp hk).congr fun q => ?_
    obtain ⟨⟨y, t⟩, hq⟩ := q
    exact (hHv y hq.1 t).symm
  have hGH : ∀ q ∈ A₀, Hh q = p (G q) := by
    rintro ⟨y, t⟩ hq
    rw [hHv y (hA _ hq).1 t, hGv y (hA _ hq).1 t (hA _ hq).2]
    exact hgh ⟨_, (hA _ hq).2⟩
  obtain ⟨L, hLc, hLG, hpL⟩ := exists_lift_relCW_general hT₀ hcell G Hh hG hH hGH
  refine ⟨⟨fun q => L (q.1.1, q.2), hLc.comp_continuous (by fun_prop) fun q => ⟨q.1.2, trivial⟩⟩,
    ?_, ?_⟩
  · rintro ⟨⟨⟨y, hy⟩, t⟩, hs⟩
    have hq : ((y, t) : X × T) ∈ A₀ := by
      rcases hs with hs | hs
      · exact Or.inl ⟨hy, hs⟩
      · exact Or.inr ⟨hs, trivial⟩
    show L (y, t) = _
    rw [hLG _ hq, hGv y hy t hs]
  · ext ⟨⟨y, hy⟩, t⟩
    show p (L (y, t)) = _
    rw [hpL _ ⟨hy, trivial⟩, hHv y hy t]

/-- For a Serre fibration, homotopies on an arbitrary relative CW pair `(C, D)` lift relative to a
prescribed lift on `D`: right lifting against `C × {0} ∪ D × I ⊆ C × I`. -/
theorem _root_.StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration.hasRLPSet_relCW_cylinder_general
    (hp : IsSerreFibration p) : HasRLPSet {q : C × I | q.2 = 0 ∨ (q.1 : X) ∈ D} p := by
  have := hasRLPSet_relCW_param_general (C := C) (D := D) (T₀ := ({0} : Set I)) (p := p)
    isClosed_singleton fun m => by rw [diskCylinder_eq]; exact hp.hasRLPSet_diskCylinder m
  simpa only [mem_singleton_iff] using this

end Lift

/-! ### The homotopy extension property -/

section HEP

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- The base of an arbitrary relative CW
complex in a Hausdorff space has the homotopy extension property, for targets in every universe. -/
theorem hasHEP_relCW : HasHEP.{w} (incl {c : C | (c : X) ∈ D}) := by
  set D' : Set C := {c : C | (c : X) ∈ D}
  have hD' : IsClosed D' :=
    (RelCWComplex.isClosedBase (C := C) (D := D)).preimage continuous_subtype_val
  have hp := (Serre.isSerreFibration_toUnit (cylBase D')).hasRLPSet_relCW_cylinder_general
    (C := C) (D := D)
  obtain ⟨l, hl, -⟩ := hp ⟨fun s => ⟨s.1, s.2.imp id fun h => ⟨h, trivial⟩⟩, by fun_prop⟩
    (ContinuousMap.const _ ()) fun _ => rfl
  exact hasHEP_of_retraction hD' ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp l)
    (fun p => (l p).2) fun p hp => congrArg Subtype.val (hl ⟨p, hp.imp id And.left⟩)

/-- The base of a relative CW complex is a closed subspace with the homotopy extension property. -/
theorem isClosedHEP_relCW : IsClosedHEP.{w} {c : C | (c : X) ∈ D} :=
  ⟨(RelCWComplex.isClosedBase (C := C) (D := D)).preimage continuous_subtype_val, hasHEP_relCW⟩

end HEP

/-! ### Subcomplexes -/

section Subcomplex

open RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

open scoped Classical in
/-- A subcomplex `E` of a relative CW complex `C` makes `C` a relative CW complex with base `E`,
whose cells are the cells of `C` not in `E`. -/
@[instance_reducible]
def relCWComplexOfSubcomplex (E : Subcomplex C) : RelCWComplex C (E : Set X) where
  cell n := {j : cell C n // j ∉ E.I n}
  map n i := map n i.1
  source_eq n i := source_eq n i.1
  continuousOn n i := RelCWComplex.continuousOn n i.1
  continuousOn_symm n i := RelCWComplex.continuousOn_symm n i.1
  pairwiseDisjoint' := by
    intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    refine @pairwiseDisjoint' _ _ C D _ ⟨n, i.1⟩ trivial ⟨m, j.1⟩ trivial ?_
    exact Function.injective_id.sigma_map (fun _ ↦ Subtype.val_injective) |>.ne hne
  disjointBase' n i := E.disjoint_openCell_subcomplex_of_not_mem i.2
  mapsTo n i := by
    obtain ⟨J, hJ⟩ := cellFrontier_subset_base_union_finite_closedCell n i.1
    refine ⟨fun m => (J m).subtype (· ∉ E.I m), fun x hx => ?_⟩
    have hx' := hJ (mem_image_of_mem _ hx)
    simp only [mem_union, mem_iUnion, exists_prop] at hx' ⊢
    rcases hx' with hD | ⟨m, hm, j, hj, hxj⟩
    · exact Or.inl (E.base_subset hD)
    · by_cases hjE : j ∈ E.I m
      · exact Or.inl (E.closedCell_subset_of_mem hjE hxj)
      · exact Or.inr ⟨m, hm, ⟨j, hjE⟩, Finset.mem_subtype.2 hj, hxj⟩
  closed' A hA h := by
    refine (RelCWComplex.closed C A hA).2 ⟨fun n j => ?_, ?_⟩
    · by_cases hj : j ∈ E.I n
      · have : A ∩ closedCell n j = (A ∩ E) ∩ closedCell n j := by
          rw [inter_assoc, inter_eq_right.2 (E.closedCell_subset_of_mem hj)]
        rw [this]
        exact h.2.inter isClosed_closedCell
      · exact h.1 n ⟨j, hj⟩
    · have : A ∩ D = (A ∩ E) ∩ D := by rw [inter_assoc, inter_eq_right.2 E.base_subset]
      rw [this]
      exact h.2.inter (isClosedBase C)
  isClosedBase := E.closed
  union' := by
    refine subset_antisymm (union_subset E.subset_complex
      (iUnion₂_subset fun n j => closedCell_subset_complex n j.1)) fun x hx => ?_
    rw [← union_iUnion_openCell_eq_complex (C := C)] at hx
    simp only [mem_union, mem_iUnion] at hx ⊢
    rcases hx with hD | ⟨n, j, hxj⟩
    · exact Or.inl (E.base_subset hD)
    · by_cases hjE : j ∈ E.I n
      · exact Or.inl (E.openCell_subset_of_mem hjE hxj)
      · exact Or.inr ⟨n, ⟨j, hjE⟩, openCell_subset_closedCell n j hxj⟩

/-- Every subcomplex inclusion `E ⊂ C` of a relative CW complex (in particular of a CW complex)
in a Hausdorff space is a closed inclusion with the homotopy extension property. -/
theorem isClosedHEP_subcomplex (E : Subcomplex C) :
    IsClosedHEP.{w} {c : C | (c : X) ∈ (E : Set X)} :=
  letI := relCWComplexOfSubcomplex E
  isClosedHEP_relCW (C := C) (D := (E : Set X))

/-- Every subcomplex inclusion of a relative CW complex has the homotopy extension property. -/
theorem hasHEP_subcomplex (E : Subcomplex C) :
    HasHEP.{w} (incl {c : C | (c : X) ∈ (E : Set X)}) :=
  (isClosedHEP_subcomplex E).2

end Subcomplex

end StableAdams.ArithmeticFractureSquare.CWHEP
