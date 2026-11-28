module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ThresholdLabel
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
public import StableAdams.Topology.MappingSpace.PathComponents
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ForwardInjective
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordered-cube staircases: the inverse comparison

For a chart point `c ∈ k(∏ⱼ (* ⊔ Aⱼ ⊔ Uⱼ × I))` with coordinate values `vⱼ ∈ I` (`0` on `*`, `1` on
`A`, `τ` on `(u, τ)`) and a permutation `sg` sorting them (`v_{sg0} ≤ ⋯ ≤ v_{sgn}`), the **staircase**
generator in degree `n+1` has barycentric weights
`(1 - v_{sgn}, v_{sgn} - v_{sg(n-1)}, …, v_{sg1} - v_{sg0}, v_{sg0})`, keeps `A`-labels and basepoints
constant, and gives the coordinate of rank `ρ` the threshold label `[n+1-ρ, n+1]`; the sum of its
one-labelled weights is exactly `vⱼ` (`fwd_staircase`). The ordering regions are closed
(`isClosed_region`) and cover the chart.

* **`smashFwd_surjective`**, hence the bijection `smashEquiv`;
* **`continuous_smashInv`**: the inverse is continuous (finite closed pasting over the ordering
  regions, then the finite `k`-product quotient of the mapping-cone charts);
* **`smashHomeo f : Q (⋀ⱼ C(fⱼ)) ≃ₜ ⋀ⱼ M(fⱼ)`** and **`smashHomeoK`** for `Q_k`, for compactly
  generated `Uⱼ, Aⱼ` (no surjectivity, no Hausdorff hypothesis needed for the homeomorphism).
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-! ### Telescoping -/

theorem sum_range_ite_telescope (H : ℕ → ℝ) : ∀ (N k : ℕ), k ≤ N →
    ∑ i ∈ Finset.range N, (if k ≤ i then H i - H (i + 1) else 0) = H k - H N
  | 0, k, hk => by obtain rfl : k = 0 := by omega
                   simp
  | N + 1, k, hk => by
    rw [Finset.sum_range_succ]
    by_cases h : k ≤ N
    · rw [sum_range_ite_telescope H N k h, ite_eq_left h]; ring
    · obtain rfl : k = N + 1 := by omega
      rw [ite_eq_right (by omega), Finset.sum_eq_zero fun i hi => ite_eq_right (by simp at hi; omega)]
      ring

theorem sum_fin_telescope {m : ℕ} (H : ℕ → ℝ) (k : ℕ) (hk : k ≤ m + 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k ≤ (i : ℕ)), (H i - H (i + 1)) =
      H k - H (m + 1) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then H i - H (i + 1) else 0)]
  exact sum_range_ite_telescope H (m + 1) k hk

/-! ### Staircase weights -/

/-- `U'(0) = 0`, `U'(k) = w (k-1)` for `1 ≤ k ≤ n+1`, `U'(k) = 1` beyond. -/
def ext' {n : ℕ} (w : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if h : k ≤ n + 1 then w ⟨k - 1, by omega⟩ else 1

/-- The staircase weight of vertex `i`. -/
def wt {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 2)) : ℝ :=
  ext' w (n + 2 - i) - ext' w (n + 1 - i)

theorem ext'_mono {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : Monotone w) (h0 : ∀ k, 0 ≤ w k)
    (h1 : ∀ k, w k ≤ 1) (k : ℕ) : ext' w k ≤ ext' w (k + 1) := by
  unfold ext'
  by_cases hk : k = 0
  · subst hk; simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    split_ifs
    · exact h0 _
    · exact zero_le_one
  · rw [ite_eq_right hk, ite_eq_right (by omega)]
    split_ifs with ha hb hb
    · exact hw (Fin.mk_le_mk.2 (by omega))
    · exact h1 _
    · omega
    · exact le_rfl

theorem tail_wt {n : ℕ} (w : Fin (n + 1) → ℝ) (k : ℕ) (hk : k ≤ n + 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => k ≤ (i : ℕ)), wt w i = ext' w (n + 2 - k) := by
  have h := sum_fin_telescope (m := n + 1) (fun i => ext' w (n + 2 - i)) k (by omega)
  have h2 : ext' w (n + 2 - (n + 1 + 1)) = 0 := by simp [ext']
  rw [h2, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wt]
  congr 2
  omega

/-! ### Charts and regions -/

variable {ι : Type} {U A : ι → Type u} [∀ j, TopologicalSpace (U j)]
  [∀ j, TopologicalSpace (A j)] (f : ∀ j, C(U j, A j))

/-- The chart pieces `* ⊔ Aⱼ ⊔ Uⱼ × I`. -/
abbrev CH (j : ι) : Type u := Unit ⊕ A j ⊕ (U j × I)

/-- The coordinate value. -/
def val {j : ι} : CH (U := U) (A := A) j → I
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_, τ)) => τ

theorem continuous_val (j : ι) : Continuous (val (U := U) (A := A) (j := j)) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨continuous_const, continuous_snd⟩⟩

/-- The chart `k(∏ⱼ (* ⊔ Aⱼ ⊔ Uⱼ × I))`. -/
abbrev Chart : Type u := kify.{u} (∀ j, CH (U := U) (A := A) j)

/-- The chart map onto the smash of mapping cones. -/
def chartQ : C(Chart (U := U) (A := A), MSmash f) :=
  smashMk.comp (kifyMap (ContinuousMap.piMap fun j => (mcMk (f := f j))))

theorem chartQ_apply (c : Chart (U := U) (A := A)) :
    chartQ f c = smashOf fun j => mcMk (WithGeneratedByTopology.equiv c j) := rfl

/-- Coordinate values of a chart point. -/
def cval (c : Chart (U := U) (A := A)) (j : ι) : ℝ := (val (WithGeneratedByTopology.equiv c j) : ℝ)

theorem continuous_cval (j : ι) : Continuous fun c : Chart (U := U) (A := A) => cval c j :=
  continuous_subtype_val.comp ((continuous_val j).comp (continuous_kifyPi_apply j))

/-- The ordering region of `sg`. -/
def region {n : ℕ} (sg : Fin (n + 1) ≃ ι) : Set (Chart (U := U) (A := A)) :=
  {c | Monotone fun k => cval c (sg k)}

theorem isClosed_region {n : ℕ} (sg : Fin (n + 1) ≃ ι) : IsClosed (region (U := U) (A := A) sg) := by
  have : region (U := U) (A := A) sg = ⋂ k, ⋂ k', ⋂ (_ : k ≤ k'),
      {c | cval c (sg k) ≤ cval c (sg k')} := by
    ext c; simp [region, Monotone]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun k' => isClosed_iInter fun _ =>
    isClosed_le (continuous_cval _) (continuous_cval _)

theorem iUnion_region {n : ℕ} (e₀ : Fin (n + 1) ≃ ι) :
    ⋃ sg : Fin (n + 1) ≃ ι, region (U := U) (A := A) sg = Set.univ :=
  Set.eq_univ_of_forall fun c => Set.mem_iUnion.2 ⟨(Tuple.sort fun k => cval c (e₀ k)).trans e₀,
    Tuple.monotone_sort (fun k => cval c (e₀ k))⟩

/-! ### The staircase generator -/

/-- The staircase degree `[n+1]`. -/
abbrev top (n : ℕ) : SimplexCategory := SimplexCategory.mk (n + 1)

/-- The threshold of the coordinate of rank `sg⁻¹ j`. -/
def thPos {n : ℕ} (sg : Fin (n + 1) ≃ ι) (j : ι) : Fin (n + 2) :=
  ⟨n + 1 - (sg.symm j : ℕ), by omega⟩

theorem thPos_ne_zero {n : ℕ} (sg : Fin (n + 1) ≃ ι) (j : ι) : thPos sg j ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [thPos] at this
  have := (sg.symm j).2
  omega

/-- The staircase label of coordinate `j`. -/
def stLab {n : ℕ} (sg : Fin (n + 1) ≃ ι) (j : ι) : Lab (top n) :=
  ⟨thrLab (thPos sg j), thrLab_surjective (thPos_ne_zero sg j)⟩

/-- The staircase coordinate. -/
def stOne {n : ℕ} (sg : Fin (n + 1) ≃ ι) (j : ι) :
    CH (U := U) (A := A) j → CP (U := U) (A := A) j (top n)
  | .inl _ => .inl ()
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (x, _)) => .inr (.inr (stLab sg j, x))

theorem continuous_stOne {n : ℕ} (sg : Fin (n + 1) ≃ ι) (j : ι) :
    Continuous (stOne (U := U) (A := A) sg j) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨continuous_inr.comp continuous_inl,
    continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_fst))⟩⟩

/-- The staircase weights on a region. -/
def stW {n : ℕ} (sg : Fin (n + 1) ≃ ι) (c : region (U := U) (A := A) sg) : Δ.{u} (top n) :=
  (SimplexCategory.toTopSet _).symm ⟨fun i => wt (fun k => cval c.1 (sg k)) i, fun i => by
      simp only [wt, sub_nonneg]
      have h := ext'_mono (w := fun k => cval c.1 (sg k)) c.2
        (fun k => (val (WithGeneratedByTopology.equiv c.1 (sg k))).2.1)
        (fun k => (val (WithGeneratedByTopology.equiv c.1 (sg k))).2.2) (n + 1 - i)
      have hi : (i : ℕ) ≤ n + 1 := by
        have h' := i.isLt; simp only [SimplexCategory.len_mk] at h'; omega
      have e : n + 2 - (i : ℕ) = n + 1 - (i : ℕ) + 1 := by omega
      rw [e]
      exact h, by
      have := tail_wt (fun k => cval c.1 (sg k)) 0 (by omega)
      simp only [Nat.zero_le, Finset.filter_true_of_mem, Finset.mem_univ, implies_true,
        Nat.sub_zero] at this
      rw [this]
      simp [ext']⟩

theorem coord_stW {n : ℕ} (sg : Fin (n + 1) ≃ ι) (c : region (U := U) (A := A) sg) (i : Fin (n + 2)) :
    coord (stW sg c) i = wt (fun k => cval c.1 (sg k)) i := rfl

theorem continuous_stW {n : ℕ} (sg : Fin (n + 1) ≃ ι) :
    Continuous (stW (U := U) (A := A) sg) := by
  refine (SimplexCategory.toTopSet _).symm.continuous.comp
    (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  have key : ∀ k : ℕ, Continuous fun c : region (U := U) (A := A) sg =>
      ext' (fun k => cval c.1 (sg k)) k := by
    intro k
    unfold ext'
    split_ifs
    · exact continuous_const
    · exact (continuous_cval _).comp continuous_subtype_val
    · exact continuous_const
  exact (key _).sub (key _)

theorem ext'_of {n : ℕ} (w : Fin (n + 1) → ℝ) {k : ℕ} (h1 : k ≠ 0) (h2 : k ≤ n + 1) :
    ext' w k = w ⟨k - 1, by omega⟩ := by
  simp [ext', h1, h2]

theorem tau_stLab {n : ℕ} (sg : Fin (n + 1) ≃ ι) (c : region (U := U) (A := A) sg) (j : ι) :
    (tau (stLab sg j).1 (stW sg c) : ℝ) = cval c.1 j := by
  rw [stLab, tau_thrLab]
  have hk : ((thPos sg j : Fin (n + 2)) : ℕ) ≤ n + 1 := by simp [thPos]
  have e1 : tail (stW sg c) (thPos sg j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => ((thPos sg j : Fin (n + 2)) : ℕ) ≤ (i : ℕ)),
        wt (fun k => cval c.1 (sg k)) i := by
    unfold tail
    exact Finset.sum_congr (Finset.filter_congr fun i _ => Fin.le_def) fun i _ => rfl
  rw [e1, tail_wt _ _ hk]
  have hρ := (sg.symm j).2
  rw [ext'_of _ (by simp [thPos]; omega) (by simp [thPos]; omega)]
  rw [show (⟨n + 2 - ((thPos sg j : Fin (n + 2)) : ℕ) - 1, by simp [thPos]; omega⟩ : Fin (n + 1)) =
    sg.symm j from Fin.ext (by simp [thPos]; omega), Equiv.apply_symm_apply]

/-- The staircase smash point. -/
def stPt {n : ℕ} (sg : Fin (n + 1) ≃ ι) (c : Chart (U := U) (A := A)) :
    DPt (U := U) (A := A) (top n) :=
  smashOf fun j => stOne sg j (WithGeneratedByTopology.equiv c j)

theorem continuous_stPt {n : ℕ} (sg : Fin (n + 1) ≃ ι) : Continuous (stPt (U := U) (A := A) sg) :=
  smashMk.continuous.comp (continuous_kifyPi_of fun j =>
    (continuous_stOne sg j).comp (continuous_kifyPi_apply j))

/-- **The staircase has the right coordinates.** -/
theorem fwd_staircase {n : ℕ} (sg : Fin (n + 1) ≃ ι) (c : region (U := U) (A := A) sg) :
    smashFwd f (mk (Z := coneSmash f) (top n) (stPt sg c.1) (stW sg c)) = chartQ f c.1 := by
  rw [stPt, smashFwd_mk, chartQ_apply]
  congr 1
  funext j
  have hj := tau_stLab sg c j
  revert hj
  unfold cval
  rcases WithGeneratedByTopology.equiv c.1 j with _ | a | ⟨x, τ⟩ <;> intro hj
  · rfl
  · rfl
  · change mcU x (tau (stLab sg j).1 (stW sg c)) = mcU x τ
    congr 1
    exact Subtype.ext hj

theorem smashFwd_surjective {n : ℕ} (e₀ : Fin (n + 1) ≃ ι) : Function.Surjective (smashFwd f) := by
  intro y
  obtain ⟨x, rfl⟩ := smashOf_surjective y
  choose p hp using fun j => Quot.exists_rep (x j)
  let c : Chart (U := U) (A := A) := WithGeneratedByTopology.equiv.symm p
  have hc : c ∈ region ((Tuple.sort fun k => cval c (e₀ k)).trans e₀) :=
    Tuple.monotone_sort (fun k => cval c (e₀ k))
  refine ⟨_, (fwd_staircase f _ ⟨c, hc⟩).trans ?_⟩
  rw [chartQ_apply]
  congr 1
  funext j
  exact hp j

/-- An enumeration of a nonempty finite index type. -/
def finEquiv (κ : Type) [Fintype κ] [Nonempty κ] : Fin (Fintype.card κ - 1 + 1) ≃ κ :=
  (Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm).symm

/-- The bijective comparison. -/
def smashEquiv [Nonempty ι] [Fintype ι] : Q (coneSmash f) ≃ MSmash f :=
  Equiv.ofBijective (smashFwd f) ⟨smashFwd_injective f, smashFwd_surjective f (finEquiv ι)⟩

theorem smashEquiv_symm_staircase [Nonempty ι] [Fintype ι] {n : ℕ} (sg : Fin (n + 1) ≃ ι) (c : region (U := U) (A := A) sg) :
    (smashEquiv f).symm (chartQ f c.1) = mk (Z := coneSmash f) (top n) (stPt sg c.1) (stW sg c) := by
  rw [Equiv.symm_apply_eq]
  exact (fwd_staircase f sg c).symm

/-! ### Continuity of the inverse -/

instance isGeneratedBy_prod_I (X : Type u) [TopologicalSpace X] [IsGeneratedBy tests.{u} X] :
    IsGeneratedBy tests.{u} (X × I) :=
  haveI := isGeneratedBy_unitInterval_prod.{u} X
  (Homeomorph.prodComm I X).isQuotientMap.isGeneratedBy

instance isGeneratedBy_mcone {U' A' : Type u} [TopologicalSpace U'] [TopologicalSpace A']
    [IsGeneratedBy tests.{u} U'] [IsGeneratedBy tests.{u} A'] (g : C(U', A')) :
    IsGeneratedBy tests.{u} (MCone g) :=
  inferInstanceAs (IsGeneratedBy tests.{u} (Quot (MRel g)))

/-- Finite `k`-products of quotient maps of `k`-spaces over an arbitrary finite index. -/
theorem isQuotientMap_kifyMap_piMap' {κ : Type} [Fintype κ] {X Y : κ → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, IsGeneratedBy tests.{u} (X i)]
    [∀ i, IsGeneratedBy tests.{u} (Y i)] {q : ∀ i, C(X i, Y i)} (hq : ∀ i, IsQuotientMap (q i)) :
    IsQuotientMap (kifyMap.{u} (ContinuousMap.piMap q)) := by
  let e := (Fintype.equivFin κ).symm
  let φX := kifyHomeomorph.{u} (Homeomorph.piCongrLeft (Y := X) e).symm
  let φY := kifyHomeomorph.{u} (Homeomorph.piCongrLeft (Y := Y) e).symm
  have h := isQuotientMap_kifyMap_piMap (A := fun i => X (e i)) (B := fun i => Y (e i))
    (q := fun i => q (e i)) fun i => hq (e i)
  have : (kifyMap.{u} (ContinuousMap.piMap q) : kify.{u} (∀ i, X i) → kify.{u} (∀ i, Y i)) =
      φY.symm ∘ kifyMap.{u} (ContinuousMap.piMap fun i => q (e i)) ∘ φX := by
    funext p
    apply φY.injective
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  rw [this]
  exact φY.symm.isQuotientMap.comp (h.comp φX.isQuotientMap)

theorem isQuotientMap_chartQ [Fintype ι] [∀ j, IsGeneratedBy tests.{u} (U j)]
    [∀ j, IsGeneratedBy tests.{u} (A j)] : IsQuotientMap (chartQ f) :=
  isQuotientMap_smashMk.comp (isQuotientMap_kifyMap_piMap' fun j => isQuotientMap_mcMk)

theorem continuous_smashInv_chartQ [Nonempty ι] [Fintype ι] :
    Continuous fun c : Chart (U := U) (A := A) => (smashEquiv f).symm (chartQ f c) := by
  refine LocallyFinite.continuous (locallyFinite_of_finite _) (iUnion_region (finEquiv ι))
    isClosed_region
    fun sg => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have : (region sg).domRestrict (fun c : Chart (U := U) (A := A) => (smashEquiv f).symm (chartQ f c)) =
      fun c => mk (Z := coneSmash f) (top (Fintype.card ι - 1)) (stPt sg c.1) (stW sg c) :=
    funext fun c => smashEquiv_symm_staircase f sg c
  rw [this]
  exact (continuous_mk (Z := coneSmash f) (top (Fintype.card ι - 1))).comp
    (((continuous_stPt sg).comp continuous_subtype_val).prodMk (continuous_stW sg))

theorem continuous_smashInv [Nonempty ι] [Fintype ι] [∀ j, IsGeneratedBy tests.{u} (U j)]
    [∀ j, IsGeneratedBy tests.{u} (A j)] : Continuous (smashEquiv f).symm :=
  (isQuotientMap_chartQ f).continuous_iff.2 (continuous_smashInv_chartQ f)

/-- **The finite interval-cone smash realization (ordinary coend)**:
`Q(⋀ⱼ C(fⱼ)) ≃ₜ ⋀ⱼ M(fⱼ)`, the forward map being the coordinate interval map. -/
def smashHomeo [Nonempty ι] [Fintype ι] [∀ j, IsGeneratedBy tests.{u} (U j)] [∀ j, IsGeneratedBy tests.{u} (A j)] :
    Q (coneSmash f) ≃ₜ MSmash f where
  toEquiv := smashEquiv f
  continuous_toFun := (smashFwd f).continuous
  continuous_invFun := continuous_smashInv f

/-- **The finite interval-cone smash realization**: `Q_k(⋀ⱼ C(fⱼ)) ≃ₜ ⋀ⱼ M(fⱼ)`. -/
def smashHomeoK [Nonempty ι] [Fintype ι] [∀ j, IsGeneratedBy tests.{u} (U j)] [∀ j, IsGeneratedBy tests.{u} (A j)] :
    Qk (coneSmash f) ≃ₜ MSmash f :=
  (kifyHomeomorph (smashHomeo f)).trans (IsGeneratedBy.homeomorph (X := tests.{u}) (Y := MSmash f))

theorem smashHomeo_apply [Nonempty ι] [Fintype ι] [∀ j, IsGeneratedBy tests.{u} (U j)] [∀ j, IsGeneratedBy tests.{u} (A j)]
    (s : SimplexCategory) (x : ∀ j, CP (U := U) (A := A) j s) (t : Δ.{u} s) :
    smashHomeo f (mk (Z := coneSmash f) s (smashOf x) t) = smashOf fun j => fwdFun (f j) s (x j, t) :=
  rfl

end StableAdams.SimplicialSpaceRealization
