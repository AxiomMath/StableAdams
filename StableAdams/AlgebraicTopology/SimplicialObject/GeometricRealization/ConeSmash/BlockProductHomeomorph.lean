module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.BlockProduct
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.StaircaseWeights
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.Homeomorph
import Mathlib.Data.Fin.Tuple.Sort
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block-product realization homeomorphism

For a finite type of blocks `β`, finite families `f b j : U b j → A b j` (`j : κ b`, empty families
allowed) of compactly generated spaces and any constant space `K`:

* `blockFwd_surjective`: staircases in degree `N = #(Σ b, κ b)` over the ordering regions of all
  coordinate values (no nonemptiness needed);
* **`blockHomeo : Q(K ×ₖ ∏ₖ_b ⋀ⱼ C(f b j)) ≃ₜ K ×ₖ ∏ₖ_b ⋀ⱼ M(f b j)`** and `blockHomeoK` for `Q_k`,
  with its value on generators `blockHomeo_mk`.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {β : Type} {κ : β → Type} {U A : ∀ b, κ b → Type u} [∀ b j, TopologicalSpace (U b j)]
  [∀ b j, TopologicalSpace (A b j)] (f : ∀ b j, C(U b j, A b j)) (K : Type u) [TopologicalSpace K]

/-! ### Charts and regions -/

/-- The block chart `K ×ₖ ∏ₖ_b k(∏ⱼ (* ⊔ A b j ⊔ U b j × I))`. -/
abbrev ChartB : Type u := kify.{u} (K × ∀ b, Chart (U := U b) (A := A b))

/-- The block chart map. -/
def chartB : C(ChartB (U := U) (A := A) K, RB f K) :=
  kifyMap ((ContinuousMap.id K).prodMap (ContinuousMap.piMap fun b => chartQ (f b)))

theorem chartB_apply (c : ChartB (U := U) (A := A) K) :
    chartB f K c = WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv c).1,
      fun b => chartQ (f b) ((WithGeneratedByTopology.equiv c).2 b)) := rfl

/-- Coordinate values of a block chart point. -/
def cvalB (c : ChartB (U := U) (A := A) K) (q : Σ b, κ b) : ℝ :=
  cval ((WithGeneratedByTopology.equiv c).2 q.1) q.2

theorem continuous_cvalB (q : Σ b, κ b) :
    Continuous fun c : ChartB (U := U) (A := A) K => cvalB K c q :=
  (continuous_cval q.2).comp ((continuous_apply q.1).comp
    (continuous_snd.comp WithGeneratedByTopology.continuous_equiv))

theorem cvalB_mem (c : ChartB (U := U) (A := A) K) (q : Σ b, κ b) :
    0 ≤ cvalB K c q ∧ cvalB K c q ≤ 1 :=
  (val (WithGeneratedByTopology.equiv ((WithGeneratedByTopology.equiv c).2 q.1) q.2)).2

/-- The ordering region of `sg`. -/
def regionB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) : Set (ChartB (U := U) (A := A) K) :=
  {c | Monotone fun k => cvalB K c (sg k)}

theorem isClosed_regionB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) :
    IsClosed (regionB (U := U) (A := A) K sg) := by
  have : regionB (U := U) (A := A) K sg = ⋂ k, ⋂ k', ⋂ (_ : k ≤ k'),
      {c | cvalB K c (sg k) ≤ cvalB K c (sg k')} := by
    ext c; simp [regionB, Monotone]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun k' => isClosed_iInter fun _ =>
    isClosed_le (continuous_cvalB K _) (continuous_cvalB K _)

theorem iUnion_regionB {N : ℕ} (e₀ : Fin N ≃ Σ b, κ b) :
    ⋃ sg : Fin N ≃ Σ b, κ b, regionB (U := U) (A := A) K sg = Set.univ :=
  Set.eq_univ_of_forall fun c => Set.mem_iUnion.2 ⟨(Tuple.sort fun k => cvalB K c (e₀ k)).trans e₀,
    Tuple.monotone_sort (fun k => cvalB K c (e₀ k))⟩

/-! ### The staircase generator in degree `N` -/

/-- The staircase weights on a region. -/
def stWB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (c : regionB (U := U) (A := A) K sg) :
    Δ.{u} (SimplexCategory.mk N) :=
  stWN (fun k => cvalB K c.1 (sg k)) c.2 (fun k => (cvalB_mem K c.1 (sg k)).1)
    (fun k => (cvalB_mem K c.1 (sg k)).2)

theorem continuous_stWB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) :
    Continuous (stWB (U := U) (A := A) K sg) := by
  refine (SimplexCategory.toTopSet (SimplexCategory.mk N)).symm.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  have hext : ∀ k : ℕ, Continuous fun c : regionB (U := U) (A := A) K sg =>
      extN (fun j => cvalB K c.1 (sg j)) k := fun k => by
    unfold extN
    split_ifs <;>
      first | exact continuous_const | exact (continuous_cvalB K _).comp continuous_subtype_val
  exact (hext _).sub (hext _)

/-- The staircase label of coordinate `q`. -/
def stLabB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (q : Σ b, κ b) : Lab (SimplexCategory.mk N) :=
  ⟨thrLab (thN (sg.symm q)), thrLab_surjective (thN_ne_zero _)⟩

/-- The staircase coordinate. -/
def stOneB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (q : Σ b, κ b) :
    CH (U := U q.1) (A := A q.1) q.2 → ConePt (U := U q.1 q.2) (A := A q.1 q.2) (SimplexCategory.mk N)
  | .inl _ => .inl ()
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (x, _)) => .inr (.inr (stLabB sg q, x))

theorem continuous_stOneB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (q : Σ b, κ b) :
    Continuous (stOneB (U := U) (A := A) sg q) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨continuous_inr.comp continuous_inl,
    continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk continuous_fst))⟩⟩

theorem tau_stLabB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (c : regionB (U := U) (A := A) K sg)
    (q : Σ b, κ b) : (tau (stLabB sg q).1 (stWB K sg c) : ℝ) = cvalB K c.1 q := by
  rw [stLabB, tau_thrLab, stWB]
  exact (tail_stWN.{u} (fun k => cvalB K c.1 (sg k)) _ _ _ (sg.symm q)).trans
    (congrArg (cvalB K c.1) (sg.apply_symm_apply q))

/-- The staircase block point. -/
def stPtB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (c : ChartB (U := U) (A := A) K) :
    BPt (U := U) (A := A) K (SimplexCategory.mk N) :=
  bOf K (WithGeneratedByTopology.equiv c).1 fun q =>
    stOneB sg q (WithGeneratedByTopology.equiv ((WithGeneratedByTopology.equiv c).2 q.1) q.2)

theorem continuous_stPtB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) :
    Continuous (stPtB (U := U) (A := A) K sg) := by
  have hH : ∀ b, Continuous fun c' : Chart (U := U b) (A := A b) =>
      (smashOf fun j => stOneB sg ⟨b, j⟩ (WithGeneratedByTopology.equiv c' j) :
        DPt (U := U b) (A := A b) (SimplexCategory.mk N)) := fun b =>
    smashMk.continuous.comp (continuous_kifyPi_of fun j =>
      (continuous_stOneB sg ⟨b, j⟩).comp (continuous_kifyPi_apply j))
  have he := WithGeneratedByTopology.continuous_equiv (X := tests.{u})
    (Y := K × ∀ b, Chart (U := U b) (A := A b))
  exact continuous_symm_comp ((continuous_fst.comp he).prodMk (continuous_pi fun b =>
    (hH b).comp ((continuous_apply b).comp (continuous_snd.comp he))))

/-- **The block staircase has the right coordinates.** -/
theorem fwd_staircaseB {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (c : regionB (U := U) (A := A) K sg) :
    blockFwd f K (mk (Z := blockProd f K) (SimplexCategory.mk N) (stPtB K sg c.1) (stWB K sg c)) =
      chartB f K c.1 := by
  rw [stPtB, blockFwd_mk, chartB_apply]
  congr 2
  funext b
  rw [chartQ_apply]
  congr 1
  funext j
  have hj := tau_stLabB K sg c ⟨b, j⟩
  revert hj
  unfold cvalB cval
  dsimp only
  rcases WithGeneratedByTopology.equiv ((WithGeneratedByTopology.equiv c.1).2 b) j with
    _ | a | ⟨x, τ⟩ <;> intro hj
  · rfl
  · rfl
  · change mcU x (tau (stLabB sg ⟨b, j⟩).1 (stWB K sg c)) = mcU x τ
    congr 1
    exact Subtype.ext hj

variable [Fintype β] [∀ b, Fintype (κ b)]

/-- The enumeration of all coordinates. -/
def enumB : Fin (Fintype.card (Σ b, κ b)) ≃ Σ b, κ b := (Fintype.equivFin _).symm

theorem blockFwd_surjective : Function.Surjective (blockFwd f K) := by
  intro y
  choose x hx using fun b => smashOf_surjective ((WithGeneratedByTopology.equiv y).2 b)
  choose p hp using fun b j => Quot.exists_rep (x b j)
  let c : ChartB (U := U) (A := A) K := WithGeneratedByTopology.equiv.symm
    ((WithGeneratedByTopology.equiv y).1, fun b => WithGeneratedByTopology.equiv.symm (p b))
  have hc : c ∈ regionB K ((Tuple.sort fun k => cvalB K c (enumB k)).trans enumB) :=
    Tuple.monotone_sort (fun k => cvalB K c (enumB k))
  refine ⟨_, (fwd_staircaseB f K _ ⟨c, hc⟩).trans ?_⟩
  rw [chartB_apply]
  apply WithGeneratedByTopology.equiv.injective
  rw [Equiv.apply_symm_apply]
  change ((WithGeneratedByTopology.equiv y).1, fun b => smashOf fun j => Quot.mk _ (p b j)) = _
  ext
  · rfl
  · rename_i b
    change (smashOf fun j => Quot.mk _ (p b j) : MSmash (f b)) = _
    rw [← hx b]
    congr 1
    funext j
    exact hp b j

/-- The bijective comparison. -/
def blockEquiv : Q (blockProd f K) ≃ RB f K :=
  Equiv.ofBijective (blockFwd f K) ⟨blockFwd_injective f K, blockFwd_surjective f K⟩

theorem blockEquiv_symm_staircase {N : ℕ} (sg : Fin N ≃ Σ b, κ b) (c : regionB (U := U) (A := A) K sg) :
    (blockEquiv f K).symm (chartB f K c.1) =
      mk (Z := blockProd f K) (SimplexCategory.mk N) (stPtB K sg c.1) (stWB K sg c) := by
  rw [Equiv.symm_apply_eq]
  exact (fwd_staircaseB f K sg c).symm

variable [∀ b j, IsGeneratedBy tests.{u} (U b j)] [∀ b j, IsGeneratedBy tests.{u} (A b j)]

theorem isQuotientMap_chartB : IsQuotientMap (chartB f K) := by
  let φX := (kProdKifyHomeomorph.{u} K (∀ b, Chart (U := U b) (A := A b))).symm
  let φY := kProdKifyHomeomorph.{u} K (∀ b, MSmash (f b))
  have hq : IsQuotientMap (kifyMap.{u} (ContinuousMap.piMap fun b => chartQ (f b))) :=
    isQuotientMap_kifyMap_piMap' fun b => isQuotientMap_chartQ (f b)
  have h := isQuotientMap_kProdMap_id_left (T := K) hq
  have : (chartB f K : ChartB (U := U) (A := A) K → RB f K) =
      φY ∘ kProdMap.{u} (ContinuousMap.id K) (kifyMap.{u} (ContinuousMap.piMap fun b => chartQ (f b))) ∘ φX := by
    funext c
    rfl
  rw [this]
  exact φY.isQuotientMap.comp (h.comp φX.isQuotientMap)

omit [∀ b j, IsGeneratedBy tests.{u} (U b j)] [∀ b j, IsGeneratedBy tests.{u} (A b j)] in
theorem continuous_blockInv_chartB :
    Continuous fun c : ChartB (U := U) (A := A) K => (blockEquiv f K).symm (chartB f K c) := by
  refine LocallyFinite.continuous (locallyFinite_of_finite _) (iUnion_regionB K enumB)
    (isClosed_regionB K) fun sg => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have : (regionB K sg).domRestrict
      (fun c : ChartB (U := U) (A := A) K => (blockEquiv f K).symm (chartB f K c)) =
      fun c => mk (Z := blockProd f K) (SimplexCategory.mk _) (stPtB K sg c.1) (stWB K sg c) :=
    funext fun c => blockEquiv_symm_staircase f K sg c
  rw [this]
  exact (continuous_mk (Z := blockProd f K) _).comp
    (((continuous_stPtB K sg).comp continuous_subtype_val).prodMk (continuous_stWB K sg))

/-- **The block-product realization** `Q(K ×ₖ ∏ₖ_b ⋀ⱼ C(f b j)) ≃ₜ K ×ₖ ∏ₖ_b ⋀ⱼ M(f b j)`. -/
def blockHomeo : Q (blockProd f K) ≃ₜ RB f K where
  toEquiv := blockEquiv f K
  continuous_toFun := (blockFwd f K).continuous
  continuous_invFun := (isQuotientMap_chartB f K).continuous_iff.2 (continuous_blockInv_chartB f K)

/-- **The block-product realization for `Q_k`.** -/
def blockHomeoK : Qk (blockProd f K) ≃ₜ RB f K :=
  (kifyHomeomorph (blockHomeo f K)).trans (IsGeneratedBy.homeomorph (X := tests.{u}) (Y := RB f K))

theorem blockHomeo_mk (s : SimplexCategory) (k : K) (x : FT (U := U) (A := A) s) (t : Δ.{u} s) :
    blockHomeo f K (mk (Z := blockProd f K) s (bOf K k x) t) =
      WithGeneratedByTopology.equiv.symm (k, fun b => smashOf fun j =>
        fwdFun (f b j) s (x ⟨b, j⟩, t)) := rfl

end StableAdams.SimplicialSpaceRealization
