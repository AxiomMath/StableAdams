module

public import StableAdams.Topology.CWComplex.Attachment.SequentialColimit
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-!
# High-dimensional cells preserve path-connectedness and simple connectivity

* `pathSurgery`: for an open cover of `Y` by `U` and sets `V k` with every `V k` simply
  connected, every `V k ∩ U` path connected and `V k ∩ V l ⊆ U` for `k ≠ l`, every path with
  endpoints in `U` is homotopic rel endpoints to a path in `U`.
* `pathConnectedSpace_diskAttach`, `simplyConnectedSpace_diskAttach`: attaching a family of
  disks of dimension `≥ 1` (resp. `≥ 2`) along the actual quotient `DiskAttach n a` preserves
  path-connectedness (resp. simple connectivity). No separation, compact generation or
  well-pointedness of `X` is used.
* `pathConnectedSpace_colim_diskSteps`, `simplyConnectedSpace_colim_diskSteps`: the same for the
  sequential colimit `Colim f` (weak final topology) of such attachments.

The open sets are the collar `U = X ∪ {‖v‖ > 2/3}` and the open cells `V_i` (images of the open
unit balls, sup norm); `U` deformation retracts onto `X` by the radial map
`v ↦ ((1 - t) + t / max ‖v‖ (2/3)) • v`.
-/

open Topology Set Metric unitInterval StableAdams.ArithmeticFractureSquare.NDR

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

local notation "⟪" γ "⟫" => Path.Homotopic.Quotient.mk γ

section Surgery

variable {Y : Type v} [TopologicalSpace Y] {κ : Type x} {U : Set Y} {V : κ → Set Y}

theorem homotopic_of_range_subset_isSimplyConnected {S : Set Y} (hS : IsSimplyConnected S)
    {p q : Y} (γ γ' : Path p q) (hγ : range γ ⊆ S) (hγ' : range γ' ⊆ S) : γ.Homotopic γ' := by
  have := hS.simplyConnectedSpace
  have hp : p ∈ S := hγ ⟨0, γ.source⟩
  have hq : q ∈ S := hγ ⟨1, γ.target⟩
  let lift : ∀ (δ : Path p q), range δ ⊆ S → Path (⟨p, hp⟩ : S) ⟨q, hq⟩ := fun δ hδ =>
    { toFun := fun t => ⟨δ t, hδ ⟨t, rfl⟩⟩
      continuous_toFun := δ.continuous.subtype_mk _
      source' := Subtype.ext δ.source
      target' := Subtype.ext δ.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift γ' hγ')).map
    ⟨Subtype.val, continuous_subtype_val⟩

open Path.Homotopic.Quotient in
/-- **Path surgery.** Let `U` and the `V k` be open sets covering `Y`, with
every `V k` simply connected, every `V k ∩ U` path connected, and `V k ∩ V l ⊆ U` for `k ≠ l`.
Then every path with endpoints in `U` is homotopic rel endpoints to a path in `U`. -/
theorem pathSurgery (hU : IsOpen U) (hV : ∀ k, IsOpen (V k))
    (hcov : ∀ y, y ∈ U ∨ ∃ k, y ∈ V k) (hsc : ∀ k, IsSimplyConnected (V k))
    (hVU : ∀ k, IsPathConnected (V k ∩ U)) (hdisj : ∀ k l, k ≠ l → V k ∩ V l ⊆ U)
    {x y : Y} (hx : x ∈ U) (hy : y ∈ U) (γ : Path x y) :
    ∃ γ' : Path x y, range γ' ⊆ U ∧ γ.Homotopic γ' := by
  -- anchors
  have hanc : ∀ z : Y, ∃ (p : Y) (c : Path z p), p ∈ U ∧ (z ∈ U → ∀ t, c t = z) ∧
      (z ∉ U → ∃ k, range c ⊆ V k) := by
    intro z
    by_cases hz : z ∈ U
    · exact ⟨z, Path.refl z, hz, fun _ _ => rfl, fun h => absurd hz h⟩
    · obtain ⟨k, hk⟩ := (hcov z).resolve_left hz
      obtain ⟨w, hw⟩ := (hVU k).nonempty
      have hj : JoinedIn (V k) z w := (hsc k).isPathConnected.joinedIn z hk w hw.1
      exact ⟨w, hj.somePath, hw.2, fun h => absurd h hz,
        fun _ => ⟨k, range_subset_iff.2 hj.somePath_mem⟩⟩
  choose P c hPU hcU hcV using hanc
  -- the anchored range of a constant anchor
  have hcrange : ∀ z, z ∈ U → range (c z) ⊆ U := by
    rintro z hz _ ⟨t, rfl⟩; rw [hcU z hz t]; exact hz
  have hcVk : ∀ z k, z ∈ V k → range (c z) ⊆ V k := by
    intro z k hzk
    by_cases hz : z ∈ U
    · rintro _ ⟨t, rfl⟩; rw [hcU z hz t]; exact hzk
    · obtain ⟨k', hk'⟩ := hcV z hz
      have hz' : z ∈ V k' := hk' ⟨0, (c z).source⟩
      by_cases hkk : k = k'
      · exact hkk ▸ hk'
      · exact absurd (hdisj k k' hkk ⟨hzk, hz'⟩) hz
  -- the predicate
  let G : ∀ {z w : Y}, Path z w → Prop := fun {z w} γ =>
    ∃ δ : Path (P z) (P w), range δ ⊆ U ∧ ⟪(c z).symm.trans (γ.trans (c w))⟫ = ⟪δ⟫
  have G_hom : ∀ {z w : Y} {γ γ' : Path z w}, γ.Homotopic γ' → G γ → G γ' := by
    rintro z w γ γ' h ⟨δ, hδ, e⟩
    refine ⟨δ, hδ, ?_⟩
    rw [← e, mk_trans, mk_trans, mk_trans, mk_trans, eq.2 h]
  have G_trans : ∀ {z w v : Y} {γ : Path z w} {γ' : Path w v}, G γ → G γ' → G (γ.trans γ') := by
    rintro z w v γ γ' ⟨δ, hδ, e⟩ ⟨δ', hδ', e'⟩
    refine ⟨δ.trans δ', by rw [Path.trans_range]; exact union_subset hδ hδ', ?_⟩
    rw [mk_trans δ δ', ← e, ← e']
    simp only [mk_trans, mk_symm, trans_assoc]
    rw [← trans_assoc (mk (c w)) (symm (mk (c w))), trans_symm, refl_trans]
  have G_symm : ∀ {z w : Y} {γ : Path z w}, G γ → G γ.symm := by
    rintro z w γ ⟨δ, hδ, e⟩
    refine ⟨δ.symm, by rw [Path.symm_range]; exact hδ, ?_⟩
    rw [mk_symm, ← e, ← mk_symm, Path.trans_symm, Path.trans_symm, Path.symm_symm]
    simp only [mk_trans, mk_symm, trans_assoc]
  have G_local : ∀ {z w : Y} (γ : Path z w), (range γ ⊆ U ∨ ∃ k, range γ ⊆ V k) → G γ := by
    rintro z w γ (h | ⟨k, h⟩)
    · have hz : z ∈ U := h ⟨0, γ.source⟩
      have hw : w ∈ U := h ⟨1, γ.target⟩
      refine ⟨_, ?_, rfl⟩
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (hcrange z hz) (union_subset h (hcrange w hw))
    · have hz : z ∈ V k := h ⟨0, γ.source⟩
      have hw : w ∈ V k := h ⟨1, γ.target⟩
      have h1 := hcVk z k hz
      have h2 := hcVk w k hw
      have hPz : P z ∈ V k ∩ U := ⟨h1 ⟨1, (c z).target⟩, hPU z⟩
      have hPw : P w ∈ V k ∩ U := ⟨h2 ⟨1, (c w).target⟩, hPU w⟩
      have hj := (hVU k).joinedIn _ hPz _ hPw
      refine ⟨hj.somePath, fun _ ⟨t, ht⟩ => ht ▸ (hj.somePath_mem t).2, eq.2 ?_⟩
      refine homotopic_of_range_subset_isSimplyConnected (hsc k) _ _ ?_
        (fun _ ⟨t, ht⟩ => ht ▸ (hj.somePath_mem t).1)
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset h1 (union_subset h h2)
  -- connectedness along the parameter interval
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hloc : ∀ t : I, ∃ N : Set I, IsOpen N ∧ t ∈ N ∧
      ∀ s ∈ N, ∃ ρ : Path t s, G (ρ.map γ.continuous) := by
    intro t
    have hW : ∃ W : Set Y, IsOpen W ∧ γ t ∈ W ∧ (W = U ∨ ∃ k, W = V k) := by
      rcases hcov (γ t) with h | ⟨k, h⟩
      · exact ⟨U, hU, h, Or.inl rfl⟩
      · exact ⟨V k, hV k, h, Or.inr ⟨k, rfl⟩⟩
    obtain ⟨W, hWo, htW, hWc⟩ := hW
    have hO : IsOpen (γ ⁻¹' W) := hWo.preimage γ.continuous
    refine ⟨pathComponentIn (γ ⁻¹' W) t, hO.pathComponentIn t, mem_pathComponentIn_self htW,
      fun s hs => ?_⟩
    have hj : JoinedIn (γ ⁻¹' W) t s := hs
    refine ⟨hj.somePath, G_local _ ?_⟩
    have hr : range (hj.somePath.map γ.continuous) ⊆ W := by
      rintro _ ⟨r, rfl⟩; exact hj.somePath_mem r
    rcases hWc with rfl | ⟨k, rfl⟩
    · exact Or.inl hr
    · exact Or.inr ⟨k, hr⟩
  let S : Set I := {s | ∃ ρ : Path (0 : I) s, G (ρ.map γ.continuous)}
  have hS0 : (0 : I) ∈ S := by
    refine ⟨Path.refl 0, G_local _ ?_⟩
    rcases hcov (γ 0) with h | ⟨k, h⟩
    · exact Or.inl (by rintro _ ⟨r, rfl⟩; exact h)
    · exact Or.inr ⟨k, by rintro _ ⟨r, rfl⟩; exact h⟩
  have hSo : IsOpen S := by
    refine isOpen_iff_forall_mem_open.2 fun s ⟨ρ, hρ⟩ => ?_
    obtain ⟨N, hNo, hsN, hN⟩ := hloc s
    refine ⟨N, fun s' hs' => ?_, hNo, hsN⟩
    obtain ⟨ρ', hρ'⟩ := hN s' hs'
    exact ⟨ρ.trans ρ', by rw [Path.map_trans]; exact G_trans hρ hρ'⟩
  have hSc : IsOpen Sᶜ := by
    refine isOpen_iff_forall_mem_open.2 fun s hs => ?_
    obtain ⟨N, hNo, hsN, hN⟩ := hloc s
    refine ⟨N, fun s' hs' ⟨ρ, hρ⟩ => hs ?_, hNo, hsN⟩
    obtain ⟨ρ', hρ'⟩ := hN s' hs'
    exact ⟨ρ.trans ρ'.symm, by rw [Path.map_trans, ← Path.map_symm]; exact G_trans hρ (G_symm hρ')⟩
  have hS1 : (1 : I) ∈ S := by
    rw [(IsClopen.eq_univ ⟨isOpen_compl_iff.1 hSc, hSo⟩ ⟨0, hS0⟩)]; trivial
  obtain ⟨ρ, hρ⟩ := hS1
  let ι₁ : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have hρι : ρ.Homotopic ι₁ := SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨δ, hδ, e⟩ := G_hom (hρι.map ⟨γ, γ.continuous⟩) hρ
  have h0 : γ 0 ∈ U := by rw [γ.source]; exact hx
  have h1 : γ 1 ∈ U := by rw [γ.target]; exact hy
  let μ : Path (γ 0) (γ 1) := (c (γ 0)).trans (δ.trans (c (γ 1)).symm)
  have hμ : (ι₁.map γ.continuous).Homotopic μ := by
    rw [← eq]
    simp only [μ, mk_trans, mk_symm, ← e, trans_assoc]
    simp
    rw [← trans_assoc, trans_symm, refl_trans]
  refine ⟨μ.cast γ.source.symm γ.target.symm, ?_, ?_⟩
  · change range μ ⊆ U
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (hcrange _ h0) (union_subset hδ (hcrange _ h1))
  · exact hμ.pathCast γ.source.symm γ.target.symm

end Surgery

section Disk

variable {ι : Type u} {n : ι → ℕ} {X : Type w} [TopologicalSpace X]
  (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X))

/-- The base inclusion `X → X ∪ ⊔ D^{n_i}`. -/
abbrev diskBase : C(X, DiskAttach n a) :=
  inBase (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a

/-- The characteristic map `D^{n_i} → X ∪ ⊔ D^{n_i}`. -/
abbrev diskCell (i : ι) : C(closedBall (0 : Fin (n i) → ℝ) 1, DiskAttach n a) :=
  inCell (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a i

theorem diskCell_eq_diskBase_iff (i : ι) (b : closedBall (0 : Fin (n i) → ℝ) 1) (x : X) :
    diskCell a i b = diskBase a x ↔ ∃ hb : (b : Fin (n i) → ℝ) ∈ sphere 0 1, a i ⟨b, hb⟩ = x :=
  inCell_eq_inBase_iff (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a i b x

theorem diskCell_of_norm_eq_one (i : ι) (b : closedBall (0 : Fin (n i) → ℝ) 1)
    (hb : ‖(b : Fin (n i) → ℝ)‖ = 1) :
    diskCell a i b = diskBase a (a i ⟨b, mem_sphere_zero_iff_norm.2 hb⟩) :=
  (diskCell_eq_diskBase_iff a i b _).2 ⟨_, rfl⟩

theorem norm_lt_one_of_notMem {m : ℕ} (b : closedBall (0 : Fin m → ℝ) 1)
    (hb : (b : Fin m → ℝ) ∉ sphere 0 1) : ‖(b : Fin m → ℝ)‖ < 1 :=
  lt_of_le_of_ne (mem_closedBall_zero_iff.1 b.2) fun h => hb (mem_sphere_zero_iff_norm.2 h)

theorem diskCell_inj {i j : ι} {b : closedBall (0 : Fin (n i) → ℝ) 1}
    {b' : closedBall (0 : Fin (n j) → ℝ) 1} (hb : ‖(b : Fin (n i) → ℝ)‖ < 1)
    (h : diskCell a i b = diskCell a j b') :
    (⟨i, b⟩ : Σ k, closedBall (0 : Fin (n k) → ℝ) 1) = ⟨j, b'⟩ :=
  inCell_injective_off_base _ a (fun h' => (mem_sphere_zero_iff_norm.1 h').not_lt hb |>.elim) h

theorem disk_cases (p : DiskAttach n a) : (∃ x, p = diskBase a x) ∨
    ∃ i, ∃ b : closedBall (0 : Fin (n i) → ℝ) 1, ‖(b : Fin (n i) → ℝ)‖ < 1 ∧ p = diskCell a i b := by
  rcases Pushout.cases p with ⟨x, rfl⟩ | ⟨⟨i, b⟩, hb, rfl⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨i, b, norm_lt_one_of_notMem b hb, rfl⟩

/-- The open cell: the characteristic map on the open unit ball. -/
def ballMap (i : ι) : C(ball (0 : Fin (n i) → ℝ) 1, DiskAttach n a) :=
  (diskCell a i).comp ⟨fun b => ⟨b.1, ball_subset_closedBall b.2⟩, by fun_prop⟩

theorem ballMap_apply (i : ι) (o : ball (0 : Fin (n i) → ℝ) 1) :
    ballMap a i o = diskCell a i ⟨o.1, ball_subset_closedBall o.2⟩ := rfl

theorem diskBase_notMem_range_ballMap (i : ι) (x : X) : diskBase a x ∉ range (ballMap a i) := by
  rintro ⟨o, ho⟩
  obtain ⟨hs, -⟩ := (diskCell_eq_diskBase_iff a i _ x).1 ho
  exact (mem_sphere_zero_iff_norm.1 hs).not_lt (mem_ball_zero_iff.1 o.2)

theorem eq_of_diskCell_mem_range_ballMap {i j : ι} {b : closedBall (0 : Fin (n j) → ℝ) 1}
    (h : diskCell a j b ∈ range (ballMap a i)) : j = i := by
  obtain ⟨o, ho⟩ := h
  exact (congrArg Sigma.fst (diskCell_inj a (b := ⟨o.1, ball_subset_closedBall o.2⟩)
    (mem_ball_zero_iff.1 o.2) ho)).symm

theorem isOpenEmbedding_ballMap (i : ι) : IsOpenEmbedding (ballMap a i) := by
  refine .of_continuous_injective_isOpenMap (ballMap a i).continuous ?_ ?_
  · intro o o' h
    have := diskCell_inj a (b := ⟨o.1, ball_subset_closedBall o.2⟩)
      (mem_ball_zero_iff.1 o.2) h
    rw [Sigma.mk.inj_iff] at this
    have h2 := eq_of_heq this.2
    have h3 := congrArg Subtype.val h2
    exact Subtype.ext h3
  · intro O hO
    rw [← (isQuotientMap_attach _ a).isOpen_preimage, isOpen_sum_iff]
    refine ⟨isOpen_sigma_iff.2 fun j => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        have : (@Sigma.mk ι (fun k => closedBall (0 : Fin (n k) → ℝ) 1) j ⁻¹' (Sum.inl ⁻¹' (Pushout.mk ⁻¹' (ballMap a j '' O))) :
            Set (closedBall (0 : Fin (n j) → ℝ) 1)) =
            Subtype.val ⁻¹' (Subtype.val '' O) := by
          ext b
          simp only [mem_preimage, mem_image]
          constructor
          · rintro ⟨o, hoO, ho⟩
            have := diskCell_inj a (b := ⟨o.1, ball_subset_closedBall o.2⟩)
              (mem_ball_zero_iff.1 o.2) ho
            rw [Sigma.mk.inj_iff] at this
            exact ⟨o, hoO, congrArg Subtype.val (eq_of_heq this.2)⟩
          · rintro ⟨o, hoO, ho⟩
            refine ⟨o, hoO, ?_⟩
            exact congrArg (diskCell a j) (Subtype.ext ho)
        rw [this]
        exact (isOpen_ball.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
      · have : (@Sigma.mk ι (fun k => closedBall (0 : Fin (n k) → ℝ) 1) j ⁻¹' (Sum.inl ⁻¹' (Pushout.mk ⁻¹' (ballMap a i '' O))) :
            Set (closedBall (0 : Fin (n j) → ℝ) 1)) = ∅ := by
          ext b
          simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro o _ ho
          exact hji (eq_of_diskCell_mem_range_ballMap a ⟨o, ho⟩)
        rw [this]; exact isOpen_empty
    · have : (Sum.inr ⁻¹' (Pushout.mk ⁻¹' (ballMap a i '' O)) : Set X) = ∅ := by
        ext x
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro o _ ho
        exact diskBase_notMem_range_ballMap a i x ⟨o, ho⟩
      rw [this]; exact isOpen_empty


/-- The collar neighborhood `U` of `X`: `X` together with the points of radius `> 2/3`. -/
def collarSet : Set (DiskAttach n a) :=
  Pushout.mkSet {q : Σ i, closedBall (0 : Fin (n i) → ℝ) 1 | 2 / 3 < ‖(q.2 : Fin (n q.1) → ℝ)‖}
    univ fun q => by
      obtain ⟨⟨i, b⟩, hb⟩ := q
      have : ‖(b : Fin (n i) → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 hb
      simp only [mem_ofPred_eq, this, mem_univ, iff_true]
      norm_num

theorem diskCell_mem_collarSet_iff (i : ι) (b : closedBall (0 : Fin (n i) → ℝ) 1) :
    diskCell a i b ∈ collarSet a ↔ 2 / 3 < ‖(b : Fin (n i) → ℝ)‖ := Iff.rfl

theorem diskBase_mem_collarSet (x : X) : diskBase a x ∈ collarSet a := trivial

theorem isOpen_collarSet : IsOpen (collarSet a) :=
  Pushout.isOpen_mkSet _ (isOpen_sigma_iff.2 fun i =>
    (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val) :
      IsOpen {b : closedBall (0 : Fin (n i) → ℝ) 1 | 2 / 3 < ‖(b : Fin (n i) → ℝ)‖}))
    isOpen_univ

theorem collar_cover (p : DiskAttach n a) : p ∈ collarSet a ∨ ∃ i, p ∈ range (ballMap a i) := by
  rcases disk_cases a p with ⟨x, rfl⟩ | ⟨i, b, hb, rfl⟩
  · exact Or.inl (diskBase_mem_collarSet a x)
  · exact Or.inr ⟨i, ⟨b.1, mem_ball_zero_iff.2 hb⟩, rfl⟩

theorem range_ballMap_inter (i j : ι) (hij : i ≠ j) :
    range (ballMap a i) ∩ range (ballMap a j) ⊆ collarSet a := by
  rintro _ ⟨⟨o, rfl⟩, h⟩
  exact absurd (eq_of_diskCell_mem_range_ballMap a h) hij

theorem range_ballMap_inter_collarSet (i : ι) :
    range (ballMap a i) ∩ collarSet a =
      ballMap a i '' {o | 2 / 3 < ‖(o : Fin (n i) → ℝ)‖} := by
  ext p
  constructor
  · rintro ⟨⟨o, rfl⟩, h⟩
    exact ⟨o, h, rfl⟩
  · rintro ⟨o, h, rfl⟩
    exact ⟨⟨o, rfl⟩, h⟩

theorem isPathConnected_annulus {m : ℕ} (hm : 2 ≤ m) :
    IsPathConnected {v : Fin m → ℝ | 2 / 3 < ‖v‖ ∧ ‖v‖ < 1} := by
  have hrank : 1 < Module.rank ℝ (Fin m → ℝ) := by
    rw [rank_fin_fun]; exact_mod_cast hm
  have hS := (isPathConnected_sphere hrank (0 : Fin m → ℝ) zero_le_one).prod
    ((convex_Ioo (2 / 3 : ℝ) 1).isPathConnected (nonempty_Ioo.2 (by norm_num)))
  have e : {v : Fin m → ℝ | 2 / 3 < ‖v‖ ∧ ‖v‖ < 1} =
      (fun p : (Fin m → ℝ) × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioo (2 / 3) 1) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      have hv : 0 < ‖v‖ := lt_trans (by norm_num) h1
      refine ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨?_, h1, h2⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
      · simp only [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
    · rintro ⟨⟨θ, r⟩, ⟨hθ, hr1, hr2⟩, rfl⟩
      have : ‖r • θ‖ = r := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hθ, mul_one, Real.norm_eq_abs,
          abs_of_pos (lt_trans (by norm_num) hr1)]
      change 2 / 3 < ‖r • θ‖ ∧ ‖r • θ‖ < 1
      rw [this]; exact ⟨hr1, hr2⟩
  rw [e]
  exact hS.image (continuous_snd.smul continuous_fst)

theorem isPathConnected_range_ballMap_inter_collarSet (i : ι) (hi : 2 ≤ n i) :
    IsPathConnected (range (ballMap a i) ∩ collarSet a) := by
  rw [range_ballMap_inter_collarSet]
  have h := (isPathConnected_annulus hi).preimage_coe (U := ball (0 : Fin (n i) → ℝ) 1)
    fun v hv => mem_ball_zero_iff.2 hv.2
  have e : {o : ball (0 : Fin (n i) → ℝ) 1 | 2 / 3 < ‖(o : Fin (n i) → ℝ)‖} =
      ((↑) : ball (0 : Fin (n i) → ℝ) 1 → Fin (n i) → ℝ) ⁻¹'
        {v : Fin (n i) → ℝ | 2 / 3 < ‖v‖ ∧ ‖v‖ < 1} := by
    ext o
    exact ⟨fun h => ⟨h, mem_ball_zero_iff.1 o.2⟩, fun h => h.1⟩
  rw [e]
  exact h.image (ballMap a i).continuous

theorem isSimplyConnected_range_ballMap (i : ι) : IsSimplyConnected (range (ballMap a i)) := by
  have : ContractibleSpace (ball (0 : Fin (n i) → ℝ) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  rw [← image_univ, (isOpenEmbedding_ballMap a i).isEmbedding.isSimplyConnected_image]
  exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace


/-! ### The radial collar deformation -/

/-- The radial deformation `v ↦ ((1 - t) + t / max ‖v‖ (2/3)) • v` of the closed unit ball: it
fixes the unit sphere, and at time one pushes the shell `‖v‖ ≥ 2/3` onto the sphere. -/
def radial {m : ℕ} (t : I) (v : Fin m → ℝ) : Fin m → ℝ :=
  ((1 - (t : ℝ)) + (t : ℝ) / max ‖v‖ (2 / 3)) • v

theorem radial_factor_nonneg {m : ℕ} (t : I) (v : Fin m → ℝ) :
    0 ≤ (1 - (t : ℝ)) + (t : ℝ) / max ‖v‖ (2 / 3) :=
  add_nonneg (sub_nonneg.2 t.2.2) (div_nonneg t.2.1 (le_trans (by norm_num) (le_max_right _ _)))

theorem norm_radial {m : ℕ} (t : I) (v : Fin m → ℝ) :
    ‖radial t v‖ = ((1 - (t : ℝ)) + (t : ℝ) / max ‖v‖ (2 / 3)) * ‖v‖ := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radial_factor_nonneg t v)]

theorem norm_radial_le_one {m : ℕ} (t : I) {v : Fin m → ℝ} (hv : ‖v‖ ≤ 1) : ‖radial t v‖ ≤ 1 := by
  rw [norm_radial]
  have hM : 0 < max ‖v‖ (2 / 3) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : ‖v‖ / max ‖v‖ (2 / 3) ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) hM.le
  have e : ((1 - (t : ℝ)) + (t : ℝ) / max ‖v‖ (2 / 3)) * ‖v‖ =
      (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) * (‖v‖ / max ‖v‖ (2 / 3)) := by ring
  rw [e]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  nlinarith [mul_le_mul_of_nonneg_left hv ht1, mul_le_mul_of_nonneg_left h1 ht0]

theorem radial_of_norm_eq_one {m : ℕ} (t : I) {v : Fin m → ℝ} (hv : ‖v‖ = 1) :
    radial t v = v := by
  rw [radial, hv, max_eq_left (by norm_num : (2 / 3 : ℝ) ≤ 1), div_one, sub_add_cancel, one_smul]

theorem radial_zero {m : ℕ} (v : Fin m → ℝ) : radial 0 v = v := by
  simp [radial]

theorem norm_radial_one {m : ℕ} {v : Fin m → ℝ} (hv : 2 / 3 ≤ ‖v‖) : ‖radial 1 v‖ = 1 := by
  rw [norm_radial, max_eq_left hv]
  have : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv
  simp only [Icc.coe_one, sub_self, zero_add]
  rw [one_div, inv_mul_cancel₀ this.ne']

theorem continuous_radial {m : ℕ} :
    Continuous fun p : I × (Fin m → ℝ) => radial p.1 p.2 := by
  have ht : Continuous fun p : I × (Fin m → ℝ) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  show Continuous fun p : I × (Fin m → ℝ) => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) / max ‖p.2‖ (2 / 3)) • p.2
  have hn : Continuous fun p : I × (Fin m → ℝ) => max ‖p.2‖ (2 / 3 : ℝ) :=
    (continuous_norm.comp continuous_snd).max continuous_const
  exact ((continuous_const.sub ht).add (ht.div hn
    fun p => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')).smul continuous_snd

/-- The radial deformation on the closed ball. -/
def radialBall {m : ℕ} (t : I) (b : closedBall (0 : Fin m → ℝ) 1) : closedBall (0 : Fin m → ℝ) 1 :=
  ⟨radial t b, mem_closedBall_zero_iff.2 (norm_radial_le_one t (mem_closedBall_zero_iff.1 b.2))⟩

theorem continuous_radialBall {m : ℕ} :
    Continuous fun p : I × closedBall (0 : Fin m → ℝ) 1 => radialBall p.1 p.2 :=
  (continuous_radial.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- **The collar deformation** `H : Y × I → Y`, radial on each cell and stationary on `X`. -/
def deform : C(DiskAttach n a × I, DiskAttach n a) where
  toFun q := Pushout.desc (fun s : Σ i, closedBall (0 : Fin (n i) → ℝ) 1 =>
      diskCell a s.1 (radialBall q.2 s.2)) (diskBase a) (fun s => by
        obtain ⟨⟨i, b⟩, hb⟩ := s
        have hb' : ‖(b : Fin (n i) → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 hb
        have : radialBall q.2 b = b := Subtype.ext (radial_of_norm_eq_one q.2 hb')
        change diskCell a i (radialBall q.2 b) = _
        rw [this]
        exact Pushout.inB_eq_inX (f := sigmaAttach (fun _ => sphere_subset_closedBall) a)
          ⟨⟨i, b⟩, hb⟩) q.1
  continuous_toFun := by
    apply Pushout.continuous_prod_of
    swap
    · exact (diskBase a).continuous.comp continuous_fst
    have hc : Continuous fun r : Σ i, closedBall (0 : Fin (n i) → ℝ) 1 × I =>
        diskCell a r.1 (radialBall r.2.2 r.2.1) :=
      continuous_sigma fun i => (diskCell a i).continuous.comp
        (continuous_radialBall.comp (continuous_snd.prodMk continuous_fst))
    exact hc.comp Homeomorph.sigmaProdDistrib.continuous

theorem deform_diskCell (i : ι) (b : closedBall (0 : Fin (n i) → ℝ) 1) (t : I) :
    deform a (diskCell a i b, t) = diskCell a i (radialBall t b) := rfl

theorem deform_diskBase (x : X) (t : I) : deform a (diskBase a x, t) = diskBase a x := rfl

theorem deform_zero (p : DiskAttach n a) : deform a (p, 0) = p := by
  induction p using Pushout.ind with
  | hB s =>
    obtain ⟨i, b⟩ := s
    change diskCell a i (radialBall 0 b) = diskCell a i b
    rw [show radialBall 0 b = b from Subtype.ext (radial_zero _)]
  | hX x => rfl

theorem deform_one_mem (p : DiskAttach n a) (hp : p ∈ collarSet a) :
    deform a (p, 1) ∈ range (diskBase a) := by
  induction p using Pushout.ind with
  | hB s =>
    obtain ⟨i, b⟩ := s
    change diskCell a i (radialBall 1 b) ∈ _
    have hb : 2 / 3 < ‖(b : Fin (n i) → ℝ)‖ := hp
    rw [diskCell_of_norm_eq_one a i (radialBall 1 b) (norm_radial_one hb.le)]
    exact ⟨_, rfl⟩
  | hX x => exact ⟨x, rfl⟩

/-- A path lying in the image of an embedding is the image of a path. -/
theorem exists_path_of_range_subset {Q : Type v} {R : Type x} [TopologicalSpace Q] [TopologicalSpace R]
    {e : C(Q, R)} (he : IsEmbedding e) {x y : Q} (γ : Path (e x) (e y)) (hγ : range γ ⊆ range e) :
    ∃ δ : Path x y, δ.map e.continuous = γ := by
  let δ₀ : C(I, Q) := ⟨fun t => he.toHomeomorph.symm ⟨γ t, hγ ⟨t, rfl⟩⟩,
    he.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have hδ₀ : ∀ t, e (δ₀ t) = γ t := fun t =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨γ t, hγ ⟨t, rfl⟩⟩)
  refine ⟨⟨δ₀, he.injective ((hδ₀ 0).trans γ.source), he.injective ((hδ₀ 1).trans γ.target)⟩, ?_⟩
  ext t
  exact hδ₀ t

/-- **Retraction of the collar onto `X`.** A path of `Y` between points of `X` that stays in the
collar `U` is homotopic rel endpoints to the image of a path of `X`. -/
theorem exists_path_homotopic_of_range_subset_collarSet {x y : X}
    (γ : Path (diskBase a x) (diskBase a y)) (hγ : range γ ⊆ collarSet a) :
    ∃ δ : Path x y, γ.Homotopic (δ.map (diskBase a).continuous) := by
  let γ₁ : Path (diskBase a x) (diskBase a y) :=
    ⟨⟨fun t => deform a (γ t, 1), (deform a).continuous.comp (γ.continuous.prodMk continuous_const)⟩,
      by simp only [Path.source]; exact deform_diskBase a x 1,
      by simp only [Path.target]; exact deform_diskBase a y 1⟩
  have hhom : γ.Homotopic γ₁ := by
    refine ⟨{ toFun := fun q => deform a (γ q.2, q.1)
              continuous_toFun := (deform a).continuous.comp
                ((γ.continuous.comp continuous_snd).prodMk continuous_fst)
              map_zero_left := fun t => deform_zero a (γ t)
              map_one_left := fun t => rfl
              prop' := ?_ }⟩
    intro s t ht
    rcases ht with rfl | ht
    · show deform a (γ 0, s) = γ 0
      rw [γ.source]; exact deform_diskBase a x s
    · rw [mem_singleton_iff] at ht
      subst ht
      show deform a (γ 1, s) = γ 1
      rw [γ.target]; exact deform_diskBase a y s
  have hr : range γ₁ ⊆ range (diskBase a) := by
    rintro _ ⟨t, rfl⟩
    exact deform_one_mem a (γ t) (hγ ⟨t, rfl⟩)
  obtain ⟨δ, hδ⟩ := exists_path_of_range_subset
    (diskAttach_props.{u, w, 0} n a).1.isEmbedding γ₁ hr
  exact ⟨δ, hδ ▸ hhom⟩


/-- Every point of a disk attachment with positive-dimensional cells is joined to `X`. -/
theorem joined_diskBase (hn : ∀ i, 1 ≤ n i) [PathConnectedSpace X] (x₀ : X)
    (p : DiskAttach n a) : Joined (diskBase a x₀) p := by
  rcases disk_cases a p with ⟨x, rfl⟩ | ⟨i, b, -, rfl⟩
  · exact (PathConnectedSpace.joined x₀ x).map (diskBase a).continuous
  · have : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
    obtain ⟨θ, hθ⟩ := exists_norm_eq (Fin (n i) → ℝ) zero_le_one
    have : PathConnectedSpace (closedBall (0 : Fin (n i) → ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall 0 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    let θ' : closedBall (0 : Fin (n i) → ℝ) 1 := ⟨θ, mem_closedBall_zero_iff.2 hθ.le⟩
    have h1 : Joined (diskCell a i θ') (diskCell a i b) :=
      (PathConnectedSpace.joined θ' b).map (diskCell a i).continuous
    rw [diskCell_of_norm_eq_one a i θ' hθ] at h1
    exact ((PathConnectedSpace.joined x₀ _).map (diskBase a).continuous).trans h1

/-- **Path-connectedness of disk attachments.** Attaching any family of disks of positive
dimension to a path-connected space gives a path-connected space. -/
theorem pathConnectedSpace_diskAttach (hn : ∀ i, 1 ≤ n i) [PathConnectedSpace X] :
    PathConnectedSpace (DiskAttach n a) := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  exact ⟨⟨diskBase a x₀⟩, fun p q =>
    (joined_diskBase a hn x₀ p).symm.trans (joined_diskBase a hn x₀ q)⟩

/-- Paths of `X ∪ ⊔ D^{n_i}` (all `n_i ≥ 2`) between points of `X` come from paths of `X`. -/
theorem exists_path_homotopic_diskBase (hn : ∀ i, 2 ≤ n i) {x y : X}
    (γ : Path (diskBase a x) (diskBase a y)) :
    ∃ δ : Path x y, γ.Homotopic (δ.map (diskBase a).continuous) := by
  obtain ⟨γ', hγ', h⟩ := pathSurgery (isOpen_collarSet a)
    (fun i => (isOpenEmbedding_ballMap a i).isOpen_range) (collar_cover a)
    (isSimplyConnected_range_ballMap a)
    (fun i => isPathConnected_range_ballMap_inter_collarSet a i (hn i))
    (range_ballMap_inter a) (diskBase_mem_collarSet a x) (diskBase_mem_collarSet a y) γ
  obtain ⟨δ, hδ⟩ := exists_path_homotopic_of_range_subset_collarSet a γ' hγ'
  exact ⟨δ, h.trans hδ⟩

open Path.Homotopic.Quotient in
/-- **Simple connectivity of disk attachments.** Attaching any family of disks, all of dimension
at least two, to a simply connected space gives a simply connected space. -/
theorem simplyConnectedSpace_diskAttach (hn : ∀ i, 2 ≤ n i) [SimplyConnectedSpace X] :
    SimplyConnectedSpace (DiskAttach n a) := by
  have hn1 : ∀ i, 1 ≤ n i := fun i => le_trans (by norm_num) (hn i)
  have hpc := pathConnectedSpace_diskAttach a hn1
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨hpc, fun {p q} γ₁ γ₂ => ?_⟩
  have hbase : ∀ {x y : X} (γ γ' : Path (diskBase a x) (diskBase a y)), γ.Homotopic γ' := by
    intro x y γ γ'
    obtain ⟨δ, hδ⟩ := exists_path_homotopic_diskBase a hn γ
    obtain ⟨δ', hδ'⟩ := exists_path_homotopic_diskBase a hn γ'
    exact hδ.trans (((SimplyConnectedSpace.paths_homotopic δ δ').map (diskBase a)).trans hδ'.symm)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let cp := (joined_diskBase a hn1 x₀ p).somePath
  let cq := (joined_diskBase a hn1 x₀ q).somePath
  have key := hbase (cp.trans (γ₁.trans cq.symm)) (cp.trans (γ₂.trans cq.symm))
  rw [← eq] at key ⊢
  simp only [mk_trans, mk_symm] at key
  calc mk γ₁ = trans (symm (mk cp)) (trans (trans (mk cp) (trans (mk γ₁) (symm (mk cq))))
        (mk cq)) := by simp only [trans_assoc, symm_trans, trans_refl]; grind
    _ = trans (symm (mk cp)) (trans (trans (mk cp) (trans (mk γ₂) (symm (mk cq))))
        (mk cq)) := by rw [key]
    _ = mk γ₂ := by simp only [trans_assoc, symm_trans, trans_refl]; grind

end Disk

/-! ### Sequential unions -/

section Colim

variable {X : ℕ → Type w} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- A sequential colimit of path-connected stages is path-connected. -/
theorem pathConnectedSpace_colim (h : ∀ n, PathConnectedSpace (X n)) :
    PathConnectedSpace (Colim f) := by
  obtain ⟨z₀⟩ := (h 0).nonempty
  refine ⟨⟨stage f 0 z₀⟩, fun p q => ?_⟩
  obtain ⟨m, z, rfl⟩ := stage_surjective f p
  obtain ⟨k, z', rfl⟩ := stage_surjective f q
  have hj := ((h (max m k)).joined (emb f (le_max_left m k) z) (emb f (le_max_right m k) z')).map
    (stage f (max m k)).continuous
  rwa [stage_emb, stage_emb] at hj

/-- **Simple connectivity of sequential unions.** If the maps `X n → X (n+1)` are closed
embeddings whose new points are closed (as for actual attachments), and every stage is simply
connected, the colimit with the weak final topology is simply connected. -/
theorem simplyConnectedSpace_colim (hf : ∀ n, IsClosedEmbedding (f n))
    (hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))))
    (h : ∀ n, SimplyConnectedSpace (X n)) : SimplyConnectedSpace (Colim f) := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨pathConnectedSpace_colim f fun n => inferInstance, fun {p q} γ₁ γ₂ => ?_⟩
  obtain ⟨n₁, h₁, e₁⟩ := colim_exists_factor f hf hnew (γ₁ : C(I, Colim f))
  obtain ⟨n₂, h₂, e₂⟩ := colim_exists_factor f hf hnew (γ₂ : C(I, Colim f))
  have hr : ∀ (γ : Path p q) (m : ℕ) (g : C(I, X m)), (stage f m).comp g = (γ : C(I, Colim f)) →
      m ≤ max n₁ n₂ → range γ ⊆ range (stage f (max n₁ n₂)) := by
    rintro γ m g hg hm _ ⟨t, rfl⟩
    refine ⟨emb f hm (g t), ?_⟩
    rw [stage_emb]
    exact DFunLike.congr_fun hg t
  have hr₁ := hr γ₁ n₁ h₁ e₁ (le_max_left _ _)
  have hr₂ := hr γ₂ n₂ h₂ e₂ (le_max_right _ _)
  obtain ⟨zp, hzp⟩ := hr₁ ⟨0, γ₁.source⟩
  obtain ⟨zq, hzq⟩ := hr₁ ⟨1, γ₁.target⟩
  subst hzp hzq
  have he := (isClosedEmbedding_stage f hf (max n₁ n₂)).isEmbedding
  obtain ⟨δ₁, hδ₁⟩ := exists_path_of_range_subset he γ₁ hr₁
  obtain ⟨δ₂, hδ₂⟩ := exists_path_of_range_subset he γ₂ hr₂
  rw [← hδ₁, ← hδ₂]
  exact (SimplyConnectedSpace.paths_homotopic δ₁ δ₂).map (stage f (max n₁ n₂))

end Colim

/-! ### Disk attachment steps -/

section Steps

/-- `j : P → Q` is, up to a homeomorphism of `Q`, the base inclusion `P → P ∪ ⊔ D^{n_i}` of the
attachment of a family of disks all of dimension at least `d`. -/
def IsDiskStep (d : ℕ) {P : Type w} {Q : Type x} [TopologicalSpace P] [TopologicalSpace Q]
    (j : C(P, Q)) : Prop :=
  ∃ (ι : Type u) (n : ι → ℕ) (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, P))
    (e : Q ≃ₜ DiskAttach n a), (∀ i, d ≤ n i) ∧ ∀ z, e (j z) = diskBase a z

variable {d : ℕ} {P : Type w} {Q : Type x} [TopologicalSpace P] [TopologicalSpace Q]
  {j : C(P, Q)}

/-- A disk step is an attachment step (of relative CW pairs). -/
theorem IsDiskStep.isAttachStep (h : IsDiskStep.{u} d j) : IsAttachStep.{u, 0} j := by
  obtain ⟨ι, n, a, e, -, he⟩ := h
  exact ⟨ι, fun i => Fin (n i) → ℝ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => closedBall 0 1, fun _ => sphere 0 1, fun i => diskRelCW (n i),
    fun _ => sphere_subset_closedBall, a, e, he⟩

theorem IsDiskStep.pathConnectedSpace (h : IsDiskStep.{u} d j) (hd : 1 ≤ d)
    [PathConnectedSpace P] : PathConnectedSpace Q := by
  obtain ⟨ι, n, a, e, hn, -⟩ := h
  have := pathConnectedSpace_diskAttach a fun i => le_trans hd (hn i)
  exact e.symm.pathConnectedSpace

theorem IsDiskStep.simplyConnectedSpace (h : IsDiskStep.{u} d j) (hd : 2 ≤ d)
    [SimplyConnectedSpace P] : SimplyConnectedSpace Q := by
  obtain ⟨ι, n, a, e, hn, -⟩ := h
  have := simplyConnectedSpace_diskAttach a fun i => le_trans hd (hn i)
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable {X : ℕ → Type w} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- **High-cell connectivity, sequential unions of disk attachments.** For a sequence of
attachments of families of disks of dimension `≥ 1` (resp. `≥ 2`), the colimit with the weak
final topology is path-connected (resp. simply connected) when `X 0` is. -/
theorem pathConnectedSpace_colim_diskSteps (hstep : ∀ n, IsDiskStep.{u} 1 (f n))
    [PathConnectedSpace (X 0)] : PathConnectedSpace (Colim f) := by
  refine pathConnectedSpace_colim f fun n => ?_
  induction n with
  | zero => infer_instance
  | succ n ih => exact (hstep n).pathConnectedSpace le_rfl

theorem simplyConnectedSpace_colim_diskSteps (hstep : ∀ n, IsDiskStep.{u} 2 (f n))
    [SimplyConnectedSpace (X 0)] : SimplyConnectedSpace (Colim f) := by
  have hX : ∀ n, SimplyConnectedSpace (X n) := by
    intro n
    induction n with
    | zero => infer_instance
    | succ n ih => exact (hstep n).simplyConnectedSpace le_rfl
  exact simplyConnectedSpace_colim f (fun n => (hstep n).isAttachStep.props.1)
    (fun n => (hstep n).isAttachStep.props.2.1) hX

/-- **High-cell connectivity, sequential unions.** For a sequence of actual attachments of
families of disks all of dimension at least two, the colimit `X_∞` with the weak final topology
is path-connected, resp. simply connected, when `X 0` is. -/
theorem cw_high_cell_connectivity_colim (hstep : ∀ n, IsDiskStep.{u} 2 (f n)) :
    (PathConnectedSpace (X 0) → PathConnectedSpace (Colim f)) ∧
      (SimplyConnectedSpace (X 0) → SimplyConnectedSpace (Colim f)) := by
  refine ⟨fun _ => pathConnectedSpace_colim_diskSteps f fun n => ?_,
    fun _ => simplyConnectedSpace_colim_diskSteps f hstep⟩
  obtain ⟨ι, m, a, e, hm, he⟩ := hstep n
  exact ⟨ι, m, a, e, fun i => le_trans (by norm_num) (hm i), he⟩

end Steps

end

end StableAdams.ArithmeticFractureSquare.CWHEP
