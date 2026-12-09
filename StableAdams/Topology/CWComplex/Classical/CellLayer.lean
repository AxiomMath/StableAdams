module

public import StableAdams.Topology.Homotopy.Cube.SupNormBallHomeomorph
public import StableAdams.Topology.Homotopy.Cube.PuncturedDisk
public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import StableAdams.Topology.CWComplex.Classical.PushoutRecognition

@[expose] public section

/-!
# Layers of cells of a classical CW complex as `CellAttach` pushouts

Bridge between Mathlib's classical (relative) CW complexes (`RelCWComplex W D₀` in a Hausdorff
space `X`, sup-norm characteristic maps) and the cell attachments `CellAttach` (pushouts in
`TopCat` of the boundary inclusion of closed unit balls of a real inner product space).

* `LayerData P Q m K`: subcomplexes `P ≤ Q` of `W` such that the cells of `Q` not in `P` are
  exactly the `m`-cells `c k`, `k : K` (`c` injective).
* `cellFrontier_subset_of_layer`: the frontier of every such cell lies in `P`.
* `LayerData.attach`: `TopCat.of Q` is the attachment of `K` copies of the Euclidean `m`-disk
  `Eucl m` to `TopCat.of P` along the characteristic maps precomposed with the norm-preserving
  `ballHomeo`, with `j` the subspace inclusion (`LayerData.attach_j`). The pushout property is
  `isPushout_of_closed` with the weak topology of `W`.
* `isPushout_union`: for closed `P ⊆ Q, R` with `Q ∩ R = P`, the inclusions form a pushout
  `P → Q, R → Q ∪ R` in `TopCat`.
-/

open Set Metric Topology CategoryTheory Limits RelCWComplex

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.ArithmeticFractureSquare.CWCylinder

/-! ### Union pushouts -/

/-- The subspace inclusion as a `TopCat` morphism. -/
abbrev inc {X : Type u} [TopologicalSpace X] {P Q : Set X} (h : P ⊆ Q) :
    TopCat.of P ⟶ TopCat.of Q :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

theorem isPushout_union {X : Type u} [TopologicalSpace X] {P Q R : Set X} (hPQ : P ⊆ Q)
    (hPR : P ⊆ R) (hQR : Q ∩ R = P) (hQ : IsClosed Q) (hR : IsClosed R) :
    IsPushout (inc hPQ) (inc hPR) (inc (P := Q) (Q := Q ∪ R) subset_union_left)
      (inc (P := R) (Q := Q ∪ R) subset_union_right) := by
  have hQR' : IsClosed (Q ∪ R) := hQ.union hR
  refine isPushout_of_closed _ _ _ _ rfl ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z, hz | hz⟩
    · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
    · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
  · exact Set.inclusion_injective (subset_union_right : R ⊆ Q ∪ R)
  · intro d d' h
    exact Or.inl (Set.inclusion_injective (subset_union_left : Q ⊆ Q ∪ R) h)
  · intro d e h
    have h' : (d : X) = e := congrArg Subtype.val h
    have hP : (d : X) ∈ P := hQR ▸ ⟨d.2, h' ▸ e.2⟩
    exact ⟨⟨d, hP⟩, rfl, Subtype.ext h'⟩
  · intro Z hZR hZQ
    rw [hQR'.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
    have h1 := hR.isClosedEmbedding_subtypeVal.isClosedMap _ hZR
    have h2 := hQ.isClosedEmbedding_subtypeVal.isClosedMap _ hZQ
    convert h2.union h1 using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases z.2 with hq | hr
      · exact Or.inl ⟨⟨z, hq⟩, hz, rfl⟩
      · exact Or.inr ⟨⟨z, hr⟩, hz, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨_, hz, rfl⟩
      · exact ⟨_, hz, rfl⟩

/-! ### Layers -/

variable {X : Type u} [TopologicalSpace X] [T2Space X] {W D₀ : Set X} [RelCWComplex W D₀]

theorem openCell_eq_of_sigma {n m : ℕ} {i : cell W n} {j : cell W m}
    (h : (⟨n, i⟩ : Σ n, cell W n) = ⟨m, j⟩) : openCell n i = openCell m j := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
  cases eq_of_heq h'
  rfl

theorem closedCell_eq_of_sigma {n m : ℕ} {i : cell W n} {j : cell W m}
    (h : (⟨n, i⟩ : Σ n, cell W n) = ⟨m, j⟩) : closedCell n i = closedCell m j := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
  cases eq_of_heq h'
  rfl

/-- The cells of `Q` not in `P` are exactly the `m`-cells `c k`. -/
structure LayerData (P Q : Subcomplex W) (m : ℕ) (K : Type u) where
  le : P ≤ Q
  c : K → cell W m
  inj : Function.Injective c
  memQ : ∀ k, c k ∈ Q.I m
  notP : ∀ k, c k ∉ P.I m
  all : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → ∃ k, (⟨n, i⟩ : Σ n, cell W n) = ⟨m, c k⟩

/-- A point of `Q` in the `m`-skeleton lies in `P`, when all cells of `Q` not in `P` have
dimension `m`. -/
theorem mem_of_mem_skeletonLT {P Q : Subcomplex W} {m : ℕ} (hPQ : P ≤ Q)
    (hlay : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = m) {x : X} (hxQ : x ∈ (Q : Set X))
    (hx : x ∈ (skeletonLT W m : Set X)) : x ∈ (P : Set X) := by
  rcases mem_skeletonLT_iff.1 hx with hD | ⟨l, hl, i, hxi⟩
  · exact P.base_subset hD
  · have hiQ := mem_I_of_mem_openCell Q hxi hxQ
    by_cases hiP : i ∈ P.I l
    · exact openCell_subset_of_mem_I P hiP hxi
    · have := hlay l i hiQ hiP
      subst this
      exact absurd hl (lt_irrefl _)

theorem cellFrontier_subset_of_layer {P Q : Subcomplex W} {m : ℕ} (hPQ : P ≤ Q)
    (hlay : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = m) {i : cell W m}
    (hi : i ∈ Q.I m) : cellFrontier m i ⊆ (P : Set X) := fun _ hx =>
  mem_of_mem_skeletonLT hPQ hlay (Subcomplex.cellFrontier_subset_of_mem Q hi hx)
    (cellFrontier_subset_skeletonLT m i hx)

namespace LayerData

variable {P Q : Subcomplex W} {m : ℕ} {K : Type u} (L : LayerData P Q m K)

include L in
/-- `P ⊆ Q` as sets. -/
theorem sub : (P : Set X) ⊆ Q := L.le

include L in
theorem layer : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → n = m := by
  intro n i hQ hP
  obtain ⟨k, hk⟩ := L.all n i hQ hP
  exact congrArg Sigma.fst hk

/-- The characteristic map of the `k`-th cell on the Euclidean disk. -/
def charMap (k : K) (v : closedBall (0 : Eucl.{u} m) 1) : X :=
  map m (L.c k) ((ballHomeo.{u} m).symm v : Fin m → ℝ)

theorem continuous_charMap (k : K) : Continuous (L.charMap k) :=
  (continuousOn m (L.c k)).comp_continuous
    (continuous_subtype_val.comp (ballHomeo.{u} m).symm.continuous)
    (fun v => ((ballHomeo.{u} m).symm v).2)

theorem charMap_mem_closedCell (k : K) (v : closedBall (0 : Eucl.{u} m) 1) :
    L.charMap k v ∈ closedCell m (L.c k) :=
  ⟨_, ((ballHomeo.{u} m).symm v).2, rfl⟩

theorem charMap_mem_Q (k : K) (v : closedBall (0 : Eucl.{u} m) 1) :
    L.charMap k v ∈ (Q : Set X) :=
  Subcomplex.closedCell_subset_of_mem Q (L.memQ k) (L.charMap_mem_closedCell k v)

theorem charMap_mem_P {k : K} {v : closedBall (0 : Eucl.{u} m) 1}
    (hv : ‖(v : Eucl.{u} m)‖ = 1) : L.charMap k v ∈ (P : Set X) := by
  refine cellFrontier_subset_of_layer L.le L.layer (L.memQ k) ⟨_, ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm, norm_ballHomeo_symm, hv]

theorem charMap_mem_openCell {k : K} {v : closedBall (0 : Eucl.{u} m) 1}
    (hv : ‖(v : Eucl.{u} m)‖ < 1) : L.charMap k v ∈ openCell m (L.c k) := by
  refine ⟨_, ?_, rfl⟩
  rw [mem_ball_zero_iff, norm_ballHomeo_symm]; exact hv

theorem charMap_notMem_P {k : K} {v : closedBall (0 : Eucl.{u} m) 1}
    (hv : ‖(v : Eucl.{u} m)‖ < 1) : L.charMap k v ∉ (P : Set X) :=
  (Subcomplex.disjoint_openCell_subcomplex_of_not_mem P (L.notP k)).notMem_of_mem_left
    (L.charMap_mem_openCell hv)

/-- `Φ : ⊔_K D^m → Q`. -/
def Φ : TopCat.of (Disk (Eucl.{u} m) K) ⟶ TopCat.of (Q : Set X) :=
  TopCat.ofHom ⟨fun d => ⟨L.charMap d.1 d.2, L.charMap_mem_Q d.1 d.2⟩,
    continuous_sigma fun k => (L.continuous_charMap k).subtype_mk _⟩

/-- `α : ⊔_K S^{m-1} → P`. -/
def α : TopCat.of (Sph (Eucl.{u} m) K) ⟶ TopCat.of (P : Set X) :=
  TopCat.ofHom ⟨fun s => ⟨L.charMap s.1 ⟨s.2.1, sphere_subset_closedBall s.2.2⟩,
      L.charMap_mem_P (mem_sphere_zero_iff_norm.1 s.2.2)⟩,
    continuous_sigma fun k => ((L.continuous_charMap k).comp
      ((continuous_subtype_val.comp continuous_id).subtype_mk _)).subtype_mk _⟩

theorem Φ_apply (d : Disk (Eucl.{u} m) K) : ((L.Φ d : (Q : Set X)) : X) = L.charMap d.1 d.2 :=
  rfl

theorem w : TopCat.ofHom (sphInc (Eucl.{u} m) K) ≫ L.Φ = L.α ≫ inc L.sub := rfl

theorem charMap_injOn {k k' : K} {v v' : closedBall (0 : Eucl.{u} m) 1}
    (hv : ‖(v : Eucl.{u} m)‖ < 1) (hv' : ‖(v' : Eucl.{u} m)‖ < 1)
    (h : L.charMap k v = L.charMap k' v') : (⟨k, v⟩ : Disk (Eucl.{u} m) K) = ⟨k', v'⟩ := by
  have hne : ¬ Disjoint (openCell m (L.c k)) (openCell m (L.c k')) :=
    Set.not_disjoint_iff.2 ⟨_, L.charMap_mem_openCell hv, h ▸ L.charMap_mem_openCell hv'⟩
  have hkk : L.c k = L.c k' := eq_of_heq (Sigma.mk.inj (eq_of_not_disjoint_openCell hne)).2
  have := L.inj hkk
  subst this
  have hs : ∀ {u : closedBall (0 : Eucl.{u} m) 1}, ‖(u : Eucl.{u} m)‖ < 1 →
      ((ballHomeo.{u} m).symm u : Fin m → ℝ) ∈ (map m (L.c k)).source := by
    intro u hu
    rw [source_eq, mem_ball_zero_iff, norm_ballHomeo_symm]; exact hu
  have h2 := (map m (L.c k)).injOn (hs hv) (hs hv') h
  have h3 : (ballHomeo.{u} m).symm v = (ballHomeo.{u} m).symm v' := Subtype.ext h2
  rw [(ballHomeo.{u} m).symm.injective h3]

theorem norm_lt_or_eq (v : closedBall (0 : Eucl.{u} m) 1) :
    ‖(v : Eucl.{u} m)‖ < 1 ∨ ‖(v : Eucl.{u} m)‖ = 1 :=
  lt_or_eq_of_le (mem_closedBall_zero_iff.1 v.2)

theorem mem_range_sphInc {d : Disk (Eucl.{u} m) K} (hd : ‖(d.2 : Eucl.{u} m)‖ = 1) :
    d ∈ range (TopCat.ofHom (sphInc (Eucl.{u} m) K)) :=
  ⟨⟨d.1, ⟨d.2, mem_sphere_zero_iff_norm.2 hd⟩⟩, rfl⟩

/-- **The layer as a cell attachment.** -/
theorem isPushout : IsPushout (TopCat.ofHom (sphInc (Eucl.{u} m) K)) L.α L.Φ (inc L.sub) := by
  refine isPushout_of_closed _ _ _ _ L.w ?_ (Set.inclusion_injective L.sub) ?_ ?_ ?_
  · rintro ⟨z, hzQ⟩
    rcases (mem_subcomplex_iff_rel Q z).1 hzQ with hD | ⟨n, i, hiQ, hzi⟩
    · exact Or.inl ⟨⟨z, P.base_subset hD⟩, rfl⟩
    · by_cases hiP : i ∈ P.I n
      · exact Or.inl ⟨⟨z, openCell_subset_of_mem_I P hiP hzi⟩, rfl⟩
      · obtain ⟨k, hk⟩ := L.all n i hiQ hiP
        rw [openCell_eq_of_sigma hk] at hzi
        obtain ⟨v, hv, rfl⟩ := hzi
        refine Or.inr ⟨⟨k, ballHomeo.{u} m ⟨v, ball_subset_closedBall hv⟩⟩, ?_⟩
        apply Subtype.ext
        change map m (L.c k) ((ballHomeo.{u} m).symm (ballHomeo.{u} m ⟨v, _⟩) : Fin m → ℝ) = _
        rw [Homeomorph.symm_apply_apply]
  · rintro ⟨k, v⟩ ⟨k', v'⟩ h
    have h' : L.charMap k v = L.charMap k' v' := congrArg Subtype.val h
    rcases norm_lt_or_eq v with hv | hv <;> rcases norm_lt_or_eq v' with hv' | hv'
    · exact Or.inl (L.charMap_injOn hv hv' h')
    · exact absurd (h' ▸ L.charMap_mem_P hv') (L.charMap_notMem_P hv)
    · exact absurd (h'.symm ▸ L.charMap_mem_P hv) (L.charMap_notMem_P hv')
    · exact Or.inr ⟨mem_range_sphInc hv, mem_range_sphInc hv'⟩
  · rintro ⟨k, v⟩ e h
    have h' : L.charMap k v = (e : X) := congrArg Subtype.val h
    rcases norm_lt_or_eq v with hv | hv
    · exact absurd (h' ▸ e.2) (L.charMap_notMem_P hv)
    · refine ⟨⟨k, ⟨v, mem_sphere_zero_iff_norm.2 hv⟩⟩, rfl, Subtype.ext ?_⟩
      exact h'
  · intro Z hZP hZΦ
    rw [Q.closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
    have hZPX : IsClosed ((Subtype.val : ↥(P : Set X) → X) '' ((Set.inclusion L.sub : ↥(P : Set X) → ↥(Q : Set X)) ⁻¹' (Z : Set (Q : Set X)))) :=
      P.closed.isClosedEmbedding_subtypeVal.isClosedMap _ hZP
    have hZinter : (Subtype.val '' Z : Set X) ∩ (P : Set X) =
        (Subtype.val : ↥(P : Set X) → X) '' ((Set.inclusion L.sub : ↥(P : Set X) → ↥(Q : Set X)) ⁻¹' (Z : Set (Q : Set X))) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hxP⟩
        exact ⟨⟨z, hxP⟩, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨_, hz, rfl⟩, z.2⟩
    have hZQ : (Subtype.val '' Z : Set X) ⊆ (Q : Set X) := by rintro _ ⟨z, -, rfl⟩; exact z.2
    refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
      (hZQ.trans Q.subset_complex) ?_ ?_
    · have : (Subtype.val '' Z : Set X) ∩ D₀ = ((Subtype.val '' Z : Set X) ∩ (P : Set X)) ∩ D₀ := by
        rw [inter_assoc, inter_eq_right.2 P.base_subset]
      rw [this, hZinter]
      exact hZPX.inter (isClosedBase W)
    · intro n _ i
      by_cases hiQ : i ∈ Q.I n
      · by_cases hiP : i ∈ P.I n
        · right
          have : (Subtype.val '' Z : Set X) ∩ closedCell n i =
              ((Subtype.val '' Z : Set X) ∩ (P : Set X)) ∩ closedCell n i := by
            rw [inter_assoc, inter_eq_right.2 (Subcomplex.closedCell_subset_of_mem P hiP)]
          rw [this, hZinter]
          exact hZPX.inter isClosed_closedCell
        · right
          obtain ⟨k, hk⟩ := L.all n i hiQ hiP
          rw [closedCell_eq_of_sigma hk]
          have hS : IsClosed {v : closedBall (0 : Eucl.{u} m) 1 | L.Φ ⟨k, v⟩ ∈ Z} :=
            hZΦ.preimage continuous_sigmaMk
          have hcpt : IsCompact {v : closedBall (0 : Eucl.{u} m) 1 | L.Φ ⟨k, v⟩ ∈ Z} := by
            haveI : CompactSpace (closedBall (0 : Eucl.{u} m) 1) :=
              isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
            exact hS.isCompact
          have heq : (Subtype.val '' Z : Set X) ∩ closedCell m (L.c k) =
              L.charMap k '' {v : closedBall (0 : Eucl.{u} m) 1 | L.Φ ⟨k, v⟩ ∈ Z} := by
            ext x
            constructor
            · rintro ⟨⟨z, hz, rfl⟩, ⟨w, hw, hwz⟩⟩
              refine ⟨ballHomeo.{u} m ⟨w, hw⟩, ?_, ?_⟩
              · change L.Φ ⟨k, _⟩ ∈ Z
                convert hz using 1
                apply Subtype.ext
                change map m (L.c k) ((ballHomeo.{u} m).symm (ballHomeo.{u} m ⟨w, hw⟩) :
                  Fin m → ℝ) = _
                rw [Homeomorph.symm_apply_apply]; exact hwz
              · change map m (L.c k) ((ballHomeo.{u} m).symm (ballHomeo.{u} m ⟨w, hw⟩) :
                  Fin m → ℝ) = _
                rw [Homeomorph.symm_apply_apply]; exact hwz
            · rintro ⟨v, hv, rfl⟩
              exact ⟨⟨_, hv, rfl⟩, L.charMap_mem_closedCell k v⟩
          rw [heq]
          exact (hcpt.image (L.continuous_charMap k)).isClosed
      · left
        exact Disjoint.mono_left hZQ (Subcomplex.disjoint_openCell_subcomplex_of_not_mem Q hiQ).symm

/-- **The layer `P ⊆ Q` as a cell attachment** of `K` Euclidean `m`-disks. -/
def attach : CellAttach (E := Eucl.{u} m) (K := K) (TopCat.of (P : Set X))
    (TopCat.of (Q : Set X)) :=
  ⟨L.α, L.Φ, inc L.sub, L.isPushout⟩

theorem attach_j : L.attach.j = inc L.sub := rfl

end LayerData

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
