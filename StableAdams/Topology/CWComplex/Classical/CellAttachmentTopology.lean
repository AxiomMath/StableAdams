module

public import StableAdams.Topology.Homotopy.Cube.PuncturedDisk
public import StableAdams.Topology.PL.FiniteAffineChart
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.Attachment.Basic

@[expose] public section

/-!
# Point-set topology of a cell attachment

For a cell attachment `Z = W ∪_α (⊔_{k ∈ K} D)` (`CellAttach`: an actual pushout in
`TopCat` of the boundary inclusion of closed unit disks of a real inner product space `E`):

* `Φ_mem_range_j_iff`: a disk point lies in the base iff it is on the boundary sphere;
* `isClosedEmbedding_j`: the base inclusion is a closed embedding;
* `openCell k`: the image of the open unit ball of the `k`-th disk; it is **open in `Z`**
  (`isOpen_openCell`), the cells are pairwise disjoint and disjoint from the base, and the
  characteristic map restricts to a homeomorphism `ball 0 1 ≃ₜ openCell k` (`cellHomeo`), hence a
  `PointedSimplicialSetModel.CellChart` (`cellChart`) when `E` is finite dimensional;
* `finite_cells_of_isCompact`: a compact subset of `Z` meets only finitely many open cells (no
  cardinality bound on `K`);
* `t2Space`: `Z` is Hausdorff when `W` is (through the closed HEP pushout theorem
  `StableAdams.ArithmeticFractureSquare.NDR.Pushout.t2Space_pushout`; the sphere is a closed HEP subspace of the disk by
  explicit NDR data).
-/

open Set Metric Topology CategoryTheory Limits
open scoped unitInterval

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type u}

/-! ### NDR data for the sphere in the disk -/

section NDR

/-- The scalar of the deformation pushing the disk out to its boundary. -/
def pushScalar (d : E) (t : ℝ) : ℝ := min (1 + 2 * t) (1 / max ‖d‖ (1 / 2))

lemma continuous_pushScalar : Continuous fun p : E × ℝ => pushScalar p.1 p.2 := by
  unfold pushScalar
  refine Continuous.min (by fun_prop) (Continuous.div continuous_const
    ((continuous_norm.comp continuous_fst).max continuous_const) fun p => ?_)
  exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'

lemma pushScalar_nonneg (d : E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pushScalar d t := by
  unfold pushScalar
  refine le_min (by linarith) (div_nonneg zero_le_one ?_)
  exact le_trans (by norm_num) (le_max_right _ _)

lemma norm_pushScalar_smul_le (d : E) {t : ℝ} (ht : 0 ≤ t) : ‖pushScalar d t • d‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (pushScalar_nonneg d ht)]
  have hm : 0 < max ‖d‖ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  calc pushScalar d t * ‖d‖ ≤ (1 / max ‖d‖ (1 / 2)) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ ≤ (1 / max ‖d‖ (1 / 2)) * max ‖d‖ (1 / 2) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ = 1 := by field_simp

lemma pushScalar_zero {d : E} (hd : ‖d‖ ≤ 1) : pushScalar d 0 = 1 := by
  unfold pushScalar
  have hm : max ‖d‖ (1 / 2) ≤ 1 := max_le hd (by norm_num)
  have hm0 : 0 < max ‖d‖ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have : 1 ≤ 1 / max ‖d‖ (1 / 2) := by rw [le_div_iff₀ hm0]; linarith
  rw [mul_zero, add_zero, min_eq_left this]

lemma pushScalar_of_norm_eq_one {d : E} (hd : ‖d‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    pushScalar d t = 1 := by
  unfold pushScalar
  rw [hd, max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), div_one, min_eq_right (by linarith)]

lemma norm_pushScalar_smul_eq_one {d : E} (hd1 : 1 / 2 < ‖d‖) (hd : ‖d‖ ≤ 1) {t : ℝ}
    (ht : 2 * (1 - ‖d‖) ≤ t) : ‖pushScalar d t • d‖ = 1 := by
  have hd0 : 0 < ‖d‖ := by linarith
  have hmax : max ‖d‖ (1 / 2) = ‖d‖ := max_eq_left hd1.le
  have hle : 1 / ‖d‖ ≤ 1 + 2 * t := by
    rw [div_le_iff₀ hd0]
    nlinarith [mul_nonneg (sub_nonneg.2 hd) (by linarith : (0 : ℝ) ≤ 4 * ‖d‖ - 1)]
  unfold pushScalar
  rw [hmax, min_eq_right hle, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The sphere of a closed unit disk, as a subset of the disk. -/
def sphereIn (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (closedBall (0 : E) 1) := {d | ‖(d : E)‖ = 1}

/-- The zero-set function of the NDR data. -/
def ndrU : C(closedBall (0 : E) 1, I) :=
  ⟨fun d => Set.projIcc 0 1 zero_le_one (2 * (1 - ‖(d : E)‖)),
    continuous_projIcc.comp (by fun_prop)⟩

/-- **The sphere is a closed HEP subspace of the disk** (explicit NDR data). -/
def sphereNDR : StableAdams.ArithmeticFractureSquare.NDR.NDRPair (sphereIn E) where
  u := ndrU
  h := ⟨fun p => ⟨pushScalar (p.1 : E) p.2 • (p.1 : E),
      mem_closedBall_zero_iff.2 (norm_pushScalar_smul_le _ p.2.2.1)⟩, by
    refine Continuous.subtype_mk (Continuous.smul ?_ (continuous_subtype_val.comp continuous_fst)) _
    exact continuous_pushScalar.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  preimage_zero := by
    ext d
    simp only [mem_preimage, mem_singleton_iff, sphereIn, mem_ofPred_eq]
    have hd := mem_closedBall_zero_iff.1 d.2
    change Set.projIcc 0 1 zero_le_one (2 * (1 - ‖(d : E)‖)) = 0 ↔ _
    constructor
    · intro h
      by_contra hne
      have hlt : ‖(d : E)‖ < 1 := lt_of_le_of_ne hd hne
      have hpos : 0 < 2 * (1 - ‖(d : E)‖) := by linarith
      rcases le_total (2 * (1 - ‖(d : E)‖)) 1 with h1 | h1
      · rw [Set.projIcc_of_mem _ ⟨hpos.le, h1⟩] at h
        have := congrArg Subtype.val h
        simp only [Icc.coe_zero] at this
        linarith
      · rw [Set.projIcc_of_right_le _ h1] at h
        have := congrArg Subtype.val h
        simp at this
    · intro h
      rw [Set.projIcc_of_le_left _ (by rw [h]; norm_num)]
      rfl
  h_zero := by
    intro d
    apply Subtype.ext
    change pushScalar (d : E) ((0 : I) : ℝ) • (d : E) = d
    rw [Icc.coe_zero, pushScalar_zero (mem_closedBall_zero_iff.1 d.2), one_smul]
  h_fix := by
    intro d hd t
    apply Subtype.ext
    change pushScalar (d : E) (t : ℝ) • (d : E) = d
    rw [pushScalar_of_norm_eq_one hd t.2.1, one_smul]
  h_mem := by
    intro d t hu ht
    change ‖pushScalar (d : E) (t : ℝ) • (d : E)‖ = 1
    have hd := mem_closedBall_zero_iff.1 d.2
    have hu' : ((Set.projIcc 0 1 zero_le_one (2 * (1 - ‖(d : E)‖)) : I) : ℝ) < 1 := hu
    have ht' : ((Set.projIcc 0 1 zero_le_one (2 * (1 - ‖(d : E)‖)) : I) : ℝ) ≤ t := ht
    have h0 : 0 ≤ 2 * (1 - ‖(d : E)‖) := by linarith
    rcases le_total (2 * (1 - ‖(d : E)‖)) 1 with h1 | h1
    · rw [Set.projIcc_of_mem _ ⟨h0, h1⟩] at hu' ht'
      exact norm_pushScalar_smul_eq_one (by simp only at hu'; linarith) hd ht'
    · rw [Set.projIcc_of_right_le _ h1] at hu'
      simp at hu'

end NDR

/-! ### The cell attachment -/

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

/-! ### The cell attachment -/

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.CellAttach

open StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type u}
variable {W Z : TopCat.{u}} (A : CellAttach (E := E) (K := K) W Z)

lemma Φ_sphInc (s : Sph E K) : A.Φ (sphInc E K s) = A.j (A.α s) :=
  ConcreteCategory.congr_hom A.isPushout.w s

/-- A disk point goes to the base iff it lies on the boundary sphere. -/
lemma Φ_mem_range_j_iff (d : Disk E K) : A.Φ d ∈ range A.j ↔ ‖(d.2 : E)‖ = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    exact A.mem_sphere_of_eq hw.symm
  · intro h
    obtain ⟨k, d⟩ := d
    exact A.Φ_mem_range_j h

/-- The boundary point of the sphere as an element of `Sph`. -/
def toSph (d : Disk E K) (h : ‖(d.2 : E)‖ = 1) : Sph E K :=
  ⟨d.1, ⟨d.2, mem_sphere_zero_iff_norm.2 h⟩⟩

lemma sphInc_toSph (d : Disk E K) (h : ‖(d.2 : E)‖ = 1) : sphInc E K (toSph d h) = d := rfl

lemma Φ_eq_j_α (d : Disk E K) (h : ‖(d.2 : E)‖ = 1) : A.Φ d = A.j (A.α (toSph d h)) := by
  rw [← A.Φ_sphInc, sphInc_toSph]

/-- Preimage of a base image under the characteristic map. -/
lemma Φ_preimage_image_j (F : Set W) :
    A.Φ ⁻¹' (A.j '' F) = {d | ∃ h : ‖(d.2 : E)‖ = 1, A.α (toSph d h) ∈ F} := by
  ext d
  simp only [mem_preimage, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hwd⟩
    have h := A.mem_sphere_of_eq hwd.symm
    refine ⟨h, ?_⟩
    rw [A.Φ_eq_j_α d h] at hwd
    rwa [← A.j_injective hwd]
  · rintro ⟨h, hF⟩
    exact ⟨_, hF, (A.Φ_eq_j_α d h).symm⟩


lemma _root_.StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.isClosedMap_sphInc : IsClosedMap (sphInc E K) := by
  intro F hF
  rw [isClosed_sigma_iff]
  intro k
  have h1 : IsClosed ((Sigma.mk (β := fun _ : K => (sphere (0 : E) 1)) k) ⁻¹' F) :=
    (isClosed_sigma_iff.1 hF) k
  have hS : IsClosed (Subtype.val '' ((Sigma.mk (β := fun _ : K => (sphere (0 : E) 1)) k) ⁻¹' F) : Set E) :=
    (isClosed_sphere : IsClosed (sphere (0 : E) 1)).isClosedEmbedding_subtypeVal.isClosedMap _ h1
  have : Sigma.mk k ⁻¹' (sphInc E K '' F) =
      Subtype.val ⁻¹' (Subtype.val '' ((Sigma.mk (β := fun _ : K => (sphere (0 : E) 1)) k) ⁻¹' F) : Set E) := by
    ext d
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨k', s⟩, hs, h⟩
      have h1 : k' = k := congrArg Sigma.fst h
      subst h1
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      exact ⟨s, hs, congrArg Subtype.val h2⟩
    · rintro ⟨s, hs, h⟩
      refine ⟨⟨k, s⟩, hs, ?_⟩
      change (⟨k, ⟨s.1, _⟩⟩ : Disk E K) = ⟨k, d⟩
      congr 1
      exact Subtype.ext h
  rw [this]
  exact hS.preimage continuous_subtype_val

lemma isClosedMap_j : IsClosedMap A.j := by
  intro F hF
  rw [← isOpen_compl_iff, A.isOpen_iff]
  constructor
  · rw [preimage_compl, isOpen_compl_iff, A.Φ_preimage_image_j]
    -- `{d | ∃ h, α (toSph d h) ∈ F}` is closed: it is the image of a closed set of the sphere
    have hS : {d : Disk E K | ∃ h : ‖(d.2 : E)‖ = 1, A.α (toSph d h) ∈ F} =
        sphInc E K '' (A.α ⁻¹' F) := by
      ext d
      constructor
      · rintro ⟨h, hF⟩; exact ⟨toSph d h, hF, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.2.2 |> mem_sphere_zero_iff_norm.1, hs⟩
    rw [hS]
    exact isClosedMap_sphInc _ (hF.preimage A.α.hom.continuous)
  · rw [preimage_compl, isOpen_compl_iff, A.j_injective.preimage_image]
    exact hF

lemma isClosedEmbedding_j : IsClosedEmbedding A.j :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap A.j.hom.continuous A.j_injective
    A.isClosedMap_j

/-! ### Open cells -/

/-- The interior points of the `k`-th disk. -/
def intDisk (k : K) : Set (Disk E K) := {d | d.1 = k ∧ ‖(d.2 : E)‖ < 1}

/-- The open `k`-cell. -/
def openCell (k : K) : Set Z := A.Φ '' intDisk k

lemma Φ_preimage_image_of_interior {U : Set (Disk E K)} (hU : ∀ d ∈ U, ‖(d.2 : E)‖ < 1) :
    A.Φ ⁻¹' (A.Φ '' U) = U := by
  ext d
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨d', hd', h⟩
    rcases A.eq_or_sphere h with h | ⟨h1, -⟩
    · exact h ▸ hd'
    · exact absurd h1 (hU d' hd').ne
  · intro hd; exact ⟨d, hd, rfl⟩

lemma j_preimage_image_of_interior {U : Set (Disk E K)} (hU : ∀ d ∈ U, ‖(d.2 : E)‖ < 1) :
    A.j ⁻¹' (A.Φ '' U) = ∅ := by
  ext w
  simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
  rintro ⟨d, hd, h⟩
  exact (hU d hd).ne (A.mem_sphere_of_eq h)

/-- Images of open sets of interior disk points are open. -/
lemma isOpen_image_of_interior {U : Set (Disk E K)} (hU : ∀ d ∈ U, ‖(d.2 : E)‖ < 1)
    (ho : IsOpen U) : IsOpen (A.Φ '' U) := by
  rw [A.isOpen_iff, A.Φ_preimage_image_of_interior hU, A.j_preimage_image_of_interior hU]
  exact ⟨ho, isOpen_empty⟩

lemma isOpen_intDisk (k : K) : IsOpen (intDisk (E := E) k) := by
  rw [isOpen_sigma_iff]
  intro k'
  by_cases hk : k' = k
  · subst hk
    have : (Sigma.mk k' ⁻¹' intDisk (E := E) (K := K) k') = {d : closedBall (0 : E) 1 | ‖(d : E)‖ < 1} := by
      ext d; simp [intDisk]
    rw [this]
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  · have : (Sigma.mk k' ⁻¹' intDisk (E := E) (K := K) k) = ∅ := by
      ext d; simp [intDisk, hk]
    rw [this]; exact isOpen_empty

lemma isOpen_openCell (k : K) : IsOpen (A.openCell k) :=
  A.isOpen_image_of_interior (fun _ hd => hd.2) (isOpen_intDisk k)

lemma openCell_disjoint {k k' : K} (h : k ≠ k') : Disjoint (A.openCell k) (A.openCell k') := by
  rw [Set.disjoint_left]
  rintro _ ⟨d, hd, rfl⟩ ⟨d', hd', h'⟩
  rcases A.eq_or_sphere h' with h'' | ⟨h1, -⟩
  · exact h (hd.1.symm.trans (h'' ▸ hd'.1))
  · exact hd'.2.ne h1

lemma openCell_disjoint_range_j (k : K) : Disjoint (A.openCell k) (range A.j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨d, hd, rfl⟩ hj
  exact hd.2.ne ((A.Φ_mem_range_j_iff d).1 hj)

/-- The characteristic map on the open ball of the `k`-th disk. -/
def cellMap (k : K) : C(ball (0 : E) 1, Z) :=
  ⟨fun b => A.Φ ⟨k, ⟨b, ball_subset_closedBall b.2⟩⟩,
    A.Φ.hom.continuous.comp (continuous_sigmaMk.comp
      (continuous_subtype_val.subtype_mk _))⟩

lemma cellMap_injective (k : K) : Function.Injective (A.cellMap k) := by
  intro b b' h
  rcases A.eq_or_sphere h with h' | ⟨h1, -⟩
  · have := eq_of_heq (Sigma.mk.inj h').2
    exact Subtype.ext (congrArg (fun z : closedBall (0 : E) 1 => (z : E)) this)
  · exact absurd h1 (mem_ball_zero_iff.1 b.2).ne

lemma range_cellMap (k : K) : range (A.cellMap k) = A.openCell k := by
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨rfl, mem_ball_zero_iff.1 b.2⟩, rfl⟩
  · rintro ⟨⟨k', d⟩, ⟨hk, hd⟩, rfl⟩
    subst hk
    exact ⟨⟨d, mem_ball_zero_iff.2 hd⟩, rfl⟩

lemma isOpenMap_cellMap (k : K) : IsOpenMap (A.cellMap k) := by
  intro V hV
  have : A.cellMap k '' V = A.Φ '' {d | ∃ b ∈ V, d = ⟨k, ⟨b, ball_subset_closedBall b.2⟩⟩} := by
    ext z
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, rfl⟩
  rw [this]
  refine A.isOpen_image_of_interior ?_ ?_
  · rintro _ ⟨b, -, rfl⟩; exact mem_ball_zero_iff.1 b.2
  · rw [isOpen_sigma_iff]
    intro k'
    by_cases hk : k' = k
    · subst hk
      obtain ⟨V', hV', hVV'⟩ := isOpen_induced_iff.1 hV
      have : (Sigma.mk k' ⁻¹' {d : Disk E K | ∃ b ∈ V, d = ⟨k', ⟨b, ball_subset_closedBall b.2⟩⟩}) =
          {d : closedBall (0 : E) 1 | ‖(d : E)‖ < 1 ∧ (d : E) ∈ V'} := by
        ext d
        simp only [mem_preimage, mem_ofPred_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        constructor
        · rintro ⟨b, hb, rfl⟩
          refine ⟨mem_ball_zero_iff.1 b.2, ?_⟩
          have : b ∈ Subtype.val ⁻¹' V' := hVV'.symm ▸ hb
          exact this
        · rintro ⟨h1, h2⟩
          refine ⟨⟨d, mem_ball_zero_iff.2 h1⟩, ?_, rfl⟩
          rw [← hVV']; exact h2
      rw [this]
      exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
        (hV'.preimage continuous_subtype_val)
    · have : (Sigma.mk k' ⁻¹' {d : Disk E K | ∃ b ∈ V, d = ⟨k, ⟨b, ball_subset_closedBall b.2⟩⟩}) = ∅ := by
        ext d
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro b _ h
        exact hk (congrArg Sigma.fst h)
      rw [this]; exact isOpen_empty

lemma isOpenEmbedding_cellMap (k : K) : IsOpenEmbedding (A.cellMap k) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (A.cellMap k).continuous
    (A.cellMap_injective k) (A.isOpenMap_cellMap k)

/-- The characteristic map is a homeomorphism from the open ball onto the open cell. -/
def cellHomeo (k : K) : ball (0 : E) 1 ≃ₜ A.openCell k :=
  (A.isOpenEmbedding_cellMap k).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (A.range_cellMap k))

lemma cellHomeo_apply (k : K) (b : ball (0 : E) 1) :
    ((A.cellHomeo k b : A.openCell k) : Z) = A.cellMap k b := rfl


/-! ### Compact sets meet finitely many open cells -/

lemma isClosed_of_subsingleton_fibres {T : Set (Disk E K)}
    (h : ∀ k, (Sigma.mk (β := fun _ : K => (closedBall (0 : E) 1)) k ⁻¹' T).Subsingleton) :
    IsClosed T := by
  rw [isClosed_sigma_iff]
  intro k
  exact (h k).isClosed

/-- **Compact sets meet only finitely many open cells.** -/
theorem finite_cells_of_isCompact {S : Set Z} (hS : IsCompact S) :
    {k | (S ∩ A.openCell k).Nonempty}.Finite := by
  classical
  set Ks := {k | (S ∩ A.openCell k).Nonempty}
  have hpt : ∀ k, ∃ d : Disk E K, d ∈ intDisk k ∧ (k ∈ Ks → A.Φ d ∈ S) := by
    intro k
    by_cases hk : k ∈ Ks
    · obtain ⟨z, hzS, d, hd, rfl⟩ := hk
      exact ⟨d, hd, fun _ => hzS⟩
    · exact ⟨⟨k, ⟨0, mem_closedBall_self zero_le_one⟩⟩, ⟨rfl, by simp⟩, fun h => absurd h hk⟩
  choose pt hptI hptS using hpt
  have hint : ∀ M : Set K, ∀ d ∈ pt '' M, ‖(d.2 : E)‖ < 1 := by
    rintro M _ ⟨k, -, rfl⟩; exact (hptI k).2
  have hclosed : ∀ M : Set K, IsClosed (A.Φ '' (pt '' M)) := by
    intro M
    rw [← isOpen_compl_iff, A.isOpen_iff, preimage_compl, preimage_compl,
      A.Φ_preimage_image_of_interior (hint M), A.j_preimage_image_of_interior (hint M),
      isOpen_compl_iff, compl_empty]
    refine ⟨isClosed_of_subsingleton_fibres fun k => ?_, isOpen_univ⟩
    rintro x ⟨k₁, -, h₁⟩ y ⟨k₂, -, h₂⟩
    have e1 : k₁ = k := ((hptI k₁).1).symm.trans (congrArg Sigma.fst h₁)
    have e2 : k₂ = k := ((hptI k₂).1).symm.trans (congrArg Sigma.fst h₂)
    subst e1; subst e2
    have := h₁.symm.trans h₂
    exact eq_of_heq (Sigma.mk.inj this).2
  have hinj : ∀ k k', A.Φ (pt k) = A.Φ (pt k') → k = k' := by
    intro k k' h
    rcases A.eq_or_sphere h with h' | ⟨h1, -⟩
    · exact ((hptI k).1).symm.trans ((congrArg Sigma.fst h').trans (hptI k').1)
    · exact absurd h1 (hptI k).2.ne
  set T := A.Φ '' (pt '' Ks)
  have hTS : T ⊆ S := by rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact hptS k hk
  have hTc : IsCompact T := hS.of_isClosed_subset (hclosed Ks) hTS
  have hTd : IsDiscrete T := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨(A.Φ '' (pt '' (Ks \ {k})))ᶜ, (hclosed _).isOpen_compl, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, _, ⟨k', hk', rfl⟩, rfl⟩
      by_contra hne
      exact hz ⟨_, ⟨k', ⟨hk', fun h => hne (by rw [mem_singleton_iff.1 h])⟩, rfl⟩, rfl⟩
    · rintro rfl
      refine ⟨?_, _, ⟨k, hk, rfl⟩, rfl⟩
      rintro ⟨_, ⟨k', hk', rfl⟩, h⟩
      exact hk'.2 (mem_singleton_iff.2 (hinj _ _ h))
  have hTf : T.Finite := hTc.finite hTd
  refine Set.Finite.of_finite_image (f := fun k => A.Φ (pt k)) ?_ ?_
  · refine hTf.subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  · intro k _ k' _ h; exact hinj k k' h

/-! ### Charts -/

/-- **The cell chart** `openCell k ≃ₜ ℝ^a`, for `finrank ℝ E = a`. -/
def cellChart [FiniteDimensional ℝ E] {a : ℕ} (ha : Module.finrank ℝ E = a) (k : K) :
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.CellChart Z a where
  e := A.openCell k
  φ := (A.cellHomeo k).symm.trans (Homeomorph.unitBall.symm.trans
    (ContinuousLinearEquiv.ofFinrankEq (ha.trans finrank_euclideanSpace_fin.symm)).toHomeomorph)

/-- The interior disk point of a point of an open cell. -/
def cellPoint (k : K) (z : A.openCell k) : ball (0 : E) 1 := (A.cellHomeo k).symm z

lemma cellMap_cellPoint (k : K) (z : A.openCell k) : A.cellMap k (A.cellPoint k z) = z := by
  have := congrArg Subtype.val ((A.cellHomeo k).apply_symm_apply z)
  rw [cellHomeo_apply] at this
  exact this

/-! ### Hausdorff -/

lemma isClosedEmbedding_sphInc : IsClosedEmbedding (sphInc E K) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (sphInc E K).continuous
    (sphInc_injective E K) isClosedMap_sphInc

lemma range_sphInc_eq : range (sphInc E K) = {p : Disk E K | p.2 ∈ sphereIn E} := by
  ext ⟨k, d⟩
  constructor
  · rintro ⟨⟨k', s⟩, h⟩
    have e1 : k' = k := congrArg Sigma.fst h
    subst e1
    have := eq_of_heq (Sigma.mk.inj h).2
    change ‖(d : E)‖ = 1
    rw [← this]; exact mem_sphere_zero_iff_norm.1 s.2
  · intro h
    exact ⟨⟨k, ⟨d, mem_sphere_zero_iff_norm.2 h⟩⟩, rfl⟩

lemma isClosedHEP_range_sphInc : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} (range (sphInc E K)) := by
  rw [range_sphInc_eq]
  exact StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_sigma fun _ => sphereNDR.isClosedHEP

/-- The attaching map on the actual boundary subset. -/
def attachOnRange : C(range (sphInc E K), W) :=
  A.α.hom.comp ⟨_, (isClosedEmbedding_sphInc (E := E) (K := K)).isEmbedding.toHomeomorph.symm.continuous⟩

lemma attachOnRange_sphInc (s : Sph E K) :
    A.attachOnRange ⟨sphInc E K s, s, rfl⟩ = A.α s := by
  change A.α ((isClosedEmbedding_sphInc (E := E) (K := K)).isEmbedding.toHomeomorph.symm
    ⟨sphInc E K s, s, rfl⟩) = A.α s
  rw [IsEmbedding.toHomeomorph_symm_apply]

include A in
/-- **Hausdorff.** A cell attachment to a Hausdorff space is Hausdorff. -/
theorem t2Space [T2Space W] : T2Space Z := by
  classical
  let f := A.attachOnRange
  have : T2Space (StableAdams.ArithmeticFractureSquare.NDR.Pushout f) :=
    StableAdams.ArithmeticFractureSquare.NDR.Pushout.t2Space_pushout isClosedHEP_range_sphInc
  let P : TopCat.{u} := TopCat.of (StableAdams.ArithmeticFractureSquare.NDR.Pushout f)
  have hw : TopCat.ofHom (sphInc E K) ≫ (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB f) : TopCat.of (Disk E K) ⟶ P) =
      A.α ≫ (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX f) : W ⟶ P) := by
    ext s
    change StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB f (sphInc E K s) = StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX f (A.α s)
    rw [← A.attachOnRange_sphInc s]
    exact StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB_eq_inX (f := f) (⟨sphInc E K s, s, rfl⟩ : range (sphInc E K))
  let θ := A.isPushout.desc _ _ hw
  have hθΦ : ∀ d, θ (A.Φ d) = StableAdams.ArithmeticFractureSquare.NDR.Pushout.inB f d := fun d =>
    ConcreteCategory.congr_hom (A.isPushout.inl_desc _ _ hw) d
  have hθj : ∀ w, θ (A.j w) = StableAdams.ArithmeticFractureSquare.NDR.Pushout.inX f w := fun w =>
    ConcreteCategory.congr_hom (A.isPushout.inr_desc _ _ hw) w
  let ψ : StableAdams.ArithmeticFractureSquare.NDR.Pushout f → Z := StableAdams.ArithmeticFractureSquare.NDR.Pushout.desc (f := f) (fun d => A.Φ d)
    (fun w => A.j w) (by
      rintro ⟨_, s, rfl⟩
      change A.Φ (sphInc E K s) = A.j (A.attachOnRange ⟨sphInc E K s, s, rfl⟩)
      rw [A.attachOnRange_sphInc, A.Φ_sphInc])
  have hψθ : ∀ z, ψ (θ z) = z := by
    intro z
    rcases A.cases z with ⟨d, rfl⟩ | ⟨w, rfl⟩
    · rw [hθΦ]; rfl
    · rw [hθj]; rfl
  exact T2Space.of_injective_continuous (f := θ) (Function.LeftInverse.injective hψθ)
    θ.hom.continuous

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.CellAttach
