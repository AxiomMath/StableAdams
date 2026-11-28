module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CharacteristicMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.WeakTopology
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set Metric
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.RealizationCW

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ}
    (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

abbrev Cell (d : ℕ) := {c : FibreCell f σ // (∑ j, blockDim c.α.toOrderHom j) = d}

def indexedDisk {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) :
    closedBall (0 : Fin d → ℝ) 1 ≃ₜ Slice c.1.α.toOrderHom b := by
  rcases c with ⟨c, rfl⟩
  exact cellDisk f σ b c hb

theorem indexedDisk_pos_iff {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j)
    (x : closedBall (0 : Fin d → ℝ) 1) :
    (∀ i, 0 < (indexedDisk f σ b c hb x).1 i) ↔ x.1 ∈ ball 0 1 := by
  rcases c with ⟨c, rfl⟩
  exact sliceDisk_pos_iff _ _ b hb x

def sliceInterior (c : FibreCell f σ) : Set (Slice c.α.toOrderHom b) :=
  {t | ∀ i, 0 < t.1 i}

theorem preimage_image_sliceInterior (c : FibreCell f σ) :
    characteristic f σ b c ⁻¹' (characteristic f σ b c '' sliceInterior f σ b c) =
      sliceInterior f σ b c := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro t ⟨w, hw, he⟩
  exact (RealizationCW.preimage_image_inner c.τ).subset
    ⟨w.1, hw, congrArg Subtype.val he⟩

def sliceOpenHomeo (c : FibreCell f σ) (hb : ∀ j, 0 < b j) :
    (characteristic f σ b c ⁻¹' (characteristic f σ b c '' sliceInterior f σ b c)) ≃ₜ
      (characteristic f σ b c '' sliceInterior f σ b c) :=
  (Equiv.ofBijective ((characteristic f σ b c '' sliceInterior f σ b c).restrictPreimage
    (characteristic f σ b c))
    ⟨fun a a' h ↦ Subtype.ext (characteristic_injOn f σ b c
      ((preimage_image_sliceInterior f σ b c).subset a.2)
      ((preimage_image_sliceInterior f σ b c).subset a'.2) (congrArg Subtype.val h)),
     fun ⟨z, w, hw, hz⟩ ↦ ⟨⟨w, subset_preimage_image _ _ hw⟩, Subtype.ext hz⟩⟩).toHomeomorphOfContinuousClosed (characteristic f σ b c).continuous.restrictPreimage
      ((characteristic_isClosedMap f σ b c hb).restrictPreimage _)

theorem sliceOpenHomeo_symm_mem (c : FibreCell f σ) (hb : ∀ j, 0 < b j)
    (z : characteristic f σ b c '' sliceInterior f σ b c) :
    ((sliceOpenHomeo f σ b c hb).symm z).1 ∈ sliceInterior f σ b c :=
  (preimage_image_sliceInterior f σ b c).subset ((sliceOpenHomeo f σ b c hb).symm z).2

def cellChi {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) (x : Fin d → ℝ) :
    ActualFibre f σ b :=
  characteristic f σ b c.1 (indexedDisk f σ b c hb (RealizationCW.clamp d x))

theorem continuous_cellChi {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) :
    Continuous (cellChi f σ b c hb) :=
  (characteristic f σ b c.1).continuous.comp
    ((indexedDisk f σ b c hb).continuous.comp (RealizationCW.continuous_clamp d))

theorem cellChi_of_mem {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j)
    {x : Fin d → ℝ} (hx : x ∈ closedBall 0 1) :
    cellChi f σ b c hb x = characteristic f σ b c.1 (indexedDisk f σ b c hb ⟨x, hx⟩) := by
  rw [cellChi, RealizationCW.clamp_of_mem d hx]

theorem cellChi_symm {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j)
    (w : Slice c.1.α.toOrderHom b) :
    cellChi f σ b c hb ((indexedDisk f σ b c hb).symm w) = characteristic f σ b c.1 w := by
  rw [cellChi_of_mem f σ b c hb ((indexedDisk f σ b c hb).symm w).2]
  simp

theorem cellChi_image_closedBall {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) :
    cellChi f σ b c hb '' closedBall 0 1 = range (characteristic f σ b c.1) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (cellChi_of_mem f σ b c hb hx).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ((indexedDisk f σ b c hb).symm w).2, cellChi_symm f σ b c hb w⟩

theorem cellChi_image_ball {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) :
    cellChi f σ b c hb '' ball 0 1 =
      characteristic f σ b c.1 '' sliceInterior f σ b c.1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := ball_subset_closedBall hx
    exact ⟨_, (indexedDisk_pos_iff f σ b c hb ⟨x, hx'⟩).2 hx,
      (cellChi_of_mem f σ b c hb hx').symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, ?_, cellChi_symm f σ b c hb w⟩
    apply (indexedDisk_pos_iff f σ b c hb _).1
    simpa [sliceInterior] using hw

open scoped Classical in
def cellCharMap {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) :
    PartialEquiv (Fin d → ℝ) (ActualFibre f σ b) where
  toFun := cellChi f σ b c hb
  invFun z := if hz : z ∈ characteristic f σ b c.1 '' sliceInterior f σ b c.1 then
    ((indexedDisk f σ b c hb).symm ((sliceOpenHomeo f σ b c.1 hb).symm ⟨z, hz⟩).1 : Fin d → ℝ)
    else 0
  source := ball 0 1
  target := characteristic f σ b c.1 '' sliceInterior f σ b c.1
  map_source' x hx := by
    rw [← cellChi_image_ball f σ b c hb]
    exact mem_image_of_mem _ hx
  map_target' z hz := by
    rw [dite_eq_left_of_eq_true (eq_true hz)]
    apply (indexedDisk_pos_iff f σ b c hb _).1
    simpa [sliceInterior] using sliceOpenHomeo_symm_mem f σ b c.1 hb ⟨z, hz⟩
  left_inv' x hx := by
    have hx' := ball_subset_closedBall hx
    have hm : cellChi f σ b c hb x ∈ characteristic f σ b c.1 '' sliceInterior f σ b c.1 := by
      rw [← cellChi_image_ball f σ b c hb]
      exact mem_image_of_mem _ hx
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    have hpre : indexedDisk f σ b c hb ⟨x, hx'⟩ ∈
        characteristic f σ b c.1 ⁻¹' (characteristic f σ b c.1 '' sliceInterior f σ b c.1) := by
      rw [mem_preimage, ← cellChi_of_mem f σ b c hb hx']
      exact hm
    have he : (sliceOpenHomeo f σ b c.1 hb).symm ⟨cellChi f σ b c hb x, hm⟩ =
        ⟨_, hpre⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (cellChi_of_mem f σ b c hb hx')
    rw [he]
    simp
  right_inv' z hz := by
    rw [dite_eq_left_of_eq_true (eq_true hz), cellChi_symm]
    exact congrArg Subtype.val ((sliceOpenHomeo f σ b c.1 hb).apply_symm_apply ⟨z, hz⟩)

theorem continuousOn_cellCharMap_symm {d : ℕ} (c : Cell f σ d) (hb : ∀ j, 0 < b j) :
    ContinuousOn (cellCharMap f σ b c hb).symm (cellCharMap f σ b c hb).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (cellCharMap f σ b c hb).target.domRestrict (cellCharMap f σ b c hb).symm = fun z ↦
      ((indexedDisk f σ b c hb).symm ((sliceOpenHomeo f σ b c.1 hb).symm z).1 : Fin d → ℝ) := by
    funext z
    exact dite_eq_left_of_eq_true (eq_true z.2)
  rw [he]
  exact continuous_subtype_val.comp ((indexedDisk f σ b c hb).symm.continuous.comp
    (continuous_subtype_val.comp (sliceOpenHomeo f σ b c.1 hb).symm.continuous))

end StableAdams.ArithmeticFractureSquare.SlicedFibre
