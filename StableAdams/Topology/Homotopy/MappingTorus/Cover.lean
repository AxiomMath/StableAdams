module

public import StableAdams.Topology.Homotopy.MappingTorus.Charts
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The seam and interior cover of a mapping torus

The seam neighborhood retracts onto the vertex space by moving each end of the cylinder towards
its own endpoint. The other open set is the interior cylinder; the overlap consists of its two
end strips.
-/

open Set Topology unitInterval
open scoped ContinuousMap

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

variable {X : Type*} [TopologicalSpace X] (f : C(X, X))

private abbrev middle : Set I := Icc (⟨1 / 3, by constructor <;> norm_num⟩ : I)
  ⟨2 / 3, by constructor <;> norm_num⟩

private theorem middle_iff (t : I) : t ∈ middle ↔ 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 := Iff.rfl

private theorem middle_not_endpoint {t : I} (h : t ∈ middle) : t ≠ 0 ∧ t ≠ 1 := by
  have h' := (middle_iff t).1 h
  constructor
  · rintro rfl
    norm_num at h'
  · rintro rfl
    norm_num at h'

/-- The open neighborhood of the vertex space obtained by removing the closed middle strip. -/
def seamOpen : Set (Torus f) := (cylinder f '' (middle ×ˢ (univ : Set X)))ᶜ

/-- The open cylinder with neither end included. -/
def interiorOpen : Set (Torus f) := cylinder f '' (Ioo (0 : I) 1 ×ˢ (univ : Set X))

theorem isOpen_seamOpen : IsOpen (seamOpen f) :=
  (cylinder_isClosed_image f (isClosed_Icc.prod isClosed_univ)
    (fun _ hz => middle_not_endpoint hz.1)).isOpen_compl

theorem isOpen_interiorOpen : IsOpen (interiorOpen f) :=
  cylinder_isOpen_image f (isOpen_Ioo.prod isOpen_univ)
    (fun _ h => ⟨ne_of_gt h.1.1, ne_of_lt h.1.2⟩)

/-- Every vertex lies in the seam neighborhood. -/
theorem vertex_mem_seamOpen (x : X) : vertex f x ∈ seamOpen f := by
  rintro ⟨⟨t, y⟩, ht, hy⟩
  obtain ⟨h₀, h₁⟩ := middle_not_endpoint ht.1
  exact not_vertex_of_interior f h₀ h₁ y x hy.symm

/-- Cylinder points belong to the seam neighborhood exactly outside the closed middle strip. -/
theorem cylinder_mem_seamOpen_iff (t : I) (x : X) :
    cylinder f (t, x) ∈ seamOpen f ↔ ¬(1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3) := by
  rw [← middle_iff t]
  constructor
  · intro h ht
    exact h ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
  · rintro ht ⟨⟨s, y⟩, hs, he⟩
    obtain ⟨h₀, h₁⟩ := middle_not_endpoint hs.1
    have e : s = t := congrArg Prod.fst (cylinder_eq_of_interior f h₀ h₁ he)
    exact ht (e ▸ (hs.1 : s ∈ middle))

/-- These are open sets covering even the seams of the mapping torus. -/
theorem seamOpen_union_interiorOpen : seamOpen f ∪ interiorOpen f = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases h : z ∈ seamOpen f
  · exact Or.inl h
  · right
    change ¬ z ∉ cylinder f '' (middle ×ˢ (univ : Set X)) at h
    obtain ⟨⟨t, x⟩, ht, rfl⟩ := not_not.mp h
    obtain ⟨h₀, h₁⟩ := middle_not_endpoint ht.1
    exact ⟨(t, x), ⟨⟨lt_of_le_of_ne (nonneg t) h₀.symm,
      lt_of_le_of_ne (le_one t) h₁⟩, mem_univ x⟩, rfl⟩

private def squeeze (t : I) : I := projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)

private theorem continuous_squeeze : Continuous squeeze :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private theorem squeeze_left {t : I} (ht : (t : ℝ) ≤ 1 / 3) : squeeze t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

private theorem squeeze_right {t : I} (ht : 2 / 3 ≤ (t : ℝ)) : squeeze t = 1 :=
  projIcc_of_right_le zero_le_one (by linarith)

private def move (u t : I) : I :=
  ⟨(1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (squeeze t : ℝ), by
    have hu := u.property
    have ht := t.property
    have hs := (squeeze t).property
    change 0 ≤ (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (squeeze t : ℝ) ∧
      (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (squeeze t : ℝ) ≤ 1
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) ht.1) (mul_nonneg hu.1 hs.1)
    · have h := add_le_add (mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hu.2))
        (mul_le_mul_of_nonneg_left hs.2 hu.1)
      linarith⟩

private theorem continuous_move : Continuous (fun z : I × I => move z.1 z.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd) |>.add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_squeeze.comp continuous_snd)))).subtype_mk _

@[simp] private theorem move_zero (t : I) : move 0 t = t := by
  apply Subtype.ext
  simp [move]

@[simp] private theorem move_one (t : I) : move 1 t = squeeze t := by
  apply Subtype.ext
  simp [move]

@[simp] private theorem move_zero_right (u : I) : move u 0 = 0 := by
  apply Subtype.ext
  simp [move, squeeze_left (t := 0) (by norm_num : ((0 : I) : ℝ) ≤ _)]

@[simp] private theorem move_one_right (u : I) : move u 1 = 1 := by
  apply Subtype.ext
  simp [move, squeeze_right (t := 1) (by norm_num : _ ≤ ((1 : I) : ℝ))]

private theorem move_not_middle (u t : I) (ht : t ∉ middle) : move u t ∉ middle := by
  simp only [middle_iff, not_and_or, not_le] at ht ⊢
  rcases ht with h | h
  · left
    have hx := mul_nonneg u.property.1 t.property.1
    change (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (squeeze t : ℝ) < _
    rw [squeeze_left h.le]
    change (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * 0 < _
    nlinarith
  · right
    have hx := mul_nonneg u.property.1 (sub_nonneg.mpr t.property.2)
    change _ < (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (squeeze t : ℝ)
    rw [squeeze_right h.le]
    change _ < (1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * 1
    nlinarith

private def moveAt (u : I) : C(Torus f, Torus f) :=
  desc f (vertex f)
    ⟨fun z => cylinder f (move u z.1, z.2), (cylinder f).continuous.comp
      ((continuous_move.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)⟩
    (fun x => by simp) (fun x => by simp)

private theorem continuous_moveAt : Continuous (fun z : I × Torus f => moveAt f z.1 z.2) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  apply Continuous.congr (f := fun z : I × (X ⊕ (I × X)) =>
    Sum.elim (fun w : I × X => vertex f w.2)
      (fun w : I × (I × X) => cylinder f (move w.1 w.2.1, w.2.2))
      ((Homeomorph.prodSumDistrib : I × (X ⊕ (I × X)) ≃ₜ _ ) z))
  · exact (((vertex f).continuous.comp continuous_snd).sumElim
      ((cylinder f).continuous.comp ((continuous_move.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))).comp (Homeomorph.continuous _)
  · rintro ⟨u, x | ⟨t, x⟩⟩ <;> rfl

private theorem moveAt_mem (u : I) {z : Torus f} (hz : z ∈ seamOpen f) :
    moveAt f u z ∈ seamOpen f := by
  induction z using Quot.ind with
  | mk r =>
    rcases r with x | ⟨t, x⟩
    · exact vertex_mem_seamOpen f x
    · exact (cylinder_mem_seamOpen_iff f _ _).2
        (move_not_middle u t ((cylinder_mem_seamOpen_iff f t x).1 hz))

private theorem moveAt_one_mem_range {z : Torus f} (hz : z ∈ seamOpen f) :
    moveAt f 1 z ∈ range (vertex f) := by
  induction z using Quot.ind with
  | mk r =>
    rcases r with x | ⟨t, x⟩
    · exact mem_range_self x
    · have ht := (cylinder_mem_seamOpen_iff f t x).1 hz
      simp only [middle_iff, not_and_or, not_le] at ht
      change cylinder f (move 1 t, x) ∈ range (vertex f)
      rw [move_one]
      rcases ht with h | h
      · rw [squeeze_left h.le, cylinder_zero]
        exact mem_range_self x
      · rw [squeeze_right h.le, cylinder_one]
        exact mem_range_self (f x)

private def seamIncl : C(X, seamOpen f) :=
  ⟨fun x => ⟨vertex f x, vertex_mem_seamOpen f x⟩, (vertex f).continuous.subtype_mk _⟩

private def seamRetract : C(seamOpen f, X) :=
  let e := (vertex_isClosedEmbedding f).isEmbedding.toHomeomorph
  (⟨e.symm, e.symm.continuous⟩ : C(range (vertex f), X)).comp
    ⟨fun z => ⟨moveAt f 1 z, moveAt_one_mem_range f z.property⟩,
      ((moveAt f 1).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Sliding the two end strips to the seams gives a homotopy equivalence with the vertex space. -/
def seamOpenEquiv : seamOpen f ≃ₕ X where
  toFun := seamRetract f
  invFun := seamIncl f
  left_inv := ⟨{
    toFun := fun z => ⟨moveAt f (unitInterval.symm z.1) z.2, moveAt_mem f _ z.2.property⟩
    continuous_toFun := (continuous_moveAt f |>.comp
      ((continuous_symm.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun z => by
      apply Subtype.ext
      rw [symm_zero]
      exact (congrArg Subtype.val ((vertex_isClosedEmbedding f).isEmbedding.toHomeomorph.apply_symm_apply
        ⟨moveAt f 1 z, moveAt_one_mem_range f z.property⟩)).symm
    map_one_left := fun z => by
      apply Subtype.ext
      rw [symm_one]
      obtain ⟨z, hz⟩ := z
      induction z using Quot.ind with
      | mk r =>
        rcases r with x | ⟨t, x⟩
        · rfl
        · change cylinder f (move 0 t, x) = cylinder f (t, x)
          rw [move_zero] }⟩
  right_inv := by
    have e : (seamRetract f).comp (seamIncl f) = ContinuousMap.id X := by
      ext x
      exact (vertex_isClosedEmbedding f).isEmbedding.toHomeomorph_symm_apply x
    exact e ▸ ContinuousMap.Homotopic.refl _

/-- The image of the cylinder between real coordinates `a` and `b`. -/
def strip (a b : ℝ) : Set (Torus f) :=
  cylinder f '' {z | a < (z.1 : ℝ) ∧ (z.1 : ℝ) < b}

private theorem strip_domain_ends {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {t : I} (ht : a < (t : ℝ) ∧ (t : ℝ) < b) : t ≠ 0 ∧ t ≠ 1 :=
  ⟨ne_of_gt (show (0 : I) < t from ha.trans_lt ht.1),
    ne_of_lt (show t < (1 : I) from ht.2.trans_le hb)⟩

/-- Membership in an interior strip is exactly the condition on the interval coordinate. -/
theorem cylinder_mem_strip_iff {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (t : I) (x : X) :
    cylinder f (t, x) ∈ strip f a b ↔ a < (t : ℝ) ∧ (t : ℝ) < b := by
  constructor
  · rintro ⟨⟨s, y⟩, hs, he⟩
    obtain ⟨h₀, h₁⟩ := strip_domain_ends ha hb hs
    have e : s = t := congrArg Prod.fst (cylinder_eq_of_interior f h₀ h₁ he)
    exact e ▸ (hs : a < (s : ℝ) ∧ (s : ℝ) < b)
  · exact fun h => ⟨(t, x), h, rfl⟩

private theorem isOpen_strip_domain (a b : ℝ) :
    IsOpen {z : I × X | a < (z.1 : ℝ) ∧ (z.1 : ℝ) < b} :=
  isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)

/-- All interior strips are open in the torus, not just open in the image of the cylinder. -/
theorem isOpen_strip {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsOpen (strip f a b) :=
  cylinder_isOpen_image f (isOpen_strip_domain a b) (fun _ hz => strip_domain_ends ha hb hz)

private def stripDomainHomeo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (Ioo a b × X) ≃ₜ {z : I × X | a < (z.1 : ℝ) ∧ (z.1 : ℝ) < b} where
  toFun z := ⟨(⟨z.1, ⟨ha.trans z.1.2.1.le, z.1.2.2.le.trans hb⟩⟩, z.2), z.1.2⟩
  invFun z := (⟨z.1.1, z.2⟩, z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
    continuous_snd).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp continuous_fst).comp
    continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)

/-- The open strip has the ordinary product topology of `(a,b) × X`. -/
def stripHomeo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : (Ioo a b × X) ≃ₜ strip f a b :=
  (stripDomainHomeo ha hb).trans
    (cylinderChart f (isOpen_strip_domain a b) fun _ hz => strip_domain_ends ha hb hz)

/-- The full open cylinder is the strip with bounds `0` and `1`. -/
theorem interiorOpen_eq_strip : interiorOpen f = strip f 0 1 := by
  apply congrArg (fun s : Set (I × X) => cylinder f '' s)
  ext z
  simp only [mem_prod, mem_univ, and_true, mem_Ioo, mem_ofPred_eq]
  rfl

/-- The two open strips in the overlap of the seam and the interior. -/
theorem inter_eq_strips : seamOpen f ∩ interiorOpen f =
    strip f 0 (1 / 3) ∪ strip f (2 / 3) 1 := by
  ext z
  constructor
  · rintro ⟨hz, ⟨⟨t, x⟩, ht, rfl⟩⟩
    have h := (cylinder_mem_seamOpen_iff f t x).1 hz
    simp only [middle_iff, not_and_or, not_le] at h
    exact h.elim (fun hl => Or.inl ⟨(t, x), ⟨ht.1.1, hl⟩, rfl⟩)
      (fun hr => Or.inr ⟨(t, x), ⟨hr, ht.1.2⟩, rfl⟩)
  · have tail (t : I) (x : X) (ht : (0 : ℝ) < t ∧ (t : ℝ) < 1)
        (hm : (t : ℝ) < 1 / 3 ∨ 2 / 3 < (t : ℝ)) :
        cylinder f (t, x) ∈ seamOpen f ∩ interiorOpen f := by
      refine ⟨(cylinder_mem_seamOpen_iff f t x).2 ?_, ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩⟩
      simpa only [middle_iff, not_and_or, not_le] using hm
    rintro (⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩)
    · exact tail t x ⟨ht.1, ht.2.trans (by norm_num)⟩ (Or.inl ht.2)
    · exact tail t x ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans ht.1, ht.2⟩ (Or.inr ht.1)

/-- No point lies in both overlap strips. -/
theorem disjoint_strips : Disjoint (strip f 0 (1 / 3)) (strip f (2 / 3) 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨t, x⟩, ht, rfl⟩ h
  have h' := (cylinder_mem_strip_iff f (by norm_num : (0 : ℝ) ≤ 2 / 3) le_rfl t x).1 h
  change (0 : ℝ) < t ∧ (t : ℝ) < 1 / 3 at ht
  linarith [ht.2, h'.1]

/-- An interior strip of positive width is simply connected when the vertex space is. -/
theorem strip_simplyConnected [SimplyConnectedSpace X] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : SimplyConnectedSpace (strip f a b) := by
  let : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  let e := (stripHomeo f ha hb).symm.toHomotopyEquiv.trans
    (((ContractibleSpace.hequiv (Ioo a b) PUnit.{1}).some.prodCongr
      (ContinuousMap.HomotopyEquiv.refl X)).trans
      (Homeomorph.punitProd X).toHomotopyEquiv)
  exact e.simplyConnectedSpace

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
