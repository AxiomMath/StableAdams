module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Nondegenerate basepoints from local contractions

A point `p` of `X` with a continuous "distance" `δ ≥ 0` vanishing exactly at `p` and a contraction
`K` of `{δ < 1}` onto `p` fixing `p` has regular NDR data (`LocalContraction.ndr`), hence the
closed homotopy extension property (`StableAdams.ArithmeticFractureSquare.NDR.closed_hep_of_ndr`), hence the
k-ified HEP used by `GradedTPC` (`hasHEPk_of_isClosedHEP`).  NDR data transport along
homeomorphisms (`NDRPair.transport`).
-/

noncomputable section

open unitInterval Topology Set Filter StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.NDR StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-- **Closed HEP gives the k-ified HEP**, when `A × I` is compactly generated. -/
theorem hasHEPk_of_isClosedHEP {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsClosedHEP.{0} A) [UCompactlyGeneratedSpace.{0} (A × I)] : HasHEPk A := by
  intro Y _ _ f H hf hH h0
  have hH' : Continuous H := by
    have e := eq_compactlyGenerated (X := A × I)
    rw [← e] at hH
    exact hH
  obtain ⟨G, hG0, hGA⟩ := hA.2 Y ⟨f, hf⟩ ⟨H, hH'⟩ fun a => h0 a
  refine ⟨G, ?_, hG0, fun a t => hGA a t⟩
  have := G.continuous
  refine continuous_le_dom ?_ this
  simp only [TopologicalSpace.compactlyGenerated, ← continuous_iff_coinduced_le,
    continuous_sigma_iff, Sigma.forall]
  exact fun S f ↦ f.2

/-- A contraction of a neighbourhood `{δ < 1}` of `p` onto `p`. -/
structure LocalContraction {X : Type} [TopologicalSpace X] (p : X) where
  δ : C(X, ℝ)
  δ_nonneg : ∀ x, 0 ≤ δ x
  δ_eq_zero : ∀ x, δ x = 0 ↔ x = p
  K : C({x // δ x < 1} × I, X)
  K_zero : ∀ x, K (x, 0) = x.1
  K_one : ∀ x, K (x, 1) = p
  K_fix : ∀ (hp : δ p < 1) s, K (⟨p, hp⟩, s) = p

namespace LocalContraction

variable {X : Type} [TopologicalSpace X] {p : X} (L : LocalContraction p)

theorem δ_p : L.δ p = 0 := (L.δ_eq_zero p).2 rfl

/-- The cut-off `w = 1` on `δ ≤ 1/4`, `w = 0` on `δ ≥ 3/8`. -/
def w (x : X) : ℝ := (projI (3 - 8 * L.δ x) : ℝ)

theorem continuous_w : Continuous L.w :=
  continuous_subtype_val.comp (continuous_projI.comp (continuous_const.sub
    (continuous_const.mul L.δ.continuous)))

/-- The deformation `F (x, s) = K (x, w x · s)` on `{δ < 1}`, `x` elsewhere. -/
def Ffun (q : X × I) : X :=
  if hx : L.δ q.1 < 1 then L.K (⟨q.1, hx⟩, projI (L.w q.1 * q.2)) else q.1

theorem w_eq_zero {x : X} (hx : 3 / 8 ≤ L.δ x) : L.w x = 0 := by
  simp only [w]
  rw [StableAdams.ArithmeticFractureSquare.Telescope.projI_of_nonpos (by linarith)]
  rfl

theorem Ffun_eq_fst {q : X × I} (hq : 3 / 8 ≤ L.δ q.1) : L.Ffun q = q.1 := by
  simp only [Ffun]
  split_ifs with hx
  · rw [L.w_eq_zero hq, zero_mul, StableAdams.ArithmeticFractureSquare.NDR.projI_zero, L.K_zero]
  · rfl

theorem continuous_Ffun : Continuous L.Ffun := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  by_cases h₀ : L.δ q₀.1 < 1
  · have hU : IsOpen {q : X × I | L.δ q.1 < 1} :=
      isOpen_lt (L.δ.continuous.comp continuous_fst) continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h₀)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun q : {q : X × I | L.δ q.1 < 1} =>
      L.K (⟨q.1.1, q.2⟩, projI (L.w q.1.1 * q.1.2))) ?_ fun q => ?_
    swap
    · change _ = L.Ffun q.1
      simp only [Ffun]
      rw [dite_eq_left (show L.δ q.1.1 < 1 from q.2)]
    refine L.K.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_projI.comp ((L.continuous_w.comp (continuous_fst.comp continuous_subtype_val)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))
  · have hU : IsOpen {q : X × I | 3 / 8 < L.δ q.1} :=
      isOpen_lt continuous_const (L.δ.continuous.comp continuous_fst)
    have hq : q₀ ∈ {q : X × I | 3 / 8 < L.δ q.1} := by
      simp only [mem_ofPred_eq]; linarith [not_lt.1 h₀]
    refine (continuous_fst.continuousAt).congr ?_
    filter_upwards [hU.mem_nhds hq] with q hq'
    exact (L.Ffun_eq_fst (le_of_lt hq')).symm

/-- The deformation as a continuous map. -/
def F : C(X × I, X) := ⟨L.Ffun, L.continuous_Ffun⟩

theorem F_p (s : I) : L.F (p, s) = p := by
  change L.Ffun (p, s) = p
  have hp : L.δ p < 1 := by rw [L.δ_p]; norm_num
  simp only [Ffun, dite_eq_left hp]
  exact L.K_fix hp _

/-- The zero-set function `u = min 1 (4 δ)`. -/
def u : C(X, I) := ⟨fun x => projI (4 * L.δ x),
  continuous_projI.comp (continuous_const.mul L.δ.continuous)⟩

theorem u_eq_zero (x : X) : L.u x = 0 ↔ x = p := by
  constructor
  · intro h
    have h' : ((projI (4 * L.δ x) : I) : ℝ) = 0 := congrArg Subtype.val h
    simp only [projI, Set.coe_projIcc] at h'
    have hm := le_max_right (0 : ℝ) (min 1 (4 * L.δ x))
    rw [h'] at hm
    have hle : 4 * L.δ x ≤ 0 := by
      rcases min_le_iff.1 hm with h1 | h1
      · norm_num at h1
      · exact h1
    exact (L.δ_eq_zero x).1 (le_antisymm (by linarith) (L.δ_nonneg x))
  · intro hx
    rw [hx]
    change projI (4 * L.δ p) = 0
    rw [L.δ_p, mul_zero, StableAdams.ArithmeticFractureSquare.NDR.projI_zero]

/-- **Regular NDR data for the point.** -/
def ndr : NDRPair ({p} : Set X) where
  u := L.u
  h := ⟨fun q => L.F (q.1, projI ((q.2 : ℝ) / L.u q.1)),
    continuous_rescale L.F L.u (fun x hx s => by
      rw [(L.u_eq_zero x).1 hx, L.F_p, L.F_p]) continuous_fst
      (continuous_subtype_val.comp continuous_snd)⟩
  preimage_zero := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact L.u_eq_zero x
  h_zero x := by
    change L.F (x, projI (((0 : I) : ℝ) / L.u x)) = x
    rw [Icc.coe_zero, zero_div, StableAdams.ArithmeticFractureSquare.NDR.projI_zero]
    change L.Ffun (x, 0) = x
    simp only [Ffun]
    split_ifs
    · rw [Icc.coe_zero, mul_zero, StableAdams.ArithmeticFractureSquare.NDR.projI_zero, L.K_zero]
    · rfl
  h_fix a ha t := by
    rw [mem_singleton_iff] at ha
    subst ha
    exact L.F_p _
  h_mem x t hu ht := by
    rw [mem_singleton_iff]
    by_cases h0 : L.u x = 0
    · rw [(L.u_eq_zero x).1 h0]; exact L.F_p _
    · have hpos : (0 : ℝ) < L.u x := lt_of_le_of_ne (L.u x).2.1 (fun e => h0 (Subtype.ext e.symm))
      have h4 : 4 * L.δ x < 1 := by
        by_contra hc
        push_neg at hc
        exact absurd (show L.u x = 1 from StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le hc) (ne_of_lt hu)
      have hδ : L.δ x < 1 := by linarith [L.δ_nonneg x]
      have hw : L.w x = 1 := by
        simp only [w]
        rw [StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le (by linarith)]
        rfl
      have ht1 : projI ((t : ℝ) / L.u x) = 1 :=
        StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le ((one_le_div hpos).2 ht)
      change L.Ffun (x, projI ((t : ℝ) / L.u x)) = p
      rw [ht1]
      simp only [Ffun, dite_eq_left hδ, hw, Icc.coe_one, mul_one]
      rw [show projI 1 = 1 from StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le le_rfl]
      exact L.K_one _

end LocalContraction

/-- NDR data transport along homeomorphisms. -/
def NDRPair.transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {q : Y} (D : NDRPair ({q} : Set Y)) : NDRPair ({e.symm q} : Set X) where
  u := D.u.comp ⟨e, e.continuous⟩
  h := ⟨fun z => e.symm (D.h (e z.1, z.2)), e.symm.continuous.comp (D.h.continuous.comp
    ((e.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  preimage_zero := by
    ext x
    have := congrArg (fun s => e x ∈ s) D.preimage_zero
    simp only [mem_preimage, mem_singleton_iff, eq_iff_iff] at this ⊢
    rw [ContinuousMap.comp_apply]
    change D.u (e x) = 0 ↔ _
    rw [this, Homeomorph.eq_symm_apply]
  h_zero x := by simp [D.h_zero]
  h_fix a ha t := by
    rw [mem_singleton_iff] at ha
    subst ha
    simp [D.h_fix q rfl]
  h_mem x t hu ht := by
    have := D.h_mem (e x) t hu ht
    rw [mem_singleton_iff] at this ⊢
    simp only [ContinuousMap.coe_mk]
    rw [this]

end StableAdams.ConnectiveComplexKTheory.Graded
