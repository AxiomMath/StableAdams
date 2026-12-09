module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Category.TopCat.Limits.Basic
import StableAdams.Topology.CWComplex.Classical.CompactHausdorffPushout

@[expose] public section

/-!
# Radial deformation of a punctured disk onto its boundary

For a real inner product space
`E`, a point `v` with `‖v‖ < 1` and `d ≠ v` in the closed unit ball, the ray from `v` through `d`
meets the unit sphere at `v + τ(d) u(d)`, `u(d) = (d - v)/‖d - v‖`,
`τ(d) = -⟪v, u⟫ + √(⟪v, u⟫² + 1 - ‖v‖²)`. The homotopy
`G(d, t) = v + ((1 - t)‖d - v‖ + t τ(d)) u(d)` moves `d` linearly along the ray to the boundary;
it stays in the punctured ball, starts at the identity, ends on the sphere and fixes the sphere.
-/

open Metric Set unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

namespace Radial

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E)

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The unit direction from `v` to `d`. -/
def dir (d : E) : E := ‖d - v‖⁻¹ • (d - v)

/-- The positive root `τ(d)`: distance from `v` to the unit sphere along the direction `dir v d`. -/
def tau (d : E) : ℝ :=
  -⟪v, dir v d⟫ + Real.sqrt (⟪v, dir v d⟫ ^ 2 + (1 - ‖v‖ ^ 2))

/-- The radial homotopy `G(d, t) = v + ((1 - t)‖d - v‖ + t τ(d)) dir(d)`. -/
def G (d : E) (t : ℝ) : E := v + ((1 - t) * ‖d - v‖ + t * tau v d) • dir v d

variable {v}

lemma norm_dir {d : E} (hd : d ≠ v) : ‖dir v d‖ = 1 := by
  have h : ‖d - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hd)
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

lemma self_eq {d : E} (hd : d ≠ v) : d = v + ‖d - v‖ • dir v d := by
  have h : ‖d - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hd)
  rw [dir, smul_smul, mul_inv_cancel₀ h, one_smul, add_sub_cancel]

/-- `‖v + s u‖² = s² + 2 s ⟪v, u⟫ + ‖v‖²` for a unit vector `u`. -/
lemma norm_sq_add_smul {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    ‖v + s • u‖ ^ 2 = s ^ 2 + 2 * s * ⟪v, u⟫ + ‖v‖ ^ 2 := by
  rw [@norm_add_sq_real, norm_smul, inner_smul_right, hu, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- Root analysis: for `s ≥ 0`, `s² + 2sc + ‖v‖² ≤ 1 ↔ s ≤ τ` and `= 1 ↔ s = τ`, where
`τ = -c + √(c² + 1 - ‖v‖²)`. -/
lemma quad_facts (hv : ‖v‖ < 1) (c s : ℝ) (hs : 0 ≤ s) :
    (s ^ 2 + 2 * s * c + ‖v‖ ^ 2 ≤ 1 ↔ s ≤ -c + Real.sqrt (c ^ 2 + (1 - ‖v‖ ^ 2))) ∧
    (s ^ 2 + 2 * s * c + ‖v‖ ^ 2 = 1 ↔ s = -c + Real.sqrt (c ^ 2 + (1 - ‖v‖ ^ 2))) := by
  have hr : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  set q := Real.sqrt (c ^ 2 + (1 - ‖v‖ ^ 2)) with hq
  have hq2 : q ^ 2 = c ^ 2 + (1 - ‖v‖ ^ 2) := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqc : |c| < q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpos : 0 < s + c + q := by
    have := neg_abs_le c
    linarith
  have hfac : s ^ 2 + 2 * s * c + ‖v‖ ^ 2 - 1 = (s - (-c + q)) * (s + c + q) := by
    nlinarith [hq2]
  constructor
  · constructor
    · intro h
      by_contra hlt
      have hlt := not_le.1 hlt
      have : 0 < (s - (-c + q)) * (s + c + q) := mul_pos (by linarith) hpos
      linarith
    · intro h
      have : (s - (-c + q)) * (s + c + q) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      linarith
  · constructor
    · intro h
      have : (s - (-c + q)) * (s + c + q) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · linarith
    · intro h
      have : (s - (-c + q)) * (s + c + q) = 0 := by rw [h]; ring
      linarith

lemma norm_le_tau (hv : ‖v‖ < 1) {d : E} (hd : d ≠ v) (hd1 : ‖d‖ ≤ 1) :
    ‖d - v‖ ≤ tau v d := by
  have hn := norm_sq_add_smul (v := v) (norm_dir hd) ‖d - v‖
  rw [← self_eq hd] at hn
  refine ((quad_facts hv _ _ (norm_nonneg _)).1).1 ?_
  rw [← hn]
  nlinarith [norm_nonneg d]

lemma norm_eq_tau (hv : ‖v‖ < 1) {d : E} (hd : d ≠ v) (hd1 : ‖d‖ = 1) :
    ‖d - v‖ = tau v d := by
  have hn := norm_sq_add_smul (v := v) (norm_dir hd) ‖d - v‖
  rw [← self_eq hd] at hn
  refine ((quad_facts hv _ _ (norm_nonneg _)).2).1 ?_
  rw [← hn, hd1]; norm_num

lemma norm_tau (hv : ‖v‖ < 1) {d : E} (hd : d ≠ v) :
    ‖v + tau v d • dir v d‖ = 1 := by
  have hn := norm_sq_add_smul (v := v) (norm_dir hd) (tau v d)
  have h0 : 0 ≤ tau v d := by
    have hr : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have : |⟪v, dir v d⟫| ≤ Real.sqrt (⟪v, dir v d⟫ ^ 2 + (1 - ‖v‖ ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have := le_abs_self ⟪v, dir v d⟫
    unfold tau; linarith
  have h1 := ((quad_facts hv ⟪v, dir v d⟫ (tau v d) h0).2).2 rfl
  have : ‖v + tau v d • dir v d‖ ^ 2 = 1 := by rw [hn]; exact h1
  have hnn := norm_nonneg (v + tau v d • dir v d)
  nlinarith

lemma G_zero {d : E} (hd : d ≠ v) : G v d 0 = d := by
  rw [G, sub_zero, one_mul, zero_mul, add_zero, ← self_eq hd]

lemma G_one (hv : ‖v‖ < 1) {d : E} (hd : d ≠ v) : ‖G v d 1‖ = 1 := by
  rw [G, sub_self, zero_mul, zero_add, one_mul]
  exact norm_tau hv hd

lemma G_of_norm_eq_one (hv : ‖v‖ < 1) {d : E} (hd : d ≠ v) (hd1 : ‖d‖ = 1) (t : ℝ) :
    G v d t = d := by
  rw [G, ← norm_eq_tau hv hd hd1, ← add_mul, sub_add_cancel, one_mul, ← self_eq hd]

lemma G_mem (hv : ‖v‖ < 1) {d : E} (hd : d ≠ v) (hd1 : ‖d‖ ≤ 1) {t : ℝ} (ht : t ∈ I) :
    ‖G v d t‖ ≤ 1 ∧ G v d t ≠ v := by
  have hle := norm_le_tau hv hd hd1
  have hpos : 0 < ‖d - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  obtain ⟨ht0, ht1⟩ := ht
  set s := (1 - t) * ‖d - v‖ + t * tau v d with hs
  have hs0 : 0 < s := by
    have : (1 - t) * ‖d - v‖ + t * tau v d ≥ (1 - t) * ‖d - v‖ + t * ‖d - v‖ := by
      nlinarith
    nlinarith
  have hsτ : s ≤ tau v d := by nlinarith
  constructor
  · have hn := norm_sq_add_smul (v := v) (norm_dir hd) s
    have := ((quad_facts hv ⟪v, dir v d⟫ s hs0.le).1).2 hsτ
    have h2 : ‖G v d t‖ ^ 2 ≤ 1 := by
      change ‖v + s • dir v d‖ ^ 2 ≤ 1
      rw [hn]; exact this
    nlinarith [norm_nonneg (G v d t)]
  · intro h
    have : s • dir v d = 0 := by
      have h' : v + s • dir v d = v := h
      exact add_eq_left.1 h'
    rw [smul_eq_zero] at this
    rcases this with h1 | h1
    · linarith
    · have := norm_dir hd; rw [h1, norm_zero] at this; norm_num at this

/-- Continuity of `G` on `{d ≠ v} × ℝ`. -/
lemma continuousOn_G (hv : ‖v‖ < 1) :
    ContinuousOn (fun p : E × ℝ => G v p.1 p.2) {p | p.1 ≠ v} := by
  have hdir : ContinuousOn (fun p : E × ℝ => dir v p.1) {p | p.1 ≠ v} := by
    refine ContinuousOn.smul ?_ ((continuous_fst.sub continuous_const).continuousOn)
    refine ContinuousOn.inv₀ ((continuous_fst.sub continuous_const).norm.continuousOn) ?_
    intro p hp
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  have hc : ContinuousOn (fun p : E × ℝ => ⟪v, dir v p.1⟫) {p | p.1 ≠ v} :=
    ContinuousOn.inner continuousOn_const hdir
  have htau : ContinuousOn (fun p : E × ℝ => tau v p.1) {p | p.1 ≠ v} := by
    refine hc.neg.add ?_
    exact (Real.continuous_sqrt.comp_continuousOn ((hc.pow 2).add continuousOn_const))
  refine continuousOn_const.add (ContinuousOn.smul ?_ hdir)
  refine ((continuousOn_const.sub continuous_snd.continuousOn).mul
    (continuous_fst.sub continuous_const).norm.continuousOn).add
    (continuous_snd.continuousOn.mul htau)

end Radial

/-! ### Cell attachments -/

section Attach

open CategoryTheory Limits Topology

universe u

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Type u)

/-- The disjoint union of closed unit disks indexed by `K`. -/
abbrev Disk : Type u := Σ _ : K, closedBall (0 : E) 1

/-- The disjoint union of unit spheres indexed by `K`. -/
abbrev Sph : Type u := Σ _ : K, sphere (0 : E) 1

/-- The boundary inclusion `⊔ S ⟶ ⊔ D`. -/
def sphInc : C(Sph E K, Disk E K) where
  toFun x := ⟨x.1, ⟨x.2.1, sphere_subset_closedBall x.2.2⟩⟩
  continuous_toFun := continuous_sigma fun k =>
    continuous_sigmaMk.comp ((continuous_subtype_val).subtype_mk _)

lemma sphInc_injective : Function.Injective (sphInc E K) := by
  rintro ⟨k, x⟩ ⟨k', x'⟩ h
  have h1 : k = k' := congrArg Sigma.fst h
  subst h1
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  have : (x : E) = x' := congrArg (fun z : closedBall (0 : E) 1 => (z : E)) h2
  rw [Subtype.ext this]

variable {E K}

/-- The data of a cell attachment `Z = W ∪_α (⊔ D)` as a pushout in `TopCat`. -/
structure CellAttach (W Z : TopCat.{u}) where
  α : TopCat.of (Sph E K) ⟶ W
  Φ : TopCat.of (Disk E K) ⟶ Z
  j : W ⟶ Z
  isPushout : IsPushout (TopCat.ofHom (sphInc E K)) α Φ j

namespace CellAttach

set_option linter.unusedSectionVars false

variable {W Z : TopCat.{u}} (A : CellAttach (E := E) (K := K) W Z)

lemma typesPushout : IsPushout ((forget TopCat).map (TopCat.ofHom (sphInc E K)))
    ((forget TopCat).map A.α) ((forget TopCat).map A.Φ) ((forget TopCat).map A.j) :=
  A.isPushout.map (forget TopCat)

lemma j_injective : Function.Injective A.j :=
  Types.pushoutCocone_inr_injective_of_isColimit A.typesPushout.isColimit (sphInc_injective E K)

lemma mem_sphere_of_eq {d : Disk E K} {w : W} (h : A.Φ d = A.j w) : ‖(d.2 : E)‖ = 1 := by
  have hpb := Types.isPullback_of_isPushout A.typesPushout (sphInc_injective E K)
  rw [Types.isPullback_iff] at hpb
  obtain ⟨s, hs, -⟩ := hpb.2.2 d w h
  rw [← hs]
  exact mem_sphere_zero_iff_norm.1 s.2.2

lemma eq_or_sphere {d d' : Disk E K} (h : A.Φ d = A.Φ d') :
    d = d' ∨ (‖(d.2 : E)‖ = 1 ∧ ‖(d'.2 : E)‖ = 1) := by
  rcases Attach.types_inl_inl_of_isPushout A.typesPushout.flip (sphInc_injective E K) d d' h with
    h | ⟨s, s', rfl, rfl, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨mem_sphere_zero_iff_norm.1 s.2.2, mem_sphere_zero_iff_norm.1 s'.2.2⟩

lemma cases (z : Z) : (∃ d, A.Φ d = z) ∨ ∃ w, A.j w = z :=
  Types.eq_or_eq_of_isPushout A.typesPushout z

lemma isOpen_iff (U : Set Z) : IsOpen U ↔ IsOpen (A.Φ ⁻¹' U) ∧ IsOpen (A.j ⁻¹' U) := by
  have key := TopCat.isOpen_iff_of_isColimit _ A.isPushout.isColimit U
  constructor
  · intro h
    exact ⟨key.1 h WalkingSpan.left, key.1 h WalkingSpan.right⟩
  · rintro ⟨h1, h2⟩
    refine key.2 ?_
    rintro (_ | _ | _)
    · change IsOpen ((TopCat.ofHom (sphInc E K) ≫ A.Φ) ⁻¹' U)
      exact h1.preimage (sphInc E K).continuous
    · exact h1
    · exact h2

/-! ### The punctured attachment and its deformation -/

variable (v : K → E) (hv : ∀ k, ‖v k‖ < 1)

/-- The interior point `v k` of the `k`-th disk. -/
def center (k : K) : Disk E K := ⟨k, ⟨v k, mem_closedBall_zero_iff.2 (hv k).le⟩⟩

/-- The punctures `P = {Φ (k, v k)}`, one interior point in each cell. -/
def punct : Set Z := Set.range fun k => A.Φ (center v hv k)

include hv in
lemma j_not_mem_punct (w : W) : A.j w ∉ A.punct v hv := by
  rintro ⟨k, hk⟩
  have := A.mem_sphere_of_eq hk
  have h2 := hv k
  change ‖v k‖ = 1 at this
  linarith

lemma Φ_not_mem_punct {k : K} {d : closedBall (0 : E) 1} (hd : (d : E) ≠ v k) :
    A.Φ ⟨k, d⟩ ∉ A.punct v hv := by
  rintro ⟨k', hk'⟩
  rcases A.eq_or_sphere hk' with h | ⟨h, -⟩
  · have h1 : k' = k := congrArg Sigma.fst h
    subst h1
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    exact hd (congrArg (fun z : closedBall (0 : E) 1 => (z : E)) h2).symm
  · have := hv k'
    change ‖v k'‖ = 1 at h
    linarith

lemma range_j_subset : Set.range A.j ⊆ (A.punct v hv)ᶜ := by
  rintro _ ⟨w, rfl⟩
  exact A.j_not_mem_punct v hv w

/-- The punctured disks. -/
abbrev PDisk := Σ k : K, {d : closedBall (0 : E) 1 // (d : E) ≠ v k}

/-- The quotient map `W ⊔ (⊔ punctured disks) ⟶ Z \ P`. -/
def Q : W ⊕ PDisk v → ((A.punct v hv)ᶜ : Set Z)
  | Sum.inl w => ⟨A.j w, A.j_not_mem_punct v hv w⟩
  | Sum.inr d => ⟨A.Φ ⟨d.1, d.2.1⟩, A.Φ_not_mem_punct v hv d.2.2⟩

lemma continuous_Q : Continuous (A.Q v hv) := by
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact (A.j.hom.continuous).subtype_mk _
  · refine continuous_sigma fun k => ?_
    exact (A.Φ.hom.continuous.comp (continuous_sigmaMk.comp continuous_subtype_val)).subtype_mk _

lemma surjective_Q : Function.Surjective (A.Q v hv) := by
  rintro ⟨z, hz⟩
  rcases A.cases z with ⟨⟨k, d⟩, rfl⟩ | ⟨w, rfl⟩
  · have hd : (d : E) ≠ v k := by
      intro h
      apply hz
      refine ⟨k, ?_⟩
      have : d = ⟨v k, mem_closedBall_zero_iff.2 (hv k).le⟩ := Subtype.ext h
      rw [this]
      rfl
    exact ⟨Sum.inr ⟨k, ⟨d, hd⟩⟩, rfl⟩
  · exact ⟨Sum.inl w, rfl⟩

lemma isOpen_punctured (k : K) :
    IsOpen {d : closedBall (0 : E) 1 | (d : E) ≠ v k} :=
  (isOpen_ne_fun continuous_subtype_val continuous_const)

lemma isQuotientMap_Q : IsQuotientMap (A.Q v hv) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_, fun hs =>
    hs.preimage (A.continuous_Q v hv)⟩, A.surjective_Q v hv⟩
  have hPc : IsOpen ((A.punct v hv)ᶜ : Set Z) := by
    rw [A.isOpen_iff]
    constructor
    · rw [isOpen_sigma_iff]
      intro k
      convert isOpen_punctured v k using 1
      ext d
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro h hd
        apply h
        refine ⟨k, ?_⟩
        have : d = ⟨v k, mem_closedBall_zero_iff.2 (hv k).le⟩ := Subtype.ext hd
        rw [this]; rfl
      · intro h
        exact A.Φ_not_mem_punct v hv h
    · convert isOpen_univ using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ, iff_true]
      exact A.j_not_mem_punct v hv w
  have himg : IsOpen (Subtype.val '' s : Set Z) := by
    rw [A.isOpen_iff]
    constructor
    · rw [isOpen_sigma_iff]
      intro k
      have hT : IsOpen {d : {d : closedBall (0 : E) 1 // (d : E) ≠ v k} |
          A.Q v hv (Sum.inr ⟨k, d⟩) ∈ s} :=
        (hs.preimage continuous_inr).preimage continuous_sigmaMk
      have hT' := (isOpen_punctured v k).isOpenEmbedding_subtypeVal.isOpenMap _ hT
      convert hT' using 1
      ext d
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hzs, hz⟩
        have hd : (d : E) ≠ v k := by
          intro h
          apply z.2
          rw [hz]
          refine ⟨k, ?_⟩
          have : d = ⟨v k, mem_closedBall_zero_iff.2 (hv k).le⟩ := Subtype.ext h
          rw [this]; rfl
        refine ⟨⟨d, hd⟩, ?_, rfl⟩
        have : A.Q v hv (Sum.inr ⟨k, ⟨d, hd⟩⟩) = z := Subtype.ext hz.symm
        change A.Q v hv (Sum.inr ⟨k, ⟨d, hd⟩⟩) ∈ s
        rw [this]; exact hzs
      · rintro ⟨d', hd', rfl⟩
        exact ⟨_, hd', rfl⟩
    · have hT : IsOpen {w : W | A.Q v hv (Sum.inl w) ∈ s} := hs.preimage continuous_inl
      convert hT using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hzs, hz⟩
        have : A.Q v hv (Sum.inl w) = z := Subtype.ext hz.symm
        rw [this]; exact hzs
      · intro h
        exact ⟨_, h, rfl⟩
  have : s = Subtype.val ⁻¹' (Subtype.val '' s : Set Z) :=
    (Set.preimage_image_eq _ Subtype.val_injective).symm
  rw [this]
  exact himg.preimage continuous_subtype_val

/-- The radial homotopy of the `k`-th punctured disk, as a point of the punctured disk. -/
def radial (k : K) (d : {d : closedBall (0 : E) 1 // (d : E) ≠ v k}) (t : I) :
    {d : closedBall (0 : E) 1 // (d : E) ≠ v k} :=
  ⟨⟨Radial.G (v k) d.1 t, mem_closedBall_zero_iff.2
    (Radial.G_mem (hv k) d.2 (mem_closedBall_zero_iff.1 d.1.2) t.2).1⟩,
    (Radial.G_mem (hv k) d.2 (mem_closedBall_zero_iff.1 d.1.2) t.2).2⟩

lemma continuous_radial (k : K) :
    Continuous fun p : {d : closedBall (0 : E) 1 // (d : E) ≠ v k} × I => radial v hv k p.1 p.2 := by
  refine (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
  have hc := Radial.continuousOn_G (v := v k) (hv k)
  have h := hc.comp_continuous ((continuous_subtype_val.comp (continuous_subtype_val.comp
    continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))
    fun p : {d : closedBall (0 : E) 1 // (d : E) ≠ v k} × I => p.1.2
  exact h

/-- The deformation on the cover `W ⊔ (⊔ punctured disks)`. -/
def Hsum : (W ⊕ PDisk v) × I → ((A.punct v hv)ᶜ : Set Z)
  | (Sum.inl w, _) => A.Q v hv (Sum.inl w)
  | (Sum.inr d, t) => A.Q v hv (Sum.inr ⟨d.1, radial v hv d.1 d.2 t⟩)

lemma continuous_Hsum : Continuous (A.Hsum v hv) := by
  have : A.Hsum v hv = (fun x => Sum.elim (fun p : W × I => A.Q v hv (Sum.inl p.1))
      (fun p : PDisk v × I => A.Q v hv (Sum.inr ⟨p.1.1, radial v hv p.1.1 p.1.2 p.2⟩)) x) ∘
      (Homeomorph.sumProdDistrib) := by
    funext ⟨x, t⟩
    rcases x with w | d <;> rfl
  rw [this]
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  have hg : Continuous (fun p : PDisk v × I =>
      A.Q v hv (Sum.inr ⟨p.1.1, radial v hv p.1.1 p.1.2 p.2⟩)) := by
    have : (fun p : PDisk v × I => A.Q v hv (Sum.inr ⟨p.1.1, radial v hv p.1.1 p.1.2 p.2⟩)) =
        (fun q : Σ k : K, {d : closedBall (0 : E) 1 // (d : E) ≠ v k} × I =>
          A.Q v hv (Sum.inr ⟨q.1, radial v hv q.1 q.2.1 q.2.2⟩)) ∘ Homeomorph.sigmaProdDistrib := by
      funext ⟨⟨k, d⟩, t⟩; rfl
    rw [this]
    refine Continuous.comp ?_ (Homeomorph.continuous _)
    refine continuous_sigma fun k => ?_
    exact (A.continuous_Q v hv).comp (continuous_inr.comp (continuous_sigmaMk.comp
      (continuous_radial v hv k)))
  exact continuous_sum_dom.2 ⟨(A.continuous_Q v hv).comp (continuous_inl.comp continuous_fst), hg⟩

lemma Φ_mem_range_j {k : K} {d : closedBall (0 : E) 1} (hd : ‖(d : E)‖ = 1) :
    A.Φ ⟨k, d⟩ ∈ Set.range A.j := by
  refine ⟨A.α ⟨k, ⟨d, mem_sphere_zero_iff_norm.2 hd⟩⟩, ?_⟩
  exact (ConcreteCategory.congr_hom A.isPushout.w ⟨k, ⟨d, mem_sphere_zero_iff_norm.2 hd⟩⟩).symm

lemma radial_of_sphere {k : K} (d : {d : closedBall (0 : E) 1 // (d : E) ≠ v k})
    (hd : ‖(d.1 : E)‖ = 1) (t : I) : radial v hv k d t = d := by
  apply Subtype.ext; apply Subtype.ext
  exact Radial.G_of_norm_eq_one (hv k) d.2 hd t

/-- `Hsum` is constant on the fibres of `Q`. -/
lemma Hsum_congr {x x' : W ⊕ PDisk v} (h : A.Q v hv x = A.Q v hv x') (t : I) :
    A.Hsum v hv (x, t) = A.Hsum v hv (x', t) := by
  have h' := congrArg Subtype.val h
  rcases x with w | ⟨k, d⟩ <;> rcases x' with w' | ⟨k', d'⟩
  · change A.Q v hv (Sum.inl w) = A.Q v hv (Sum.inl w')
    exact h
  · change A.j w = A.Φ ⟨k', d'.1⟩ at h'
    have hs := A.mem_sphere_of_eq h'.symm
    change A.Q v hv (Sum.inl w) = A.Q v hv (Sum.inr ⟨k', radial v hv k' d' t⟩)
    rw [radial_of_sphere v hv d' hs, h]
  · change A.Φ ⟨k, d.1⟩ = A.j w' at h'
    have hs := A.mem_sphere_of_eq h'
    change A.Q v hv (Sum.inr ⟨k, radial v hv k d t⟩) = A.Q v hv (Sum.inl w')
    rw [radial_of_sphere v hv d hs, h]
  · change A.Φ ⟨k, d.1⟩ = A.Φ ⟨k', d'.1⟩ at h'
    change A.Q v hv (Sum.inr ⟨k, radial v hv k d t⟩) = A.Q v hv (Sum.inr ⟨k', radial v hv k' d' t⟩)
    rcases A.eq_or_sphere h' with he | ⟨hs, hs'⟩
    · have h1 : k = k' := congrArg Sigma.fst he
      subst h1
      have h2 := eq_of_heq (Sigma.mk.inj he).2
      have : d = d' := Subtype.ext h2
      rw [this]
    · rw [radial_of_sphere v hv d hs, radial_of_sphere v hv d' hs']
      exact h

/-- **The deformation** `H : (Z \ P) × I ⟶ Z \ P`. -/
def H : ((A.punct v hv)ᶜ : Set Z) × I → ((A.punct v hv)ᶜ : Set Z) := fun p =>
  A.Hsum v hv (Function.surjInv (A.surjective_Q v hv) p.1, p.2)

lemma H_Q (x : W ⊕ PDisk v) (t : I) : A.H v hv (A.Q v hv x, t) = A.Hsum v hv (x, t) :=
  A.Hsum_congr v hv (Function.surjInv_eq (A.surjective_Q v hv) _) t

lemma continuous_H : Continuous (A.H v hv) := by
  refine (A.isQuotientMap_Q v hv).continuous_lift_prod_left ?_
  have : (fun p : (W ⊕ PDisk v) × I => A.H v hv (A.Q v hv p.1, p.2)) = A.Hsum v hv := by
    funext p; exact A.H_Q v hv p.1 p.2
  rw [this]
  exact A.continuous_Hsum v hv

end CellAttach

end Attach

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
