module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.MovingPointsComplement
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.ConvexTube
import StableAdams.Topology.Covering.PuncturedPlane.CoveringCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.BadSet
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.Transport
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.NoetherPositionCovering
import StableAdams.Topology.Covering.PuncturedPlane.PuncturedDisc
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Curves have no cohomology in degrees `≥ 2`

* `constCoh_of_disjoint`: on a set mapped into a union of pairwise disjoint open sets of `ℂ`, vanishing on each
  piece gives vanishing on the set;
* `strip`, `convex_strip`, `starConvex_stripSlit`: the open strip below and around a bad point, and
  its slit part;
* **`constCoh_strip_cover`**: a proper map `c : X → ℂ` from a Hausdorff strongly locally contractible space with
  finite fibres that is a covering off finitely many points with distinct real parts has `H^{m+2}(X; k) = 0`. Cover
  `ℂ` by the downward-slit plane (contractible) and disjoint strips around the bad points: coverings of the
  slit plane and of the slit strips are acyclic, and tubes over the strips have no `H^{≥ 2}` (`constCoh_convex_tube`); Mayer–Vietoris;
* **`constCoh_curve_two`**: for reduced `A` finite over `ℂ[x₀]`, `H^{m+2}(A^{an}; k) = 0` for every
  field `k`.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (k : Type) [Field k]

section disjoint

variable {X : Type} [TopologicalSpace X] (c : X → ℂ) (hc : Continuous c) {n : ℕ} (O : Fin n → Set ℂ)
  (hO : ∀ j, IsOpen (O j)) (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (S : Set X)
  (hS : ∀ x ∈ S, ∃ j, c x ∈ O j)

/-- The index of the piece containing a point. -/
def pieceIdx (x : S) : Fin n := Classical.choose (hS x.1 x.2)

omit [TopologicalSpace X] in
lemma pieceIdx_spec (x : S) : c x.1 ∈ O (pieceIdx c O S hS x) := Classical.choose_spec (hS x.1 x.2)

omit [TopologicalSpace X] in
include hdisj in
lemma pieceIdx_eq {x : S} {j : Fin n} : pieceIdx c O S hS x = j ↔ c x.1 ∈ O j := by
  refine ⟨fun h => h ▸ pieceIdx_spec c O S hS x, fun h => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (hdisj _ _ hne) (pieceIdx_spec c O S hS x) h

include hc hO hdisj in
lemma continuous_pieceIdx : Continuous (pieceIdx c O S hS) := by
  refine continuous_discrete_rng.2 fun j => ?_
  have : pieceIdx c O S hS ⁻¹' {j} = Subtype.val ⁻¹' (c ⁻¹' O j) := by
    ext x; exact pieceIdx_eq c O hdisj S hS
  rw [this]; exact ((hO j).preimage hc).preimage continuous_subtype_val

include hc hO hdisj hS in
/-- **Vanishing over disjoint open pieces.** -/
theorem constCoh_of_disjoint {m : ℕ}
    (h : ∀ j, ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (S ∩ c ⁻¹' O j : Set X))) (m + 1), e = 0) :
    ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of S)) (m + 1), e = 0 := by
  intro e
  let κ : C(TopCat.of S, Fin n) := ⟨pieceIdx c O S hS, continuous_pieceIdx c hc O hO hdisj S hS⟩
  refine eq_zero_of_fibres k κ e fun j => ?_
  let φ : fibre κ j ≃ₜ (S ∩ c ⁻¹' O j : Set X) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, (pieceIdx_eq c O hdisj S hS).1 x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, (pieceIdx_eq c O hdisj S hS).2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
  let ψ := TopCat.isoOfHomeo (X := fibre κ j) (Y := TopCat.of (S ∩ c ⁻¹' O j : Set X)) φ
  apply (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map ψ.inv) (m + 1)).1
  rw [map_zero]
  exact h j _

end disjoint

section strip

/-- The open strip around and below `b`. -/
def strip (b : ℂ) (δ : ℝ) : Set ℂ := {z | |z.re - b.re| < δ ∧ z.im < b.im + δ}

lemma isOpen_strip (b : ℂ) (δ : ℝ) : IsOpen (strip b δ) :=
  (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt Complex.continuous_im continuous_const)

lemma convex_strip (b : ℂ) (δ : ℝ) : Convex ℝ (strip b δ) := by
  intro x hx y hy s t hs ht hst
  have hre : (s • x + t • y).re - b.re = s * (x.re - b.re) + t * (y.re - b.re) := by
    rw [re_add_smul]; linear_combination b.re * hst
  have him : (s • x + t • y).im = s * x.im + t * y.im := im_add_smul x y s t
  refine ⟨?_, ?_⟩
  · rw [hre]
    calc |s * (x.re - b.re) + t * (y.re - b.re)| ≤ s * |x.re - b.re| + t * |y.re - b.re| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ < δ := by
          rcases eq_or_lt_of_le hs with h0 | h0
          · subst h0; simp at hst; subst hst; simpa using hy.1
          · have e := show s * δ + t * δ = δ by rw [← add_mul, hst, one_mul]
            linarith [mul_lt_mul_of_pos_left hx.1 h0, mul_le_mul_of_nonneg_left hy.1.le ht]
  · rw [him]
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0; simp at hst; subst hst; simpa using hy.2
    · have e := show s * (b.im + δ) + t * (b.im + δ) = b.im + δ by rw [← add_mul, hst, one_mul]
      linarith [mul_lt_mul_of_pos_left hx.2 h0, mul_le_mul_of_nonneg_left hy.2.le ht]

lemma mem_strip_self (b : ℂ) {δ : ℝ} (hδ : 0 < δ) : b ∈ strip b δ := ⟨by simpa using hδ, by linarith⟩

/-- The strip minus the downward ray from `b`. -/
def stripSlit (b : ℂ) (δ : ℝ) : Set ℂ := {z | z ∈ strip b δ ∧ ¬ (z.re = b.re ∧ z.im ≤ b.im)}

lemma starConvex_stripSlit (b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    StarConvex ℝ (b + ((δ / 2 : ℝ) : ℂ) * Complex.I) (stripSlit b δ) := by
  intro w hw s t hs ht hst
  set c := b + ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hcre : c.re = b.re := by simp [c]
  have hcim : c.im = b.im + δ / 2 := by simp [c]
  have hcS : c ∈ strip b δ := ⟨by rw [hcre]; simpa using hδ, by rw [hcim]; linarith⟩
  refine ⟨convex_strip b δ hcS hw.1 hs ht hst, ?_⟩
  rintro ⟨h1, h2⟩
  rw [re_add_smul, hcre] at h1
  rw [im_add_smul, hcim] at h2
  have e3 : s * b.im + t * b.im = b.im := by rw [← add_mul, hst, one_mul]
  rcases eq_or_lt_of_le ht with h0 | h0
  · subst h0; simp at hst; subst hst; linarith
  · have hwre : w.re = b.re := by
      have : t * w.re = t * b.re := by
        linarith [show s * b.re + t * b.re = b.re by rw [← add_mul, hst, one_mul]]
      exact mul_left_cancel₀ h0.ne' this
    have hwim : b.im < w.im := by
      by_contra hle; push Not at hle; exact hw.2 ⟨hwre, hle⟩
    have e1 := mul_pos h0 (sub_pos.2 hwim)
    have e2 : 0 ≤ s * (δ / 2) := mul_nonneg hs (by linarith)
    nlinarith

lemma contractible_stripSlit (b : ℂ) {δ : ℝ} (hδ : 0 < δ) : ContractibleSpace (stripSlit b δ) := by
  have hc : b + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ stripSlit b δ := by
    refine ⟨⟨by simpa using hδ, by simp; linarith⟩, fun h => ?_⟩
    have := h.2; simp at this; linarith
  exact (starConvex_stripSlit b hδ).contractibleSpace ⟨_, hc⟩

end strip

/-- **A proper finite covering of `ℂ` off finitely many points has no cohomology in degrees `≥ 2`.** -/
theorem constCoh_strip_cover {X : Type} [TopologicalSpace X] [T2Space X] [StronglyLocallyContractibleSpace X]
    (c : X → ℂ) (hc : Continuous c) (hprop : IsProperMap c) {n : ℕ} (a : Fin n → ℂ)
    (hre : Function.Injective fun j => (a j).re) (hcov : IsCoveringMapOn c (Punct a))
    (hfib : ∀ w, (c ⁻¹' {w}).Finite) (m : ℕ) :
    ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of X)) (m + 2), e = 0 := by
  obtain ⟨r0, hr0, hsep0⟩ := exists_sep (fun j => ((a j).re : ℂ))
    (fun i j h => hre (Complex.ofReal_injective h))
  set δ := r0 / 2
  have hδ : 0 < δ := by positivity
  have hsep : ∀ i j, i ≠ j → 2 * δ ≤ |(a i).re - (a j).re| := fun i j h => by
    have := hsep0 i j h
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    simp only [δ]; linarith
  have hfar : ∀ j i, i ≠ j → ∀ z ∈ strip (a j) δ, δ < |z.re - (a i).re| := by
    intro j i hij z hz
    have h1 := hsep i j hij
    have h2 := hz.1
    have h3 : |(a i).re - (a j).re| ≤ |z.re - (a i).re| + |z.re - (a j).re| := by
      calc |(a i).re - (a j).re| = |((a i).re - z.re) + (z.re - (a j).re)| := by ring_nf
        _ ≤ |(a i).re - z.re| + |z.re - (a j).re| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (strip (a i) δ) (strip (a j) δ) := fun i j hij =>
    Set.disjoint_left.2 fun z hzi hzj => by
      have := hfar j i hij z hzj
      linarith [hzi.1]
  have hstripP : ∀ j, strip (a j) δ \ {a j} ⊆ Punct a := by
    intro j z hz i hi
    by_cases hij : i = j
    · subst hij; exact hz.2 hi
    · have := hfar j i hij z hz.1
      rw [hi, sub_self, abs_zero] at this
      linarith
  have hslitP : slitDown a ⊆ Punct a := fun z hz j => ne_of_mem_slitDown a hz j
  have hslit_strip : ∀ j, strip (a j) δ ∩ slitDown a = stripSlit (a j) δ := by
    intro j
    ext z
    constructor
    · rintro ⟨hz, hs⟩; exact ⟨hz, hs j⟩
    · rintro ⟨hz, hs⟩
      refine ⟨hz, fun i hi => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hs hi
      · have := hfar j i hij z hz
        rw [hi.1, sub_self, abs_zero] at this
        linarith
  have hstripSlitP : ∀ j, stripSlit (a j) δ ⊆ Punct a := fun j z hz => by
    rw [← hslit_strip] at hz; exact hslitP hz.2
  let U : Set X := c ⁻¹' slitDown a
  let V : Set X := c ⁻¹' ⋃ j, strip (a j) δ
  have hU : IsOpen U := (isOpen_slitDown a).preimage hc
  have hV : IsOpen V := (isOpen_iUnion fun j => isOpen_strip (a j) δ).preimage hc
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : c x ∈ slitDown a
    · exact Or.inl h
    · simp only [slitDown, mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨j, hj1, hj2⟩ := h
      refine Or.inr (mem_iUnion.2 ⟨j, ?_, ?_⟩)
      · rw [hj1, sub_self, abs_zero]; exact hδ
      · linarith
  refine constCoh_pair_eq_zero (T := TopCat.of X) U V hU hV hUV (m + 1) ?_ ?_ ?_
  · have : ContractibleSpace (TopCat.of (slitDown a)) := contractible_slitDown a
    exact covAcyc_of_contractible k (TopCat.of (slitDown a)) (TopCat.of U) ((slitDown a).restrictPreimage c)
      (hcov.mono hslitP).isCoveringMap_restrictPreimage (m + 1)
  · refine constCoh_of_disjoint k c hc (fun j => strip (a j) δ) (fun j => isOpen_strip (a j) δ) hdisj V
      (fun x hx => mem_iUnion.1 hx) (m := m + 1) fun j => ?_
    have hj : V ∩ c ⁻¹' strip (a j) δ = c ⁻¹' strip (a j) δ :=
      inter_eq_right.2 fun x hx => mem_iUnion.2 ⟨j, hx⟩
    rw [hj]
    have : StronglyLocallyContractibleSpace (c ⁻¹' strip (a j) δ) :=
      ((isOpen_strip (a j) δ).preimage hc).stronglyLocallyContractibleSpace
    let f : C(c ⁻¹' strip (a j) δ, ℂ) := ⟨fun y => c y.1, hc.comp continuous_subtype_val⟩
    have hsub := hstripP j
    let g : (f ⁻¹' (strip (a j) δ \ {a j})) ≃ₜ (c ⁻¹' (strip (a j) δ \ {a j})) :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
    exact constCoh_convex_tube k f (isOpen_strip (a j) δ) (convex_strip (a j) δ) (mem_strip_self (a j) hδ)
      (fun y => y.2)
      (show ((Subtype.val : c ⁻¹' strip (a j) δ → X) ⁻¹' (c ⁻¹' {a j})).Finite from
        (hfib (a j)).preimage Subtype.val_injective.injOn)
      (hprop.restrictPreimage _).isClosedMap
      (((hcov.mono hsub).isCoveringMap_restrictPreimage).comp_homeomorph g) m
  · refine constCoh_of_disjoint k c hc (fun j => strip (a j) δ) (fun j => isOpen_strip (a j) δ) hdisj (U ∩ V)
      (fun x hx => mem_iUnion.1 hx.2) (m := m) fun j => ?_
    have hj : U ∩ V ∩ c ⁻¹' strip (a j) δ = c ⁻¹' stripSlit (a j) δ := by
      rw [← hslit_strip]
      ext x
      constructor
      · rintro ⟨⟨hu, -⟩, hs⟩; exact ⟨hs, hu⟩
      · rintro ⟨hs, hu⟩; exact ⟨⟨hu, mem_iUnion.2 ⟨j, hs⟩⟩, hs⟩
    rw [hj]
    have : ContractibleSpace (TopCat.of (stripSlit (a j) δ)) := contractible_stripSlit (a j) hδ
    exact covAcyc_of_contractible k (TopCat.of (stripSlit (a j) δ)) (TopCat.of (c ⁻¹' stripSlit (a j) δ))
      ((stripSlit (a j) δ).restrictPreimage c) (hcov.mono (hstripSlitP j)).isCoveringMap_restrictPreimage m

open AffPt in
/-- **Curves have no cohomology in degrees `≥ 2`.** For every reduced `A` finite over `ℂ[x₀]` (singular, reducible,
disconnected or empty), `H^{m+2}(A^{an}; k) = 0` for every field `k`. -/
theorem constCoh_curve_two {A : Type} [CommRing A] [Algebra ℂ A] [IsReduced A]
    (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A) (hG : (G : MvPolynomial (Fin 1) ℂ →+* A).Finite) (m : ℕ) :
    ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (AffPt A))) (m + 2), e = 0 := by
  obtain ⟨G', H, hfin, hH, hcov⟩ := exists_noether_covering G hG
  have hH0 := ne_zero_of_unit_lc hH
  have : Algebra.FiniteType ℂ A := finiteType_of_finite hfin
  have : T2Space (AffPt A) := AffPt.isEmbedding_eval.t2Space
  have : StronglyLocallyContractibleSpace (AffPt A) := StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt A
  obtain ⟨n, a, ha, hpunct⟩ : ∃ (n : ℕ) (a : Fin n → ℂ), Function.Injective a ∧
      Punct a = {w | MvPolynomial.eval (fun _ => w) H ≠ 0} :=
    ⟨_, rootPts H, rootPts_injective H, Set.ext fun w =>
      ⟨fun hw => mem_O_of H hH0 ⟨w, hw⟩, fun hw => mem_punct_of H hH0 ⟨fun _ => w, hw⟩⟩⟩
  let c : AffPt A → ℂ := fun χ => χ (G' (X 0))
  have hc : Continuous c := AffPt.continuous_apply _
  have hcoord : ∀ χ, coordMap G' χ = fun _ => c χ := fun χ => fin1_eq _
  let e1 := Homeomorph.funUnique (Fin 1) ℂ
  have hce : c = e1 ∘ coordMap G' := rfl
  have hprop : IsProperMap c := by rw [hce]; exact e1.isProperMap.comp (isProperMap_coordMap hfin)
  have hcovc : IsCoveringMapOn c (Punct a) := by
    have h := hcov.homeomorph_comp e1
    have hs : Punct a = e1.symm ⁻¹' {z | MvPolynomial.eval z H ≠ 0} := by
      rw [hpunct]
      ext w
      show _ ↔ MvPolynomial.eval (e1.symm w) H ≠ 0
      rw [fin1_eq (e1.symm w)]
      rfl
    rw [hs, hce]; exact h
  have hfib : ∀ w : ℂ, (c ⁻¹' {w}).Finite := fun w =>
    (finite_fibre_coordMap hfin (fun _ => w)).subset fun χ hχ => by
      show coordMap G' χ = fun _ => w
      rw [hcoord χ]; funext i; exact hχ
  obtain ⟨t, ht⟩ := exists_shear a ha
  let sh := shear t
  have hcov' : IsCoveringMapOn (sh ∘ c) (Punct fun j => sh (a j)) := by
    have h := hcovc.homeomorph_comp sh
    have hs : (Punct fun j => sh (a j)) = sh.symm ⁻¹' Punct a := by
      ext z
      simp only [mem_preimage, Punct, mem_ofPred_eq]
      exact forall_congr' fun j => not_congr (sh.symm_apply_eq).symm
    rw [hs]; exact h
  exact constCoh_strip_cover k (sh ∘ c) (sh.continuous.comp hc) (sh.isProperMap.comp hprop) _ ht hcov'
    (fun w => by
      have : sh ∘ c ⁻¹' {w} = c ⁻¹' {sh.symm w} := by
        ext χ
        simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
        exact sh.eq_symm_apply.symm
      rw [this]; exact hfib _) m

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
