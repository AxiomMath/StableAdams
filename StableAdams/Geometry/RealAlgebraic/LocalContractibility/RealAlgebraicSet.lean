module

public import StableAdams.Geometry.RealAlgebraic.LocalContractibility.Realification
public import StableAdams.Geometry.RealAlgebraic.Triangulation.SimplicialComplex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Geometry.RealAlgebraic.Triangulation.TriangulatedBase
import StableAdams.Geometry.RealAlgebraic.Triangulation.Existence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Real algebraic sets are strongly locally contractible

`realAlgSLC : RealAlgSLC`: every real algebraic set `{y : ι → ℝ | ∀ p ∈ S, p y = 0}` is strongly
locally contractible. At a point `a`, a cylindrical decomposition adapted to finitely many
generators, the unit-ball polynomial `1 - ∑ (x_i - a_i)²` and the coordinates `x_i - a_i`
triangulates `K = V ∩ closedBall a 1` with `a` a vertex; the open stars of the vertex are
contractible open neighbourhoods.

`analyticLocallyH1Trivial`: the exact existing predicate
`StableAdams.EtaleHomotopyType.Artin.AnalyticLocallyH1Trivial k Z` for every affine finite-type complex scheme.
-/

noncomputable section

open Set Filter Topology Metric MvPolynomial

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- Finitely many polynomials cut out the same zero set (Hilbert's basis theorem). -/
lemma exists_finset_rZero {N : ℕ} (S : Set (MvPolynomial (Fin N) ℝ)) :
    ∃ T : Finset (MvPolynomial (Fin N) ℝ), rZero S = rZero (T : Set (MvPolynomial (Fin N) ℝ)) := by
  classical
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (Ideal.span S) : (Ideal.span S).FG)
  refine ⟨T, ?_⟩
  ext y
  have key : ∀ (R : Set (MvPolynomial (Fin N) ℝ)), y ∈ rZero R ↔
      Ideal.span R ≤ RingHom.ker (MvPolynomial.eval y) := fun R => by
    rw [Ideal.span_le]
    exact ⟨fun h p hp => (RingHom.mem_ker).2 (h p hp), fun h p hp => (RingHom.mem_ker).1 (h hp)⟩
  rw [key, key, ← hT]

/-- In a face with two vertices the open simplex has two points. -/
lemma OSC.openSimplex_two {L : OSC} {σ : Finset L.V} (hσ : σ ∈ L.faces) {v w : L.V}
    (hv : v ∈ σ) (hw : w ∈ σ) (hvw : v ≠ w) :
    ∃ u ∈ L.openSimplex σ, ∃ u' ∈ L.openSimplex σ, u ≠ u' := by
  classical
  set b := L.bary σ
  have hb := L.bary_mem_openSimplex hσ
  set δ := b w / 2
  have hbw : 0 < b w := L.bary_pos hw
  set u' : L.V → ℝ := fun x => b x + (if x = v then δ else 0) - (if x = w then δ else 0)
  have hδ : 0 < δ := half_pos hbw
  have hu'v : u' v = b v + δ := by
    show b v + (if v = v then δ else 0) - (if v = w then δ else 0) = b v + δ
    rw [ite_eq_left rfl, ite_eq_right hvw]; ring
  have hu'w : u' w = b w - δ := by
    show b w + (if w = v then δ else 0) - (if w = w then δ else 0) = b w - δ
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hvw)]; ring
  refine ⟨b, hb, u', ⟨⟨fun x => ?_, ?_, ?_⟩, ?_⟩, fun h => ?_⟩
  · simp only [u']
    have := L.bary_nonneg σ x
    split_ifs with h1 h2 h2
    · subst h1; exact absurd h2 hvw
    · linarith
    · subst h2; simp only [δ]; linarith
    · linarith
  · have : ∑ x, u' x = ∑ x, b x := by
      simp only [u', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [this]; exact L.sum_bary (L.ne σ hσ)
  · have : L.supp u' = σ := by
      ext x
      rw [OSC.mem_supp]
      constructor
      · intro hx; by_contra hxσ
        apply hx
        have hx1 : x ≠ v := fun h => hxσ (h ▸ hv)
        have hx2 : x ≠ w := fun h => hxσ (h ▸ hw)
        simp [u', hx1, hx2, b, OSC.bary, hxσ]
      · intro hx
        by_cases h1 : x = v
        · subst h1; rw [hu'v]; linarith [L.bary_pos hx, show 0 < δ from by positivity]
        · by_cases h2 : x = w
          · subst h2; rw [hu'w]; simp only [δ]; linarith
          · simp only [u', h1, h2, ite_false, add_zero, sub_zero]; exact (L.bary_pos hx).ne'
    rw [this]; exact hσ
  · ext x
    rw [OSC.mem_supp]
    constructor
    · intro hx; by_contra hxσ
      apply hx
      have hx1 : x ≠ v := fun h => hxσ (h ▸ hv)
      have hx2 : x ≠ w := fun h => hxσ (h ▸ hw)
      simp [u', hx1, hx2, b, OSC.bary, hxσ]
    · intro hx
      by_cases h1 : x = v
      · subst h1; rw [hu'v]; linarith [L.bary_pos hx, show 0 < δ from by positivity]
      · by_cases h2 : x = w
        · subst h2; rw [hu'w]; simp only [δ]; linarith
        · simp only [u', h1, h2, ite_false, add_zero, sub_zero]; exact (L.bary_pos hx).ne'
  · have := congrFun h v
    rw [hu'v] at this
    have : (0 : ℝ) < δ := by positivity
    linarith

/-- A point whose open simplex is a singleton is a vertex. -/
lemma OSC.eq_vtx_of_singleton {L : OSC} {t : L.V → ℝ} {v : L.V} (ht : t ∈ L.openSimplex {v}) :
    t = L.vtx v := by
  funext x
  by_cases hx : x = v
  · subst hx
    have h1 := ht.1.2.1
    rw [← Finset.sum_subset (Finset.subset_univ {x}) (fun y _ hy => by
      by_contra h
      have : y ∈ L.supp t := (L.mem_supp).2 h
      rw [ht.2] at this
      exact hy this), Finset.sum_singleton] at h1
    simp only [OSC.vtx, Pi.single_eq_same]; exact h1
  · have : t x = 0 := by
      by_contra h
      have : x ∈ L.supp t := (L.mem_supp).2 h
      rw [ht.2, Finset.mem_singleton] at this
      exact hx this
    simp [OSC.vtx, Pi.single_apply, hx, this]

/-- **Strong local contractibility at a point of a real algebraic set (finite presentation).** -/
theorem slc_rZero_finset {N : ℕ} (T : Finset (MvPolynomial (Fin N) ℝ)) :
    StronglyLocallyContractibleSpace (rZero (T : Set (MvPolynomial (Fin N) ℝ))) := by
  classical
  refine ⟨fun x => ?_⟩
  rw [hasBasis_self]
  intro U hU
  set a := x.1
  -- the adapted family
  set q : MvPolynomial (Fin N) ℝ := 1 - ∑ i, (X i - C (a i)) ^ 2
  set lin : Fin N → MvPolynomial (Fin N) ℝ := fun i => X i - C (a i)
  set F : Finset (MvPolynomial (Fin N) ℝ) := T ∪ {q} ∪ Finset.univ.image lin
  have hevq : ∀ y, eval y q = 1 - ∑ i, (y i - a i) ^ 2 := fun y => by simp [q]
  have hevl : ∀ y i, eval y (lin i) = y i - a i := fun y i => by simp [lin]
  obtain ⟨𝒞, hcad, -, hcov, -, hsign⟩ := exists_cad N F
  set K : Set (Fin N → ℝ) := {y | (∀ p ∈ T, eval y p = 0) ∧ 0 ≤ eval y q}
  -- `K` is compact
  have hKcl : IsClosed K := by
    have h1 : {y : Fin N → ℝ | ∀ p ∈ T, eval y p = 0} = ⋂ p ∈ T, {y | eval y p = 0} := by
      ext y; simp
    have h2 : IsClosed {y : Fin N → ℝ | ∀ p ∈ T, eval y p = 0} := by
      rw [h1]
      exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
    exact h2.inter (isClosed_le continuous_const (MvPolynomial.continuous_eval q))
  have hKbd : Bornology.IsBounded K := by
    refine (isBounded_closedBall (x := a) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    have hq := hy.2
    rw [hevq] at hq
    have : (y i - a i) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => (y i - a i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
      linarith
    rw [Real.dist_eq]
    nlinarith [abs_nonneg (y i - a i), sq_abs (y i - a i)]
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl hKbd
  -- `K` is a union of cells
  have hKcells : ∀ C ∈ 𝒞, (C ∩ K).Nonempty → C ⊆ K := by
    rintro C hC ⟨y₀, hy₀C, hy₀K⟩ y hy
    refine ⟨fun p hp => ?_, ?_⟩
    · have := hsign C hC p (Finset.mem_union_left _ (Finset.mem_union_left _ hp)) y hy y₀ hy₀C
      rw [hy₀K.1 p hp, sign_zero] at this
      exact sign_eq_zero_iff.1 this
    · have := hsign C hC q (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_singleton_self _))) y hy y₀ hy₀C
      rcases hy₀K.2.eq_or_lt with h | h
      · rw [← h, sign_zero] at this; exact (sign_eq_zero_iff.1 this).ge
      · rw [sign_pos h] at this; exact (sign_eq_one_iff.1 this).le
  obtain ⟨L, h, hhc, hhi, hhimg, hhcomp⟩ := triangulate N 𝒞 hcad hcov K hKc hKcells
  -- the point is a vertex
  have haK : a ∈ K := ⟨fun p hp => x.2 p hp, by rw [hevq]; simp⟩
  obtain ⟨t₀, ht₀, hta⟩ : a ∈ h '' L.real := hhimg ▸ haK
  set σ₀ := L.supp t₀
  have ht₀σ : t₀ ∈ L.openSimplex σ₀ := ⟨ht₀, rfl⟩
  obtain ⟨C₀, hC₀, hC₀sub⟩ := hhcomp σ₀ ht₀.2.2
  have hC₀a : ∀ y ∈ C₀, y = a := by
    have haC : a ∈ C₀ := hC₀sub ⟨t₀, ht₀σ, hta⟩
    intro y hy
    funext i
    have := hsign C₀ hC₀ (lin i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))) y hy a haC
    rw [hevl, hevl, sub_self, sign_zero] at this
    linarith [sign_eq_zero_iff.1 this]
  obtain ⟨v, hv⟩ := L.ne σ₀ ht₀.2.2
  have hσ₀ : σ₀ = {v} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩
    by_contra hwv
    obtain ⟨u, hu, u', hu', hne⟩ := OSC.openSimplex_two ht₀.2.2 hw hv hwv
    exact hne (hhi hu.1 hu'.1 ((hC₀a _ (hC₀sub ⟨u, hu, rfl⟩)).trans
      (hC₀a _ (hC₀sub ⟨u', hu', rfl⟩)).symm))
  have hvf : {v} ∈ L.faces := hσ₀ ▸ ht₀.2.2
  have ht₀v : t₀ = L.vtx v := OSC.eq_vtx_of_singleton (hσ₀ ▸ ht₀σ)
  -- the realization is a closed embedding onto `K`
  haveI : CompactSpace L.real := isCompact_iff_compactSpace.1 L.isCompact_real
  set f : L.real → (Fin N → ℝ) := fun t => h t.1
  have hfc : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hhc)
  have hfi : Function.Injective f := fun t t' he => Subtype.ext (hhi t.2 t'.2 he)
  have hfemb : IsClosedEmbedding f := hfc.isClosedEmbedding hfi
  have hfrange : Set.range f = K := by
    rw [← hhimg]; ext y; simp [f]
  -- the neighbourhood `U` in ambient terms
  obtain ⟨O, hO, hOU⟩ : ∃ O ∈ 𝓝 a, Subtype.val ⁻¹' O ⊆ U := by
    rw [nhds_subtype, mem_comap] at hU
    exact hU
  set O' := O ∩ {y | ∑ i, (y i - a i) ^ 2 < 1}
  have hO' : O' ∈ 𝓝 a := by
    refine inter_mem hO (IsOpen.mem_nhds ?_ (by simp))
    exact isOpen_lt (continuous_finsetSum _ fun i _ => ((continuous_apply i).sub
      continuous_const).pow 2) continuous_const
  -- a contractible star inside the preimage
  set t₀' : L.real := ⟨L.vtx v, L.vtx_mem hvf⟩
  have hft₀ : f t₀' = a := by simp only [f, t₀']; rw [← ht₀v]; exact hta
  have hpre : f ⁻¹' O' ∈ 𝓝 t₀' := hfc.continuousAt.preimage_mem_nhds (hft₀ ▸ hO')
  obtain ⟨s, ⟨hsn, hsc⟩, hsO⟩ := (L.vertex_contractible_basis hvf).mem_iff.1 hpre
  -- its image, as a subset of `V`
  have himgV : ∀ t ∈ s, f t ∈ rZero (T : Set (MvPolynomial (Fin N) ℝ)) := fun t _ => by
    have : f t ∈ K := hfrange ▸ ⟨t, rfl⟩
    exact this.1
  set TV : Set (rZero (T : Set (MvPolynomial (Fin N) ℝ))) := {y | y.1 ∈ f '' s}
  refine ⟨TV, ?_, ?_, ?_⟩
  · -- a neighbourhood of `x`
    obtain ⟨s', hs's, hs'o, ht₀s'⟩ := _root_.mem_nhds_iff.1 hsn
    obtain ⟨P, hPo, hPs'⟩ := (hfemb.isInducing.isOpen_iff).1 hs'o
    have hball : IsOpen {y : Fin N → ℝ | ∑ i, (y i - a i) ^ 2 < 1} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => ((continuous_apply i).sub
        continuous_const).pow 2) continuous_const
    refine mem_of_superset (IsOpen.mem_nhds ((hPo.inter hball).preimage continuous_subtype_val)
      ⟨?_, by simp [a]⟩) ?_
    · show a ∈ P
      have : t₀' ∈ f ⁻¹' P := hPs' ▸ ht₀s'
      rwa [Set.mem_preimage, hft₀] at this
    · rintro y ⟨hyP, hyb⟩
      have hyK : y.1 ∈ K := ⟨fun p hp => y.2 p hp, by rw [hevq]; simp only [mem_ofPred_eq] at hyb; linarith⟩
      obtain ⟨t, ht⟩ : y.1 ∈ Set.range f := hfrange ▸ hyK
      refine ⟨t, hs's ?_, ht⟩
      rw [← hPs']
      show f t ∈ P
      rw [ht]; exact hyP
  · -- contractible: homeomorphic to `s`
    have hemb : IsEmbedding (fun t : s => f t.1) := hfemb.isEmbedding.comp IsEmbedding.subtypeVal
    have hrange : Set.range (fun t : s => f t.1) = f '' s := by ext; simp
    let e₁ : s ≃ₜ Set.range (fun t : s => f t.1) := hemb.toHomeomorph
    let e₂ : TV ≃ₜ Set.range (fun t : s => f t.1) :=
      { toFun := fun y => ⟨y.1.1, hrange ▸ y.2⟩
        invFun := fun y => ⟨⟨y.1, by
            obtain ⟨t, ht⟩ := y.2
            rw [← ht]; exact himgV t.1 t.2⟩, by
            show y.1 ∈ f '' s
            rw [← hrange]; exact y.2⟩
        left_inv := fun y => rfl
        right_inv := fun y => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    haveI := hsc
    exact (e₂.trans e₁.symm).contractibleSpace
  · -- inside `U`
    rintro y ⟨t, hts, hty⟩
    apply hOU
    show y.1 ∈ O
    rw [← hty]
    exact (hsO hts).1

/-- **Real algebraic sets are strongly locally contractible.** -/
theorem realAlgSLC : RealAlgSLC := by
  intro ι _ S
  classical
  set N := Fintype.card ι
  set e : ι ≃ Fin N := Fintype.equivFin ι
  set S' : Set (MvPolynomial (Fin N) ℝ) := MvPolynomial.rename e '' S
  obtain ⟨T, hT⟩ := exists_finset_rZero S'
  have hmem : ∀ y : ι → ℝ, y ∈ rZero S ↔ (fun i => y (e.symm i)) ∈ rZero S' := by
    intro y
    constructor
    · rintro hy _ ⟨p, hp, rfl⟩
      rw [MvPolynomial.eval_rename]
      have : ((fun i => y (e.symm i)) ∘ e) = y := by funext j; simp
      rw [this]; exact hy p hp
    · intro hy p hp
      have := hy _ ⟨p, hp, rfl⟩
      rw [MvPolynomial.eval_rename] at this
      have h2 : ((fun i => y (e.symm i)) ∘ e) = y := by funext j; simp
      rwa [h2] at this
  let E : rZero S ≃ₜ rZero (T : Set (MvPolynomial (Fin N) ℝ)) :=
    { toFun := fun y => ⟨fun i => y.1 (e.symm i), hT ▸ (hmem y.1).1 y.2⟩
      invFun := fun z => ⟨fun j => z.1 (e j), (hmem _).2 (by
        have : (fun i => z.1 (e (e.symm i))) = z.1 := by funext i; simp
        rw [this, hT]; exact z.2)⟩
      left_inv := fun y => Subtype.ext (funext fun j => by simp)
      right_inv := fun z => Subtype.ext (funext fun i => by simp)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_pi fun j => (continuous_apply (e j)).comp continuous_subtype_val }
  have := slc_rZero_finset T
  exact StableAdams.EtaleHomotopyType.Artin.Homeomorph.stronglyLocallyContractibleSpace' E

/-- **Local `H¹` triviality of affine finite-type complex schemes** — the exact existing
predicate, for every affine locally finite-type scheme over `Spec ℂ`, singular, reducible and
nonreduced schemes included. -/
theorem analyticLocallyH1Trivial (k : Type) [Field k] (Z : CategoryTheory.Over StableAdams.AlgebraicPermutativeCategories.SpecC)
    [AlgebraicGeometry.IsAffine Z.left] [AlgebraicGeometry.LocallyOfFiniteType Z.hom] :
    StableAdams.EtaleHomotopyType.Artin.AnalyticLocallyH1Trivial k Z :=
  analyticLocallyH1Trivial_of_realAlgSLC realAlgSLC k Z

end StableAdams.ConnectiveComplexKTheory.SingularLocal
