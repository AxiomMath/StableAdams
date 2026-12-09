module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberExtension
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.SubcomplexNeighborhood
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RestrictionVanishing
import StableAdams.Geometry.RealAlgebraic.Triangulation.TriangulatedBase
import StableAdams.Geometry.RealAlgebraic.Triangulation.Existence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Semialgebraic compact windows

A generalization of the window theory from
Euclidean balls to arbitrary bounded windows `K = X ∩ {P₁ ≥ 0, …, P_k ≥ 0}` cut out by finitely many real polynomial
inequalities (for instance a ball intersected with the preimage of a polydisc under a projection, as needed for
fibrewise arguments over a base point). Only the window polynomial of
the CAD changes (`exists_cad` is applied to `S_A ∪ Q`).

* `semiWin`, `isClosed_semiWin`, `isBounded_semiWin_of_ball`, `isCompact_semiWin`;
* **`exists_marked_triangulation_gen`**: the CAD-compatible marked triangulation of `(X ∩ K, A ∩ K)`;
* **`exists_marked_model_gen`**: `K ≃ₜ |sd L|` carrying the vertex-marked set onto `A ∩ K`;
* **`gen_restrict_zero`**, **`exists_retract_gen`**: vanishing near `A ∩ K` and retracting neighbourhoods;
* `affSemiWin`, **`affSemiWinHomeo`**: the complex window in real coordinates;
* **`affSemi_restrict_zero`**, **`exists_retract_affSemi`**: the complex closed pair in a semialgebraic window.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.ConnectiveComplexKTheory.SingularLocal StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n : ℕ}

/-- The window `X ∩ {P ≥ 0, P ∈ Q}`. -/
def semiWin (SX Q : Finset (MvPolynomial (Fin n) ℝ)) : Set (Fin n → ℝ) :=
  zeroSetF SX ∩ {y | ∀ P ∈ Q, 0 ≤ eval y P}

lemma isClosed_semiWin (SX Q : Finset (MvPolynomial (Fin n) ℝ)) : IsClosed (semiWin SX Q) := by
  have : {y : Fin n → ℝ | ∀ P ∈ Q, 0 ≤ eval y P} = ⋂ P ∈ Q, {y | 0 ≤ eval y P} := by ext y; simp
  rw [semiWin, this]
  exact (isClosed_zeroSetF SX).inter
    (isClosed_biInter fun P _ => isClosed_le continuous_const (MvPolynomial.continuous_eval P))

lemma isBounded_semiWin_of_ball (SX Q : Finset (MvPolynomial (Fin n) ℝ)) (a : Fin n → ℝ) (R : ℝ)
    (h : ballPoly a R ∈ Q) : Bornology.IsBounded (semiWin SX Q) := by
  refine (Metric.isBounded_closedBall (x := a) (r := |R|)).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff (abs_nonneg R)]
  intro i
  have hq := hy.2 _ h
  rw [eval_ballPoly] at hq
  have : (y i - a i) ^ 2 ≤ R ^ 2 := by
    have := Finset.single_le_sum (f := fun i => (y i - a i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  rw [Real.dist_eq]
  exact sq_le_sq.1 this

lemma isCompact_semiWin (SX Q : Finset (MvPolynomial (Fin n) ℝ)) (hbd : Bornology.IsBounded (semiWin SX Q)) :
    IsCompact (semiWin SX Q) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_semiWin SX Q) hbd

/-- **A CAD-compatible marked triangulation of a closed pair in a bounded semialgebraic window.** -/
theorem exists_marked_triangulation_gen (SX SA Q : Finset (MvPolynomial (Fin n) ℝ)) (hXA : SX ⊆ SA)
    (hbd : Bornology.IsBounded (semiWin SX Q)) :
    ∃ (L : OSC) (h : (L.V → ℝ) → (Fin n → ℝ)), ContinuousOn h L.real ∧ InjOn h L.real ∧
      h '' L.real = semiWin SX Q ∧
      (∀ σ ∈ markedFaces L h (zeroSetF SA), ∀ τ ⊆ σ, τ.Nonempty → τ ∈ markedFaces L h (zeroSetF SA)) ∧
      h '' (⋃ σ ∈ markedFaces L h (zeroSetF SA), L.closedSimp σ) = zeroSetF SA ∩ semiWin SX Q := by
  classical
  obtain ⟨𝒞, hcad, -, hcov, -, hsign⟩ := exists_cad n (SA ∪ Q)
  have hKc : IsCompact (semiWin SX Q) := isCompact_semiWin SX Q hbd
  have hKcells : ∀ C ∈ 𝒞, (C ∩ semiWin SX Q).Nonempty → C ⊆ semiWin SX Q := by
    rintro C hC ⟨y₀, hy₀C, hy₀K⟩ y hy
    refine ⟨fun P hP => ?_, fun P hP => ?_⟩
    · have := hsign C hC P (Finset.mem_union_left _ (hXA hP)) y hy y₀ hy₀C
      rw [hy₀K.1 P hP, sign_zero] at this
      exact sign_eq_zero_iff.1 this
    · have := hsign C hC P (Finset.mem_union_right _ hP) y hy y₀ hy₀C
      have hq0 : 0 ≤ eval y₀ P := hy₀K.2 P hP
      rcases hq0.eq_or_lt with h | h
      · rw [← h, sign_zero] at this; exact (sign_eq_zero_iff.1 this).ge
      · rw [sign_pos h] at this; exact (sign_eq_one_iff.1 this).le
  obtain ⟨L, h, hhc, hhi, hhimg, hhcomp⟩ := triangulate n 𝒞 hcad hcov _ hKc hKcells
  have hcell : ∀ C ∈ 𝒞, C ⊆ zeroSetF SA ∨ Disjoint C (zeroSetF SA) := fun C hC =>
    cell_dichotomy fun P hP => hsign C hC P (Finset.mem_union_left _ hP)
  refine ⟨L, h, hhc, hhi, hhimg, fun σ hσ τ hτσ hτ => markedFaces_down (isClosed_zeroSetF SA) hhc hσ hτσ hτ, ?_⟩
  rw [image_markedFaces 𝒞 hcell (isClosed_zeroSetF SA) hhc hhcomp, hhimg]

/-- **The window is a realization carrying a vertex-marked set onto the closed algebraic subset.** -/
theorem exists_marked_model_gen (SX SA Q : Finset (MvPolynomial (Fin n) ℝ)) (hXA : SX ⊆ SA)
    (hbd : Bornology.IsBounded (semiWin SX Q)) :
    ∃ (L : OSC) (Φ : TopCat.of L.real ≃ₜ TopCat.of (semiWin SX Q)) (M : Finset L.V),
      Φ '' markedR L M = {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} := by
  classical
  obtain ⟨L, h, hc', hi, himg, hdown, hB⟩ := exists_marked_triangulation_gen SX SA Q hXA hbd
  set B := markedFaces L h (zeroSetF SA)
  let Φ : TopCat.of L.sd.real ≃ₜ TopCat.of (semiWin SX Q) :=
    (L.sdHomeo.trans (realHomeo L h hc' hi)).trans (Homeomorph.setCongr himg)
  have hΦ : ∀ u : L.sd.real, ((Φ u : (semiWin SX Q)) : Fin n → ℝ) = h (L.beta u.1) := fun u => rfl
  refine ⟨L.sd, Φ, markedVerts L B, ?_⟩
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 := (mem_markedSd_iff L B hdown u.2).1 hu
    show (Φ u).1 ∈ zeroSetF SA
    rw [hΦ]
    have := hB ▸ (Set.mem_image_of_mem h h1)
    exact this.1
  · intro hx
    obtain ⟨u, rfl⟩ := Φ.surjective x
    refine ⟨u, ?_, rfl⟩
    show u.1 ∈ markedSet L.sd (markedVerts L B)
    rw [mem_markedSd_iff L B hdown u.2]
    have hmem : h (L.beta u.1) ∈ h '' (⋃ σ ∈ B, L.closedSimp σ) := by
      rw [hB]
      refine ⟨?_, ?_⟩
      · rw [← hΦ]; exact hx
      · rw [← hΦ]; exact (Φ u).2
    obtain ⟨t, ht, hteq⟩ := hmem
    have htr : t ∈ L.real := by
      obtain ⟨σ, hσ, htσ⟩ := mem_iUnion₂.1 ht
      exact L.closedSimp_subset_real hσ.1 htσ
    rwa [← hi htr (L.beta_mem u.2) hteq]

/-- **Restriction vanishing near `A ∩ K` in a bounded semialgebraic window.** -/
theorem gen_restrict_zero (k : Type) [Field k] (SX SA Q : Finset (MvPolynomial (Fin n) ℝ)) (hXA : SX ⊆ SA)
    (hbd : Bornology.IsBounded (semiWin SX Q)) {m : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (semiWin SX Q))) m)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map
      (inclU {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA})) m c = 0)
    (O : Set (TopCat.of (semiWin SX Q))) (hO : IsOpen O)
    (hAO : {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} ⊆ O) :
    ∃ N : Set (TopCat.of (semiWin SX Q)), IsOpen N ∧
      {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} ⊆ N ∧ N ⊆ O ∧
      ConstCoh.Hmap k (TopCat.toSSet.map (inclU N)) m c = 0 := by
  obtain ⟨L, Φ, Mv, himA⟩ := exists_marked_model_gen SX SA Q hXA hbd
  have hO' : IsOpen (Φ ⁻¹' O) := hO.preimage Φ.continuous
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 hO'
  have hMU : markedSet L Mv ⊆ U := by
    intro t ht
    have h1 : Φ ⟨t, ht.1⟩ ∈ Φ '' markedR L Mv := ⟨⟨t, ht.1⟩, ht, rfl⟩
    rw [himA] at h1
    have hmem : (⟨t, ht.1⟩ : L.real) ∈ Φ ⁻¹' O := hAO h1
    rw [← hUO] at hmem
    exact hmem
  obtain ⟨ε, hε, hε1, hεU⟩ := exists_massNbhd_subset hU hMU
  refine ⟨Φ '' nbhdR L Mv ε, Φ.isOpenMap _ (isOpen_nbhdR ε), ?_, ?_, ?_⟩
  · rw [← himA]; exact Set.image_mono (markedR_subset hε)
  · rintro _ ⟨u, hu, rfl⟩
    show u ∈ Φ ⁻¹' O
    rw [← hUO]
    exact hεU hu
  · apply restrict_zero_homeo k Φ
    refine marked_restrict_zero k hε hε1 m _ ?_
    apply restrict_zero_homeo' k Φ
    rw [himA]
    exact hc

/-- **Retracting open neighbourhoods of `A ∩ K` in a bounded semialgebraic window.** -/
theorem exists_retract_gen (SX SA Q : Finset (MvPolynomial (Fin n) ℝ)) (hXA : SX ⊆ SA)
    (hbd : Bornology.IsBounded (semiWin SX Q)) (O : Set (TopCat.of (semiWin SX Q))) (hO : IsOpen O)
    (hAO : {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} ⊆ O) :
    ∃ N : Set (TopCat.of (semiWin SX Q)), IsOpen N ∧
      {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} ⊆ N ∧ N ⊆ O ∧
      HasRetract {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} N := by
  obtain ⟨L, Φ, Mv, himA⟩ := exists_marked_model_gen SX SA Q hXA hbd
  have hO' : IsOpen (Φ ⁻¹' O) := hO.preimage Φ.continuous
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 hO'
  have hMU : markedSet L Mv ⊆ U := by
    intro t ht
    have h1 : Φ ⟨t, ht.1⟩ ∈ Φ '' markedR L Mv := ⟨⟨t, ht.1⟩, ht, rfl⟩
    rw [himA] at h1
    have hmem : (⟨t, ht.1⟩ : L.real) ∈ Φ ⁻¹' O := hAO h1
    rw [← hUO] at hmem
    exact hmem
  obtain ⟨ε, hε, hε1, hεU⟩ := exists_massNbhd_subset hU hMU
  have hR : HasRetract (markedR L Mv) (nbhdR L Mv ε) :=
    ⟨markedR_subset hε, retrR hε1, retrR_incl hε hε1⟩
  rw [← himA]
  refine ⟨Φ '' nbhdR L Mv ε, Φ.isOpenMap _ (isOpen_nbhdR ε), Set.image_mono (markedR_subset hε), ?_,
    retract_homeo Φ hR⟩
  rintro _ ⟨u, hu, rfl⟩
  show u ∈ Φ ⁻¹' O
  rw [← hUO]
  exact hεU hu

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The complex window `{x | P(ptReal x) ≥ 0, P ∈ Q}`. -/
def affSemiWin (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ)) :
    Set (AffPt A) :=
  {x | ∀ P ∈ Q, 0 ≤ eval (ptReal q x) P}

/-- **The complex window is homeomorphic to the real semialgebraic window.** -/
def affSemiWinHomeo (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (Q : Finset (MvPolynomial (Fin (n + n)) ℝ)) : affSemiWin q Q ≃ₜ semiWin (realSys S) Q :=
  embHomeo ((isEmbedding_ptReal q hq).comp IsEmbedding.subtypeVal) (by
    ext w
    simp only [semiWin, Set.mem_range, Function.comp_apply, Subtype.exists, affSemiWin, Set.mem_ofPred_eq,
      Set.mem_inter_iff, exists_prop]
    rw [← range_ptReal q hq S hS]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩)

lemma affSemiWinHomeo_apply (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (Q : Finset (MvPolynomial (Fin (n + n)) ℝ)) (x : affSemiWin q Q) :
    ((affSemiWinHomeo q hq S hS Q x : semiWin (realSys S) Q) : Fin (n + n) → ℝ) = ptReal q x.1 := rfl

lemma affSemi_image_zero (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (T : Finset A) (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a)
    (Q : Finset (MvPolynomial (Fin (n + n)) ℝ)) :
    (affSemiWinHomeo q hq S hS Q).symm ''
        {y : TopCat.of (semiWin (realSys S) Q) | y.1 ∈ zeroSetF (realSys (S ∪ T.image lift))} =
      {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} := by
  classical
  set Φ := affSemiWinHomeo q hq S hS Q
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show (Φ.symm y).1 ∈ cpxZero T
    rw [ptReal_mem_cpxZero q T lift hlift S hS, ← affSemiWinHomeo_apply q hq S hS, Homeomorph.apply_symm_apply]
    exact hy
  · intro hx
    refine ⟨Φ x, ?_, Φ.symm_apply_apply x⟩
    show ((Φ x : semiWin _ _) : Fin (n + n) → ℝ) ∈ zeroSetF (realSys (S ∪ T.image lift))
    rw [affSemiWinHomeo_apply, ← ptReal_mem_cpxZero q T lift hlift S hS]
    exact hx

/-- **The complex closed pair in a bounded semialgebraic window: restriction vanishing.** -/
theorem affSemi_restrict_zero (k : Type) [Field k] (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q) (T : Finset A)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ))
    (hbd : Bornology.IsBounded (semiWin (realSys S) Q)) {m : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (affSemiWin q Q))) m)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T})) m c = 0)
    (O : Set (TopCat.of (affSemiWin q Q))) (hO : IsOpen O)
    (hAO : {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} ⊆ O) :
    ∃ N : Set (TopCat.of (affSemiWin q Q)), IsOpen N ∧ {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} ⊆ N ∧
      N ⊆ O ∧ ConstCoh.Hmap k (TopCat.toSSet.map (inclU N)) m c = 0 := by
  classical
  let Ψ : TopCat.of (semiWin (realSys S) Q) ≃ₜ TopCat.of (affSemiWin q Q) := (affSemiWinHomeo q hq S hS Q).symm
  have hXA : realSys S ⊆ realSys (S ∪ T.image lift) := realSys_mono Finset.subset_union_left
  have hZ := affSemi_image_zero q hq S hS T lift hlift Q
  have hc' := restrict_zero_homeo' k Ψ _ c (by rw [hZ]; exact hc)
  have hO' : IsOpen (Ψ ⁻¹' O) := hO.preimage Ψ.continuous
  obtain ⟨N, hN, hZN, hNO, hN0⟩ := gen_restrict_zero k (realSys S) _ Q hXA hbd _ hc' (Ψ ⁻¹' O) hO'
    (fun y hy => hAO (hZ ▸ Set.mem_image_of_mem Ψ hy))
  refine ⟨Ψ '' N, Ψ.isOpenMap _ hN, ?_, ?_, restrict_zero_homeo k Ψ N c hN0⟩
  · rw [← hZ]; exact Set.image_mono hZN
  · rintro _ ⟨y, hy, rfl⟩; exact hNO hy

/-- **The complex closed pair in a bounded semialgebraic window: retracting neighbourhoods.** -/
theorem exists_retract_affSemi (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q) (T : Finset A)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ))
    (hbd : Bornology.IsBounded (semiWin (realSys S) Q))
    (O : Set (TopCat.of (affSemiWin q Q))) (hO : IsOpen O)
    (hAO : {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} ⊆ O) :
    ∃ N : Set (TopCat.of (affSemiWin q Q)), IsOpen N ∧ {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} ⊆ N ∧
      N ⊆ O ∧ HasRetract {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} N := by
  classical
  let Ψ : TopCat.of (semiWin (realSys S) Q) ≃ₜ TopCat.of (affSemiWin q Q) := (affSemiWinHomeo q hq S hS Q).symm
  have hXA : realSys S ⊆ realSys (S ∪ T.image lift) := realSys_mono Finset.subset_union_left
  have hZ := affSemi_image_zero q hq S hS T lift hlift Q
  have hO' : IsOpen (Ψ ⁻¹' O) := hO.preimage Ψ.continuous
  obtain ⟨N, hN, hZN, hNO, hR⟩ := exists_retract_gen (realSys S) _ Q hXA hbd (Ψ ⁻¹' O) hO'
    (fun y hy => hAO (hZ ▸ Set.mem_image_of_mem Ψ hy))
  rw [← hZ]
  refine ⟨Ψ '' N, Ψ.isOpenMap _ hN, Set.image_mono hZN, ?_, retract_homeo Ψ hR⟩
  rintro _ ⟨y, hy, rfl⟩; exact hNO hy

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
