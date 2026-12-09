/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.RootSetCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.BranchGenericallyEtale
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BaseCoordinateChangeCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.Resultant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base separation of branch points without Noether position

Let `G : ℂ[x₀, y] → A` be finite and `H ∈ ℂ[x₀, y]` squarefree, with `lc_{x₀}(H) · discX H ≠ 0` but not
necessarily monic in `x₀`. This file proves the base-separation hypothesis `hsepA` of the Serre criterion
`serre_red`, without Noether position:

* **`exists_sepA_nonNP`**: there is `δ ≠ 0` in `ℂ[y]` such that near every point `x` of `V(G H)` with
  `δ(σ x) ≠ 0`, points of `V(G H)` are determined by their base coordinate.

The proof uses:
* `branch_locInj_generic`: a `g` off every minimal prime of `(H)`, near whose non-zeros the points of
  `V(G H)` are determined by their full coordinates `(x₀, y)`;
* `resultant_ne_zero_of_avoid`, `eval_ne_zero_of_resultant`: `Res_{x₀}(H, g) ≠ 0`, and off its zeros `g ≠ 0` on `V(H)`;
* `hyperD_disc_data`: over `{lc · discX ≠ 0}` the roots of `H` form a covering of the base, so near a root the `x₀`-coordinate
  is determined by the base coordinate.

Then `δ = lc_{x₀}(H) · discX H · Res_{x₀}(H, g)`. `x₀` and the base map are those of the family.
-/

noncomputable section

open Topology Polynomial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Base separation of branch points for a squarefree hypersurface with nonzero leading coefficient and
discriminant in `x₀`, without Noether position.** -/
theorem exists_sepA_nonNP (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* A).Finite) {H : MvPolynomial (Fin (m' + 1)) ℂ}
    (hH0 : H ≠ 0) (hsq : Squarefree H) (hld : lcX H * discX H ≠ 0) :
    ∃ δ : MvPolynomial (Fin m') ℂ, δ ≠ 0 ∧
      (∀ z, MvPolynomial.eval z δ ≠ 0 → MvPolynomial.eval z (lcX H * discX H) ≠ 0) ∧
      ∀ x : AffPt A, x (G H) = 0 →
        MvPolynomial.eval (fun i : Fin m' => coordMap G x i.succ) δ ≠ 0 →
        ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ y' ∈ W, y (G H) = 0 → y' (G H) = 0 →
          (fun i : Fin m' => coordMap G y i.succ) = (fun i : Fin m' => coordMap G y' i.succ) → y = y' := by
  obtain ⟨g, hgP, hloc⟩ := branch_locInj_generic G hG hsq
  set Rs := resultant (MvPolynomial.finSuccEquiv ℂ m' H) (MvPolynomial.finSuccEquiv ℂ m' g)
  have hRs : Rs ≠ 0 := resultant_ne_zero_of_avoid hH0 hsq hgP
  refine ⟨lcX H * discX H * Rs, mul_ne_zero hld hRs, fun z hz => ?_, fun x hx hxδ => ?_⟩
  · rw [map_mul] at hz
    exact left_ne_zero_of_mul hz
  -- notation
  set b : AffPt A → (Fin m' → ℂ) := fun y i => coordMap G y i.succ with hb
  set t : AffPt A → ℂ := fun y => coordMap G y 0 with ht
  have hbc : Continuous b := continuous_pi fun i => (_root_.continuous_apply i.succ).comp continuous_coordMap
  have htc : Continuous t := (_root_.continuous_apply 0).comp continuous_coordMap
  have hcons : ∀ y : AffPt A, coordMap G y = Fin.cons (t y) (b y) := fun y => (Fin.cons_self_tail _).symm
  have hHval : ∀ y : AffPt A, MvPolynomial.eval (Fin.cons (t y) (b y) : Fin (m' + 1) → ℂ) H = y (G H) :=
    fun y => by rw [← hcons, eval_coordMap]
  have hxδ' : MvPolynomial.eval (b x) (lcX H) * MvPolynomial.eval (b x) (discX H) *
      MvPolynomial.eval (b x) Rs ≠ 0 := by simpa only [map_mul] using hxδ
  -- full-coordinate separation near `x`
  have hgx : MvPolynomial.eval (coordMap G x) g ≠ 0 := by
    rw [hcons]
    exact eval_ne_zero_of_resultant H g (b x) (left_ne_zero_of_mul (left_ne_zero_of_mul hxδ'))
      (right_ne_zero_of_mul hxδ') (t x) (by rw [hHval]; exact hx)
  obtain ⟨W₁, hW₁, hinj₁⟩ := hloc x hx hgx
  -- the root covering over `O = {lc · disc ≠ 0}`
  set O : Set (Fin m' → ℂ) := {z | MvPolynomial.eval z (lcX H * discX H) ≠ 0} with hO
  obtain ⟨hOo, hcovR, -⟩ := hyperD_disc_data H
  have hbxO : b x ∈ O := by
    change MvPolynomial.eval (b x) (lcX H * discX H) ≠ 0
    rw [map_mul]
    exact left_ne_zero_of_mul hxδ'
  let q₀ : restrictBase (hyperD H) O := ⟨(⟨b x, hbxO⟩, t x), by
    change MvPolynomial.eval (Fin.cons (t x) (b x) : Fin (m' + 1) → ℂ) H = 0
    rw [hHval]; exact hx⟩
  obtain ⟨U, hU, hUemb⟩ := (isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hcovR.isLocalHomeomorph) q₀
  have hUinj : Set.InjOn (fun q : restrictBase (hyperD H) O => q.1.1) U := fun a ha c hc hac =>
    congrArg Subtype.val (hUemb.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨c, hc⟩) hac)
  -- pull `U` back to `(Fin m' → ℂ) × ℂ`
  let ι : restrictBase (hyperD H) O → (Fin m' → ℂ) × ℂ := fun q => (q.1.1.1, q.1.2)
  have hι : Topology.IsInducing ι :=
    (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).comp Topology.IsInducing.subtypeVal
  have hU' : U ∈ Filter.comap ι (𝓝 (ι q₀)) := by rw [← hι.nhds_eq_comap]; exact hU
  obtain ⟨U', hU'n, hU'U⟩ := hU'
  have hφc : Continuous fun y : AffPt A => (b y, t y) := hbc.prodMk htc
  have hU'x : (fun y : AffPt A => (b y, t y)) ⁻¹' U' ∈ 𝓝 x := hφc.continuousAt.preimage_mem_nhds hU'n
  have hOx : b ⁻¹' O ∈ 𝓝 x := hbc.continuousAt.preimage_mem_nhds (hOo.mem_nhds hbxO)
  refine ⟨W₁ ∩ ((fun y : AffPt A => (b y, t y)) ⁻¹' U' ∩ b ⁻¹' O),
    Filter.inter_mem hW₁ (Filter.inter_mem hU'x hOx), fun y hy y' hy' hy0 hy0' hyy => ?_⟩
  -- the two points have the same `x₀`-coordinate
  let qy : restrictBase (hyperD H) O := ⟨(⟨b y, hy.2.2⟩, t y), by
    change MvPolynomial.eval (Fin.cons (t y) (b y) : Fin (m' + 1) → ℂ) H = 0
    rw [hHval]; exact hy0⟩
  let qy' : restrictBase (hyperD H) O := ⟨(⟨b y', hy'.2.2⟩, t y'), by
    change MvPolynomial.eval (Fin.cons (t y') (b y') : Fin (m' + 1) → ℂ) H = 0
    rw [hHval]; exact hy0'⟩
  have hqy : qy ∈ U := hU'U hy.2.1
  have hqy' : qy' ∈ U := hU'U hy'.2.1
  have hq : qy = qy' := hUinj hqy hqy' (Subtype.ext (by exact hyy))
  have htt : t y = t y' := congrArg (fun q : restrictBase (hyperD H) O => q.1.2) hq
  refine hinj₁ y hy.1 y' hy'.1 hy0 hy0' ?_
  rw [hcons y, hcons y', htt]
  exact congrArg _ hyy

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
