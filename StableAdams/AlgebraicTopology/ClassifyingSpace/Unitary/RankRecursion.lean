module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.SphereBundle
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.RationalCohomology
import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.KroneckerDuality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank recursion for `B_sing U(ι)`

For `i₀ ∈ ι` with complement `κ` and `|ι| = c + 1`,
`dim H_N(B_sing U(ι)) = dim H_N(B_sing U(κ)) + dim H_{N - 2|ι|}(B_sing U(ι))`
(the second term only for `N ≥ 2|ι|`).  The upper bound is the spectral-sequence bound
`finrank_BU_le`; the lower bound is multiplication by the Euler class into the kernel of
restriction to `U(κ)`, injective because restriction to the torus is (`buFacts'`).
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ℕ) (hc : Fintype.card ι = c + 1)

include hc in
/-- **The rank recursion.** -/
theorem finrank_BU_succ (N : ℕ) :
    Module.finrank ℚ (ratH (BU ι) N) = Module.finrank ℚ (ratH (BU (Kap i₀)) N) +
      if 2 * c + 1 + 1 ≤ N then Module.finrank ℚ (ratH (BU ι) (N - (2 * c + 1 + 1))) else 0 := by
  have hκ := buFacts' (Kap i₀)
  have hι := buFacts' ι
  have := hκ.fin N
  have hle := (finrank_BU_le i₀ c hc N fun a _ => hι.fin a).2
  refine le_antisymm hle ?_
  split_ifs with hN
  · obtain ⟨r, hr | hr⟩ := Nat.even_or_odd' N
    · -- even degree: the Euler class
      subst hr
      obtain ⟨k', hk'⟩ : ∃ k', r = c + 1 + k' := ⟨r - (c + 1), by omega⟩
      subst hk'
      obtain ⟨ε, hj, hψ⟩ := step_euler i₀ c hc
      haveI := hι.fin (2 * (c + 1 + k'))
      haveI := hι.fin (2 * k')
      haveI := finite_HQ_of (K := BU ι) (2 * (c + 1 + k'))
      haveI := finite_HQ_of (K := BU ι) (2 * k')
      haveI := finite_HQ_of (K := BU (Kap i₀)) (2 * (c + 1 + k'))
      let μ : HQ (BU ι) (2 * k') →ₗ[ℚ] HQ (BU ι) (2 * (c + 1 + k')) :=
        cupQ (BU ι) (2 * (c + 1)) (2 * k') (2 * (c + 1 + k')) (by ring) ε
      have hμker : ∀ z, μ z ∈ LinearMap.ker (HQmap (jMap i₀) (2 * (c + 1 + k'))).hom := fun z => by
        change HQmap (jMap i₀) _ (cupQ (BU ι) _ _ _ _ ε z) = 0
        rw [← cupQ_naturality, show (HQmap (jMap i₀) (2 * (c + 1))) ε = 0 from hj,
          LinearMap.map_zero₂]
      have hinj : Function.Injective (μ.codRestrict _ hμker) := by
        refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
        have hz' : μ z = 0 := congrArg Subtype.val hz
        change cupQ (BU ι) _ _ _ _ ε z = 0 at hz'
        have h2 := congrArg (HQmap (psiMap ι) (2 * (c + 1 + k'))) hz'
        rw [← cupQ_naturality, map_zero] at h2
        have hm := evOf_cupQ' (K := singBar (torusU ι)) (i := c + 1) (j := k') (k := c + 1 + k')
          rfl (by ring) (HQmap (psiMap ι) _ ε) (HQmap (psiMap ι) _ z)
        rw [h2] at hm
        have hm' : evOf (singBar (torusU ι)) (c + 1) (HQmap (psiMap ι) _ ε) *
            evOf (singBar (torusU ι)) k' (HQmap (psiMap ι) _ z) = 0 := hm.trans (map_zero _)
        rcases TU_mul_eq_zero hm' with h1 | h1
        · exact absurd (evOf_injective _ _ (h1.trans (map_zero _).symm)) hψ
        · exact hι.inj k' (show (HQmap (psiMap ι) (2 * k')) z = (HQmap (psiMap ι) (2 * k')) 0
            by rw [map_zero]; exact evOf_injective _ _ (h1.trans (map_zero _).symm))
      have hdimK := LinearMap.finrank_le_finrank_of_injective hinj
      have h1 := LinearMap.finrank_range_add_finrank_ker (HQmap (jMap i₀) (2 * (c + 1 + k'))).hom
      rw [LinearMap.range_eq_top.2 (step_jSurj i₀ c hc hκ _), finrank_top, finrank_HQ_of,
        finrank_HQ_of] at h1
      rw [finrank_HQ_of] at hdimK
      rw [show 2 * (c + 1 + k') - (2 * c + 1 + 1) = 2 * k' by omega]
      change Module.finrank ℚ (HoQ (BU (Kap i₀)) _) + Module.finrank ℚ (HoQ (BU ι) (2 * k')) ≤
        Module.finrank ℚ (HoQ (BU ι) _)
      omega
    · -- odd degree: both sides vanish
      subst hr
      have h0 := (hι.odd (r - (c + 1))).eq_of_src (𝟙 _) 0
      have hz : IsZero (ratH (BU ι) (2 * r + 1 - (2 * c + 1 + 1))) := by
        rw [show 2 * r + 1 - (2 * c + 1 + 1) = 2 * (r - (c + 1)) + 1 by omega]
        exact hι.odd _
      have hs := ModuleCat.subsingleton_of_isZero hz
      have hs2 := ModuleCat.subsingleton_of_isZero (hκ.odd r)
      rw [Module.finrank_zero_of_subsingleton (M := ratH (BU ι) (2 * r + 1 - (2 * c + 1 + 1))),
        Module.finrank_zero_of_subsingleton (M := ratH (BU (Kap i₀)) (2 * r + 1))]
      omega
  · have hm := mono_j i₀ c hc hι.odd hκ.odd N
    have := hι.fin N
    have := LinearMap.finrank_le_finrank_of_injective
      ((ModuleCat.mono_iff_injective _).1 hm)
    omega

end StableAdams.ConnectiveComplexKTheory
