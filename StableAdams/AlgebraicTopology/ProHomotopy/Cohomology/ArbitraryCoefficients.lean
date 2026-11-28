module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classwise pro-cohomology with arbitrary coefficients

For a field `k`, cohomology with coefficients in a `k`-vector space `M` is `Hom_k(H_n(-; k), M)`.
The classwise conditions

* `HProCohSurjAll α n`: every `c : H_n(F j) → M` factors, after refinement, through `H_n(α)`;
* `HProCohInjAll α n`: every `d : H_n(G j) → M` killed by `H_n(α_j)` dies after refinement;

quantified over all coefficient spaces `M`, give the uniform pro-homology conditions **without any
finite-dimensionality**: take `M = H_n(F j)` with `c = id`, respectively `M = H_n(G j) / im H_n(α_j)`
with `d` the quotient map (`hProKerZero_of_all`, `hProCokerZero_of_all`).

With `M = k` these are the cohomological conditions of `ConstCoh` (`ArtinComparisonHyp` is that
case for `ρ`). The finite-dimensionality used in `hProKerZero_of_proCohSurj` to pass from `M = k`
to the uniform statement is not available for rigid hypercovers, whose levels have infinitely many
components in general.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry
 StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

section coeff

variable {k : Type u} [Field k] {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)
  (n : ℕ)

/-- **Classwise pro-surjectivity in cohomology with arbitrary coefficients.** -/
def HProCohSurjAll : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module k M] (j : J) (c : HH k (F.obj j) n →ₗ[k] M),
    ∃ (j' : J) (f : j' ⟶ j) (d : HH k (G.obj j') n →ₗ[k] M),
      d ∘ₗ HHmap k (α.app j') n = c ∘ₗ HHmap k (F.map f) n

/-- **Classwise pro-injectivity in cohomology with arbitrary coefficients.** -/
def HProCohInjAll : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module k M] (j : J) (d : HH k (G.obj j) n →ₗ[k] M),
    d ∘ₗ HHmap k (α.app j) n = 0 → ∃ (j' : J) (f : j' ⟶ j), d ∘ₗ HHmap k (G.map f) n = 0

/-- **Uniform pro-vanishing of the homology kernel, with no finiteness.** -/
theorem hProKerZero_of_all (h : HProCohSurjAll (k := k) α n) : HProKerZero (k := k) α n := by
  intro j
  obtain ⟨j', f, d, hd⟩ := h (HH k (F.obj j) n) j LinearMap.id
  refine ⟨j', f, fun c hc => ?_⟩
  have := LinearMap.congr_fun hd c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, map_zero, LinearMap.id_apply] at this
  exact this.symm

/-- **Uniform pro-vanishing of the homology cokernel, with no finiteness.** -/
theorem hProCokerZero_of_all (h : HProCohInjAll (k := k) α n) : HProCokerZero (k := k) α n := by
  intro j
  let W := LinearMap.range (HHmap k (α.app j) n)
  have hq : W.mkQ ∘ₗ HHmap k (α.app j) n = 0 := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨c, rfl⟩
  obtain ⟨j', f, hf⟩ := h (HH k (G.obj j) n ⧸ W) j W.mkQ hq
  refine ⟨j', f, fun d => ?_⟩
  have := LinearMap.congr_fun hf d
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc⟩

end coeff

end HolimTot

end StableAdams.EtaleHomotopyType
