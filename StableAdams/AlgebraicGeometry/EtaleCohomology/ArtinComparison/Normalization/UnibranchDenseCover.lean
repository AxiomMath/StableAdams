module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.UnibranchDense
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.SerreFibration
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.FiniteInjective
import StableAdams.Topology.Homotopy.SerreFibration.LocalProductTrivialization
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.ElementaryFibration
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.ElementaryFibration
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.QuotientLocalTriviality
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local triviality and the Serre property over a unibranch-dense cover

Let `A` be a finite-type `ℂ`-algebra (not necessarily a domain), `G : ℂ[x₀, …, x_m] → A` finite, and
`φ : A → B` a finite injective map to a finite-type `B` with `UnibranchDense B`, such that the
projection of `φ ∘ G` is a covering off `{H = 0}`, `φ (G H)` is a nonzerodivisor, and `φ` identifies
points only over `{H = 0}`. Assume that over an open `O ⊆ ℂᵐ` the hypersurface is a finite covering
multisection and the branch points of `A` are locally separated by the base.

* **`fib_triv_red`**: the base projection of the points of `A` over `O` is locally trivial with full
  fibres;
* **`serre_red`**: the full projection `fullProj G O` is a Serre fibration.
-/

noncomputable section

open Set Topology CategoryTheory AlgebraicGeometry StableAdams.EtaleHomotopyType MvPolynomial StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {m : ℕ}
  (O : Set (Fin m → ℂ))

set_option maxHeartbeats 3200000 in
/-- **Local triviality with full fibres for a variety with a unibranch-dense finite birational cover.** -/
theorem fib_triv_red [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (hB : UnibranchDense B) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (φ : A →ₐ[ℂ] B) (hφ : Function.Injective φ)
    (hφf : (φ : A →+* B).Finite) {H : MvPolynomial (Fin (m + 1)) ℂ}
    (hcovB : IsCoveringMapOn (coordMap (φ.comp G)) {z | MvPolynomial.eval z H ≠ 0}) (hGHB : φ (G H) ∈ nonZeroDivisors B)
    (hidB : ∀ x x' : AffPt B, comap φ x = comap φ x' →
      MvPolynomial.eval (coordMap (φ.comp G) x) H ≠ 0 → x = x')
    (hO : IsOpen O) (hD : IsCoveringMap (fun x : restrictBase (hyperD H) O => x.1.1))
    (hDfin : ∀ o, ((fun x : restrictBase (hyperD H) O => x.1.1) ⁻¹' {o}).Finite)
    (hsepA : ∀ x : AffPt A, x (G H) = 0 → (fun i : Fin m => coordMap G x i.succ) ∈ O →
      ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ y' ∈ W, y (G H) = 0 → y' (G H) = 0 →
        (fun i : Fin m => coordMap G y i.succ) = (fun i : Fin m => coordMap G y' i.succ) → y = y')
    (o₀ : O) :
    ∃ (N : Set O) (_ : IsOpen N) (_ : o₀ ∈ N) (Y : Type) (_ : TopologicalSpace Y)
      (e : {x : fibX G O // (fibπ G O x).1 ∈ N} ≃ₜ N × Y), ∀ x, ((e x).1 : O) = (fibπ G O x.1).1 := by
  have : T2Space (AffPt A) := AffPt.isEmbedding_eval.t2Space
  have : T2Space (AffPt B) := AffPt.isEmbedding_eval.t2Space
  have : RegularSpace (AffPt B) := AffPt.isEmbedding_eval.isInducing.regularSpace
  have : LocallyConnectedSpace O := hO.locallyConnectedSpace
  have hGB : ((φ.comp G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B) : MvPolynomial (Fin (m + 1)) ℂ →+* B).Finite :=
    RingHom.Finite.comp hφf hG
  let ρ : fibX (φ.comp G) O → fibX G O := fun x => ⟨comap φ x.1, x.2⟩
  have hρc : Continuous ρ := ((continuous_comap φ).comp continuous_subtype_val).subtype_mk _
  have hρcl : IsClosedMap ρ := (isClosedMap_comap φ hφf).restrictPreimage (fibX G O)
  have hρs : Function.Surjective ρ := fun y => by
    obtain ⟨x, hx⟩ := comap_surjective φ hφ hφf.to_isIntegral y.1
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    show splitProj G (comap φ x) ∈ {p : (Fin m → ℂ) × ℂ | p.1 ∈ O}
    rw [hx]; exact y.2
  have hρf : ∀ y, (ρ ⁻¹' {y}).Finite := fun y =>
    ((finite_fibre_coordMap hGB (coordMap G y.1)).preimage Subtype.val_injective.injOn).subset
      fun x hx => by
        show coordMap (φ.comp G) x.1 = coordMap G y.1
        rw [← show ρ x = y from hx]; rfl
  refine quotient_local_triv (restrictBase (hyperD H) O) (fibπ (φ.comp G) O) (continuous_fibπ _ O)
    (isClosedMap_fibπ _ O hGB) (finite_fibre_fibπ' _ O hGB) (locContr_of_isOpen hO) (lpc_of_isOpen hO) hD
    hDfin (isCoveringMapOn_fibπ O hcovB) (dense_fibπ_ne_of O hB (φ.comp G) hGHB hO)
    (unibranch_fibπ_of O hB (φ.comp G) hGHB hO) ρ hρc hρcl hρs hρf (fibπ G O) (continuous_fibπ G O)
    (fun x => rfl) (isClosed_restrictBase_hyperD O H) ?_ ?_ o₀
  · intro x x' hxx hx
    have hne : x.1 ((φ.comp G) H) ≠ 0 := fun h0 => hx ((fibπ_mem_hyper_iff _ O H x).2 h0)
    refine Subtype.ext (hidB x.1 x'.1 (congrArg Subtype.val hxx) ?_)
    rwa [← apply_q_eq_eval]
  · intro x hx
    have hx0 : x.1 (G H) = 0 := (fibπ_mem_hyper_iff G O H x).1 hx
    obtain ⟨W, hW, hWs⟩ := hsepA x.1 hx0 x.2
    refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_⟩
    intro y hy y' hy' hyD hyD' hyy
    refine Subtype.ext (hWs _ hy _ hy' ((fibπ_mem_hyper_iff G O H y).1 hyD)
      ((fibπ_mem_hyper_iff G O H y').1 hyD') ?_)
    have h1 : ((fibπ G O y).1 : Fin m → ℂ) = (fibπ G O y').1 := congrArg Subtype.val hyy
    have e1 := congrArg Prod.fst (fibπ_apply G O y)
    have e2 := congrArg Prod.fst (fibπ_apply G O y')
    simp only at e1 e2
    rw [e1, e2] at h1
    exact h1

/-- **The full projection of a variety with a unibranch-dense finite birational cover is a Serre fibration.** -/
theorem serre_red {m : ℕ} (O : Set (Fin m → ℂ))
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] (hB : UnibranchDense B) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (φ : A →ₐ[ℂ] B) (hφ : Function.Injective φ)
    (hφf : (φ : A →+* B).Finite) {H : MvPolynomial (Fin (m + 1)) ℂ}
    (hcovB : IsCoveringMapOn (coordMap (φ.comp G)) {z | MvPolynomial.eval z H ≠ 0}) (hGHB : φ (G H) ∈ nonZeroDivisors B)
    (hidB : ∀ x x' : AffPt B, comap φ x = comap φ x' →
      MvPolynomial.eval (coordMap (φ.comp G) x) H ≠ 0 → x = x')
    (hO : IsOpen O) (hD : IsCoveringMap (fun x : restrictBase (hyperD H) O => x.1.1))
    (hDfin : ∀ o, ((fun x : restrictBase (hyperD H) O => x.1.1) ⁻¹' {o}).Finite)
    (hsepA : ∀ x : AffPt A, x (G H) = 0 → (fun i : Fin m => coordMap G x i.succ) ∈ O →
      ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ y' ∈ W, y (G H) = 0 → y' (G H) = 0 →
        (fun i : Fin m => coordMap G y i.succ) = (fun i : Fin m => coordMap G y' i.succ) → y = y') :
    IsSerreFibration (fullProj G O) := by
  refine serre_of_PT.{0, 0, 0} fun o₀ => ?_
  obtain ⟨N, hN, h₀, Y, _, e, he⟩ := fib_triv_red O hB G hG φ hφ hφf hcovB hGHB hidB hO hD hDfin hsepA o₀
  refine ⟨⟨N, hN, Y, inferInstance, e.symm, fun y => ?_⟩, h₀⟩
  have := he (e.symm y)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
