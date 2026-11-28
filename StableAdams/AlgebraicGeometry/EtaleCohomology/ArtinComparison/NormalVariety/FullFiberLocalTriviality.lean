module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Topology.Covering.ContractibleFactor
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.LocallyContractibleBase
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.BaseTrivialization
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.FiberCoordinateCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.MovingPointsTrivialization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local triviality of a covering of the complement of a multisection

* **`elemFib_triv_cov`**: let `D ⊆ V × ℂ` be a finite covering multisection of a locally
  contractible base `V` and `π : X → V × ℂ` a covering map over `Dᶜ`. Every `v₀` has an open
  neighbourhood `N` contracting to `v₀`, with a homeomorphism `Θ` from `N × ℂ` onto the part of
  `V × ℂ` over `N`, over the base, under which `D` corresponds to `N × {bᵢ}` for finitely many
  `bᵢ ∈ ℂ`, and a trivialization `Ψ : N × F₀ ≃ₜ π ⁻¹' compOn D N` with
  `π (Ψ y) = Θ (y.1, κ y.2)`, where the reference fibre coordinate `κ : F₀ → ℂ ∖ {bᵢ}` is a covering
  map.
-/

noncomputable section

open unitInterval Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe uX

variable {V : Type*} [TopologicalSpace V] (D : Set (V × ℂ))
variable {X : Type uX} [TopologicalSpace X] (π : X → V × ℂ)

/-- **The base trivialization with the covering property of the reference fibre coordinate.** -/
theorem elemFib_triv_cov (hV : LocContr V) (hcov : IsCoveringMap (fun x : D => x.1.1))
    (hfin : ∀ v : V, ((fun x : D => x.1.1) ⁻¹' {v}).Finite) (hπ : IsCoveringMapOn π Dᶜ) (v₀ : V) :
    ∃ (N : Set V) (_ : IsOpen N) (h₀ : v₀ ∈ N) (c : C(I × N, N)), (∀ w, c (0, w) = ⟨v₀, h₀⟩) ∧
      (∀ w, c (1, w) = w) ∧ ∃ (n : ℕ) (b : Fin n → ℂ) (Θ : N × ℂ ≃ₜ {p : V × ℂ // p.1 ∈ N}),
        (∀ x, (Θ x).1.1 = x.1.1) ∧ (∀ x, (Θ x).1 ∈ D ↔ ∃ i, x.2 = b i) ∧
        ∃ (F₀ : Type uX) (_ : TopologicalSpace F₀) (Ψ : N × F₀ ≃ₜ π ⁻¹' compOn D N) (κ : F₀ → ℂ),
          (∀ y, π (Ψ y) = (Θ (y.1, κ y.2)).1) ∧ ∃ hκ : ∀ f, κ f ∉ Set.range b,
            IsCoveringMap fun f => (⟨κ f, hκ f⟩ : ((Set.range b)ᶜ : Set ℂ)) := by
  obtain ⟨U, hU, u₀, hu₀, W, hW, hu₀W, n, b, Φ, hΦ, hΦD⟩ := full_locally_trivial D hcov hfin v₀
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  have hv₀ : v₀ ∈ U ∩ O := ⟨hu₀ ▸ u₀.2, hu₀ ▸ hu₀W⟩
  obtain ⟨N, hNS, hN, h₀, c, hc0, hc1⟩ := hV v₀ (U ∩ O) ((hU.inter hO).mem_nhds hv₀)
  have hBU : ∀ v ∈ N, v ∈ U := fun v h => (hNS h).1
  have hBW : ∀ v (h : v ∈ N), (⟨v, hBU v h⟩ : U) ∈ Subtype.val ⁻¹' O := fun v h => (hNS h).2
  let Θ := restrictFull Φ hΦ N hBU hBW
  have hΘ : ∀ x, (Θ x).1.1 = x.1.1 := restrictFull_fst Φ hΦ N hBU hBW
  have hΘD : ∀ x, (Θ x).1 ∈ D ↔ ∃ i, x.2 = b i := fun x => hΦD _
  let T := restrictComp D b Θ hΘD
  have hπ' : IsCoveringMapOn π (compOn D N) := hπ.mono fun p hp => hp.2
  have cov : IsCoveringMap (T ∘ (compOn D N).restrictPreimage π) :=
    hπ'.isCoveringMap_restrictPreimage.homeomorph_comp T
  let P := T ∘ (compOn D N).restrictPreimage π
  refine ⟨N, hN, h₀, c, hc0, hc1, n, b, Θ, hΘ, hΘD, Fib0 P ⟨v₀, h₀⟩, inferInstance,
    coverTriv cov ⟨v₀, h₀⟩ c hc0 hc1, fun e => ((P e.1).2 : ℂ), fun y => ?_, ?_⟩
  swap
  · have hne : ∀ f : Fib0 P ⟨v₀, h₀⟩, ((P f.1).2 : ℂ) ∉ Set.range b := fun f ⟨i, hi⟩ => (P f.1).2.2 i hi.symm
    refine ⟨hne, ?_⟩
    let hF : {z : ℂ // ∀ i, z ≠ b i} ≃ₜ ((Set.range b)ᶜ : Set ℂ) :=
      Homeomorph.subtype (Homeomorph.refl ℂ) fun z => by
        simp only [Homeomorph.refl_apply, Set.mem_compl_iff, Set.mem_range, not_exists]
        exact ⟨fun h i hi => h i hi.symm, fun h i hi => h i hi.symm⟩
    exact (isCoveringMap_fib0 cov ⟨v₀, h₀⟩).homeomorph_comp hF
  · have h1 := coverTriv_fst cov ⟨v₀, h₀⟩ c hc0 hc1 y
    have h2 := coverTriv_snd cov ⟨v₀, h₀⟩ c hc0 hc1 y
    have hP : P (coverTriv cov ⟨v₀, h₀⟩ c hc0 hc1 y) = (y.1, (P y.2.1).2) := Prod.ext h1 h2
    have h3 : (compOn D N).restrictPreimage π (coverTriv cov ⟨v₀, h₀⟩ c hc0 hc1 y) = T.symm (y.1, (P y.2.1).2) := by
      rw [← hP]; simp only [P, Function.comp_apply, Homeomorph.symm_apply_apply]
    have h4 := congrArg Subtype.val h3
    rw [restrictComp_symm_val] at h4
    exact h4

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
