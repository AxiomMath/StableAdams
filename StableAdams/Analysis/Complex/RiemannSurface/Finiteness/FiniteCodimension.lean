module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.SchwartzFiniteness

@[expose] public section

/-!
# The functional-analytic core of the finiteness theorem

* **`cofg_range_of_compact_add_surj`**: let `E₁, E₂, F` be complex Hilbert spaces, `r : E₁ →L F` compact
  and `d : E₂ →L F`, such that every `y : F` is `r a + d b`. Then `range d` has finite codimension.
  Proof: apply Schwartz (`cofg_range_sub_compact`) to `φ (a, b) = r a + d b` and `ψ (a, b) = r a` on
  the Hilbert sum `WithLp 2 (E₁ × E₂)`; then `φ - ψ = d ∘ snd`.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Compact plus surjective**: the second summand has range of finite codimension. -/
theorem cofg_range_of_compact_add_surj (r : E₁ →L[ℂ] F) (d : E₂ →L[ℂ] F) (hr : IsCompactOperator r)
    (hsurj : ∀ y, ∃ a b, r a + d b = y) : (LinearMap.range d.toLinearMap).CoFG := by
  let P := WithLp 2 (E₁ × E₂)
  let fstL : P →L[ℂ] E₁ := (ContinuousLinearMap.fst ℂ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).toContinuousLinearMap
  let sndL : P →L[ℂ] E₂ := (ContinuousLinearMap.snd ℂ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).toContinuousLinearMap
  let φ : P →L[ℂ] F := r.comp fstL + d.comp sndL
  let ψ : P →L[ℂ] F := r.comp fstL
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, b, hab⟩ := hsurj y
    exact ⟨WithLp.toLp 2 (a, b), hab⟩
  have hψ : IsCompactOperator ψ := hr.comp_clm fstL
  have h := cofg_range_sub_compact φ ψ hφ hψ
  have heq : φ - ψ = d.comp sndL := by simp [φ, ψ]
  rw [heq] at h
  refine h.of_le ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨sndL p, rfl⟩

variable {H₁ H₂ K : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Compact plus surjective, between closed subspaces**: let `Z₁ ⊆ H₁`, `G ⊆ H₂`, `Z ⊆ K` be closed
subspaces, `r : H₁ →L K` compact with `r Z₁ ⊆ Z`, `d : H₂ →L K` with `d G ⊆ Z`, such that every
`y ∈ Z` is `r a + d b` with `a ∈ Z₁`, `b ∈ G`. Then there are finitely many `s m ∈ Z` such that every
`y ∈ Z` is a linear combination of them plus `d b` for some `b ∈ G`. -/
theorem exists_fin_span_of_compact_add_surj (r : H₁ →L[ℂ] K) (d : H₂ →L[ℂ] K)
    (Z₁ : Submodule ℂ H₁) (G : Submodule ℂ H₂) (Z : Submodule ℂ K) (hZ₁ : IsClosed (Z₁ : Set H₁))
    (hG : IsClosed (G : Set H₂)) (hZ : IsClosed (Z : Set K)) (hr : IsCompactOperator r)
    (hrZ : ∀ a ∈ Z₁, r a ∈ Z) (hdZ : ∀ b ∈ G, d b ∈ Z)
    (hsurj : ∀ y ∈ Z, ∃ a ∈ Z₁, ∃ b ∈ G, r a + d b = y) :
    ∃ (n : ℕ) (s : Fin n → K), (∀ m, s m ∈ Z) ∧
      ∀ y ∈ Z, ∃ t : Fin n → ℂ, ∃ b ∈ G, y = ∑ m, t m • s m + d b := by
  haveI : CompleteSpace Z₁ := hZ₁.completeSpace_coe
  haveI : CompleteSpace G := hG.completeSpace_coe
  haveI : CompleteSpace Z := hZ.completeSpace_coe
  let r' : Z₁ →L[ℂ] Z := (r.comp Z₁.subtypeL).codRestrict Z fun a => hrZ a a.2
  let d' : G →L[ℂ] Z := (d.comp G.subtypeL).codRestrict Z fun b => hdZ b b.2
  have hr' : IsCompactOperator r' := (hr.comp_clm Z₁.subtypeL).codRestrict _ hZ
  have hfin := cofg_range_of_compact_add_surj r' d' hr' fun y => by
    obtain ⟨a, ha, b, hb, hab⟩ := hsurj y y.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℂ) (M := Z ⧸ LinearMap.range d'.toLinearMap)
  choose b' hb' using fun m => Submodule.Quotient.mk_surjective _ (s m)
  refine ⟨n, fun m => (b' m : K), fun m => (b' m).2, fun y hy => ?_⟩
  have hspan : Submodule.Quotient.mk (p := LinearMap.range d'.toLinearMap) (⟨y, hy⟩ : Z) ∈
      Submodule.span ℂ (Set.range s) := by rw [hs]; trivial
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
  have hdiff : (⟨y, hy⟩ : Z) - ∑ m, t m • b' m ∈ LinearMap.range d'.toLinearMap := by
    have hq : Submodule.Quotient.mk (p := LinearMap.range d'.toLinearMap) (∑ m, t m • b' m) =
        ∑ m, t m • s m := by
      rw [← Submodule.mkQ_apply, map_sum]
      simp [hb']
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, ← ht, hq, sub_self]
  obtain ⟨g, hg⟩ := hdiff
  refine ⟨t, g, g.2, ?_⟩
  have h1 : ((d' g : Z) : K) = y - ∑ m, t m • (b' m : K) := by
    have := congrArg (fun z : Z => (z : K)) hg
    simpa using this
  have h2 : ((d' g : Z) : K) = d g := rfl
  rw [← h2, h1]
  abel

end Artin

end StableAdams.EtaleHomotopyType
