/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ClopenIdempotent
import StableAdams.RingTheory.Henselian.IdempotentLiftQuotient
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite families of clopen sets extend étale-locally, and locally constant functions with them

* **`exists_etale_idem_family`**: a finite family of clopen sets of `AffPt(B ⧸ I)` is cut out simultaneously, on the
  points of `A' ⊗_A B` vanishing on `I`, by idempotents of `A' ⊗_A B` for one étale `A → A'` around any prime
  (`exists_stage_idem_lift` applied to the product algebra `ι → B` and `Ideal.pi`, then projected).
* `idemFun`, **`continuous_idemFun`**: for idempotents `e : G → D` of a `ℂ`-algebra and a discrete finite group `G`,
  `χ ↦ ∑_c [χ (e c) = 1] c` is continuous on `AffPt D`.
* **`exists_etale_extend`**: a locally constant `G`-valued function on `AffPt(B ⧸ I)` (`G` finite) extends,
  after an étale `A → A'` around any prime, to `χ ↦ ∑_c [χ (η c) = 1] c` on the points of `A' ⊗_A B`.
-/

noncomputable section

open TensorProduct StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StrictHenselization

/-- **Finite families of clopen sets extend étale-locally by idempotents.** -/
theorem exists_etale_idem_family (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
    (I : Ideal B) {ι : Type} [Fintype ι] (V : ι → Set (AffPt (B ⧸ I))) (hV : ∀ i, IsClopen (V i))
    (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (Q : Ideal A') (_ : Q.IsPrime),
      Q.comap (algebraMap A A') = 𝔭 ∧ ∃ η : ι → A' ⊗[A] B, (∀ i, IsIdempotentElem (η i)) ∧
        ∀ (χ : A' ⊗[A] B →+* ℂ), (∀ x ∈ I, χ (1 ⊗ₜ x) = 0) →
          ∀ ψ : AffPt (B ⧸ I), (∀ b, ψ (Ideal.Quotient.mk I b) = χ (1 ⊗ₜ b)) →
            ∀ i, (ψ ∈ V i ↔ χ (η i) = 1) := by
  classical
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have : Algebra.FiniteType ℂ (B ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hε := fun i => exists_idem_of_isClopen (V i) (hV i)
  choose ε hεi hVε using hε
  choose c hc using fun i => Ideal.Quotient.mk_surjective (ε i)
  let I' : Ideal (ι → B) := Ideal.pi fun _ => I
  have hc' : c * c - c ∈ I' := by
    rw [Ideal.mem_pi]
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I (c i * c i - c i) = 0
    rw [map_sub, map_mul, hc i, (hεi i).eq, sub_self]
  let Ω := AlgebraicClosure 𝔭.ResidueField
  obtain ⟨N, η', hη', hη'c⟩ := exists_stage_idem_lift A Ω (ι → B) I' c hc'
  let π : ι → (N.P.Ring ⊗[A] (ι → B) →ₐ[A] N.P.Ring ⊗[A] B) := fun i =>
    Algebra.TensorProduct.map (AlgHom.id A N.P.Ring) (Pi.evalAlgHom A (fun _ => B) i)
  have hπ1 : ∀ i (b : ι → B), π i (1 ⊗ₜ b) = 1 ⊗ₜ b i := fun i b => by
    simp [π, Algebra.TensorProduct.map_tmul]
  have hcomp : ∀ i, ((π i).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := ι → B)).toRingHom) =
      (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom.comp
        (Pi.evalRingHom (fun _ => B) i) := fun i =>
    RingHom.ext fun b => hπ1 i b
  have hmem : ∀ i, π i η' - 1 ⊗ₜ c i ∈
      I.map (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)) := fun i => by
    have h1 : π i η' - 1 ⊗ₜ c i = (π i).toRingHom (η' - Algebra.TensorProduct.includeRight (R := A)
        (A := N.P.Ring) c) := by
      rw [map_sub]
      change _ = π i η' - π i (1 ⊗ₜ c)
      rw [hπ1]
    rw [h1]
    have h2 : (I'.map (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := ι → B)).toRingHom).map
        (π i).toRingHom ≤ I.map (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)).toRingHom := by
      rw [Ideal.map_map, hcomp, ← Ideal.map_map]
      refine Ideal.map_mono (Ideal.map_le_of_le_comap fun x hx => ?_)
      exact hx i
    exact h2 (Ideal.mem_map_of_mem _ hη'c)
  refine ⟨N.P.Ring, inferInstance, inferInstance, inferInstance, RingHom.ker N.φ.toRingHom,
    RingHom.ker_isPrime _, ?_, fun i => π i η', fun i => hη'.map (π i), fun χ hχ ψ hψ i => ?_⟩
  · rw [RingHom.comap_ker]
    change RingHom.ker ((N.φ : N.P.Ring →+* Ω).comp (algebraMap A N.P.Ring)) = 𝔭
    rw [AlgHom.comp_algebraMap, IsScalarTower.algebraMap_eq A 𝔭.ResidueField Ω,
      RingHom.ker_comp_of_injective _ (algebraMap 𝔭.ResidueField Ω).injective, Ideal.ker_algebraMap_residueField]
  · have hle : I.map (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)) ≤ RingHom.ker χ :=
      Ideal.map_le_of_le_comap fun x hx => hχ x hx
    have h1 : χ (π i η') = χ (1 ⊗ₜ c i) := by
      have := hle (hmem i)
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
      exact this
    rw [hVε i, h1, ← hψ, hc i]

section fn

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [TopologicalSpace G] [DiscreteTopology G]
  {D : Type} [CommRing D] [Algebra ℂ D]

/-- `χ ↦ ∑_c [χ (e c) = 1] c`. -/
def idemFun (e : G → D) (χ : AffPt D) : G := ∑ c, if χ (e c) = 1 then c else 0

omit [DecidableEq G] [DiscreteTopology G] in
/-- **`idemFun` is continuous** for idempotents `e`. -/
theorem continuous_idemFun [IsTopologicalAddGroup G] (e : G → D) (he : ∀ c, IsIdempotentElem (e c)) :
    Continuous (idemFun G e) := by
  refine continuous_finsetSum _ fun c _ => ?_
  refine IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_exists_open]
  intro χ
  have hval : ∀ χ' : AffPt D, χ' (e c) = 0 ∨ χ' (e c) = 1 := fun χ' => by
    have h := (he c).map (χ' : D →+* ℂ)
    have h' : χ' (e c) * (χ' (e c) - 1) = 0 := by
      rw [mul_sub, mul_one]
      exact sub_eq_zero.2 h.eq
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  rcases hval χ with h0 | h1
  · refine ⟨{χ' | χ' (e c) ≠ 1}, isOpen_ne_fun (AffPt.continuous_apply (e c)) continuous_const,
      by simp [h0], fun χ' hχ' => ?_⟩
    have : χ (e c) ≠ 1 := by rw [h0]; exact zero_ne_one
    simp only [Set.mem_ofPred_eq] at hχ'
    simp [hχ', this]
  · refine ⟨{χ' | χ' (e c) ≠ 0}, isOpen_ne_fun (AffPt.continuous_apply (e c)) continuous_const,
      by simp [h1], fun χ' hχ' => ?_⟩
    simp only [Set.mem_ofPred_eq] at hχ'
    have : χ' (e c) = 1 := (hval χ').resolve_left hχ'
    simp [this, h1]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- `idemFun` evaluates to the value `c` with `χ (e c) = 1`, when there is exactly one. -/
lemma idemFun_eq (e : G → D) (χ : AffPt D) (g : G) (hg : ∀ c, χ (e c) = 1 ↔ c = g) :
    idemFun G e χ = g := by
  unfold idemFun
  simp only [hg]
  rw [Finset.sum_ite_eq' Finset.univ g (fun c => c)]
  simp

end fn

/-- **Locally constant functions on a closed part extend étale-locally.** -/
theorem exists_etale_extend (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
    (I : Ideal B) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : AffPt (B ⧸ I) → G) (hφ : Continuous φ) (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (Q : Ideal A') (_ : Q.IsPrime),
      Q.comap (algebraMap A A') = 𝔭 ∧ ∃ η : G → A' ⊗[A] B, (∀ c, IsIdempotentElem (η c)) ∧
        ∀ (χ : A' ⊗[A] B →+* ℂ), (∀ x ∈ I, χ (1 ⊗ₜ x) = 0) →
          ∀ ψ : AffPt (B ⧸ I), (∀ b, ψ (Ideal.Quotient.mk I b) = χ (1 ⊗ₜ b)) →
            ∀ c, (χ (η c) = 1 ↔ c = φ ψ) := by
  obtain ⟨A', i1, i2, i3, Q, hQ, hQc, η, hη, hV⟩ := exists_etale_idem_family A B I (fun c => φ ⁻¹' {c})
    (fun c => (isClopen_discrete {c}).preimage hφ) 𝔭
  refine ⟨A', i1, i2, i3, Q, hQ, hQc, η, hη, fun χ hχ ψ hψ c => ?_⟩
  rw [← hV χ hχ ψ hψ c]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
