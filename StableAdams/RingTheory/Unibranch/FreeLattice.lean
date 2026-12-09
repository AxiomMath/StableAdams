module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.UniqueFactorizationDomain.AtPrimeDiscreteValuationRing

@[expose] public section

/-!
# Free lattices adapted to a prime

`exists_free_lattice`: let `M` be a finite torsion-free module over a UFD `A` and `f` a prime. Then
there are linearly independent `b₁, …, bₘ ∈ M` and `σ₀ ∉ (f)` with `σ₀ M ⊆ ⊕ A bⱼ`. Over the DVR
`A_(f)`, `M_(f)` is free; lift a basis and clear denominators on a finite generating set.
-/

noncomputable section

open Submodule

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A M : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.IsTorsionFree A M]

/-- **A free lattice adapted to a prime.** -/
theorem exists_free_lattice {f : A} (hf : Prime f) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → M) (σ₀ : A), ¬ f ∣ σ₀ ∧ LinearIndependent A b ∧
      ∀ y : M, σ₀ • y ∈ span A (Set.range b) := by
  classical
  haveI hP : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  set S := (Ideal.span {f}).primeCompl with hSdef
  have hS : ∀ s : A, s ∈ S ↔ ¬ f ∣ s := fun s => by
    rw [hSdef, Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
  haveI := isDiscreteValuationRing_atPrime hf
  haveI : Module.Free (Localization S) (LocalizedModule S M) :=
    Module.free_of_finite_type_torsion_free'
  let bas := Module.Free.chooseBasis (Localization S) (LocalizedModule S M)
  let ι := Module.Free.ChooseBasisIndex (Localization S) (LocalizedModule S M)
  let mk := LocalizedModule.mkLinearMap S M
  have hx : ∀ j : ι, ∃ x : M × S, x.2 • bas j = mk x.1 := fun j =>
    IsLocalizedModule.surj S mk (bas j)
  choose x hx using hx
  let b : ι → M := fun j => (x j).1
  have hinjA : Function.Injective (algebraMap A (Localization S)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {f}))
  have hs0 : ∀ j, ((x j).2 : A) ≠ 0 := fun j h0 =>
    (hS _).1 (x j).2.2 (h0 ▸ dvd_zero f)
  -- linear independence
  have hli : LinearIndependent A b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg mk hg
    rw [map_sum, map_zero] at h1
    have h2 : ∑ i, algebraMap A (Localization S) (g i * (x i).2) • bas i = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hx i, algebraMap_smul, mul_smul, Submonoid.smul_def]
    have h3 := (Fintype.linearIndependent_iff.1 bas.linearIndependent) _ h2 j
    exact (mul_eq_zero.1 (hinjA (h3.trans (map_zero _).symm))).resolve_right (hs0 j)
  -- the lifted family spans after localization
  have hspan : span (Localization S) (mk '' Set.range b) = ⊤ := by
    rw [eq_top_iff, ← bas.span_eq, span_le]
    rintro _ ⟨j, rfl⟩
    have hu : IsUnit (algebraMap A (Localization S) (x j).2) :=
      IsLocalization.map_units _ (x j).2
    have : bas j = (hu.unit⁻¹ : (Localization S)ˣ) • mk (b j) := by
      rw [← hx j, Submonoid.smul_def, ← algebraMap_smul (Localization S), Units.smul_def,
        smul_smul, IsUnit.val_inv_mul, one_smul]
    rw [this]
    exact smul_mem _ _ (subset_span ⟨b j, ⟨j, rfl⟩, rfl⟩)
  -- each element is eventually in the lattice
  have hel : ∀ y : M, ∃ σ : A, ¬ f ∣ σ ∧ σ • y ∈ span A (Set.range b) := by
    intro y
    have hy : mk y ∈ (span A (Set.range b)).localized' (Localization S) S mk := by
      rw [localized'_span, hspan]; trivial
    obtain ⟨m, hm, s, hms⟩ := (mem_localized' _ _ _ _ _).1 hy
    rw [IsLocalizedModule.mk'_eq_iff] at hms
    have hms' : mk ((s : A) • y) = mk m := by rw [map_smul, ← Submonoid.smul_def]; exact hms.symm
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := mk) hms'
    refine ⟨(u : A) * s, fun h => ?_, ?_⟩
    · rcases hf.dvd_or_dvd h with h' | h'
      · exact (hS _).1 u.2 h'
      · exact (hS _).1 s.2 h'
    · rw [mul_smul]
      have : (u : A) • (s : A) • y = (u : A) • m := by
        simpa [Submonoid.smul_def] using hu
      rw [this]
      exact smul_mem _ _ hm
  -- a uniform denominator
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
  choose σ hσ hσy using hel
  refine ⟨ι, inferInstance, b, ∏ y ∈ t, σ y, ?_, hli, fun y => ?_⟩
  · intro h
    obtain ⟨y, -, hy⟩ := (Prime.dvd_finsetProd_iff hf _).1 h
    exact hσ y hy
  · have hy : y ∈ span A (t : Set M) := by rw [ht]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rw [← Finset.prod_erase_mul _ _ hz, mul_smul]
      exact smul_mem _ _ (hσy z)
    | zero => rw [smul_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [smul_add]; exact add_mem hz hw
    | smul c z _ hz => rw [smul_comm]; exact smul_mem _ _ hz

end AnalyticNormal

end StableAdams.EtaleHomotopyType
