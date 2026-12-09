/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import Mathlib.AlgebraicTopology.ModelCategory.PathObject
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of a central trivial cofibration into a local spectrum agree on stable groups

Let `u : A ⟶ B` be a trivial cofibration of the central `p`-local model structure
(`centralModelStructure p`) and `W` a `J_p`-fibrant (local) spectrum. If `f g : B ⟶ W` agree after
`u`, then they induce the same map on every naive stable group `π_q^{seq} U(-)`
(`piSeq_map_eq_of_comp_eq`).

Proof: a very good path object `P` for `W` (`PathObject.exists_very_good`) gives a lift
`H : B ⟶ P` of `(u ≫ f ≫ ι, (f, g))` against the fibration `P ⟶ W ⨯ W`. Since `W` is fibrant, so is
`P`, hence `P` is local; `ι : W ⟶ P` is a `p`-local equivalence between local spectra, hence a
`π_*`-isomorphism (`WJp_iff_piSeq_of_rlp_terminal`), and the two retractions `p₀`, `p₁` of `ι` induce
the same map. Therefore `π(f) = π(H) π(p₀) = π(H) π(p₁) = π(g)`.
-/

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

/-- **Uniqueness on stable groups.** Two maps into a local spectrum that agree after a central trivial
cofibration induce the same map on every `π_q^{seq} U(-)`. -/
theorem piSeq_map_eq_of_comp_eq (p : ℕ) {A B W : SymmetricSpectrum} (u : A ⟶ B)
    (hu : letI := centralModelStructure p; trivialCofibrations SymmetricSpectrum u)
    (hW : (Jp p).rlp (terminal.from W)) {f g : B ⟶ W} (h : u ≫ f = u ≫ g) (q : ℤ) :
    (piSeq q).map f = (piSeq q).map g := by
  let _ := centralModelStructure p
  have : IsFibrant W := (isFibrant_iff W).2 ((fibration_iff _).2 hW)
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).1 hu
  obtain ⟨P, hP⟩ := PathObject.exists_very_good W
  have sq : CommSq ((u ≫ f) ≫ P.ι) u P.p (prod.lift f g) :=
    ⟨by ext <;> simp [h]⟩
  have h0 : sq.lift ≫ P.p₀ = f := by
    rw [← P.p_fst, ← Category.assoc, sq.fac_right, prod.lift_fst]
  have h1 : sq.lift ≫ P.p₁ = g := by
    rw [← P.p_snd, ← Category.assoc, sq.fac_right, prod.lift_snd]
  have hPl : (Jp p).rlp (terminal.from P.P) :=
    (fibration_iff (terminal.from P.P)).1 ((isFibrant_iff P.P).1 inferInstance)
  have hι : WJp p P.ι := (weakEquivalence_iff P.ι).1 inferInstance
  have hiso : IsIso ((piSeq q).map P.ι) := (WJp_iff_piSeq_of_rlp_terminal p P.ι hW hPl).1 hι q
  have e : (piSeq q).map P.p₀ = (piSeq q).map P.p₁ := by
    rw [← cancel_epi ((piSeq q).map P.ι), ← Functor.map_comp, ← Functor.map_comp, P.ι_p₀, P.ι_p₁]
  calc (piSeq q).map f = (piSeq q).map (sq.lift ≫ P.p₀) := by rw [h0]
    _ = (piSeq q).map sq.lift ≫ (piSeq q).map P.p₁ := by rw [Functor.map_comp, e]
    _ = (piSeq q).map g := by rw [← Functor.map_comp, h1]

end StableAdams.PLocalPicardGroup.LocalSphere
