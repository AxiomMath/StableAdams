/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whitehead detection in the ordinary `p`-local model

The ordinary `p`-local model is the central model structure `centralModelStructure p` on symmetric
spectra: its weak equivalences are `WJp p`, its fibrant (local) objects are the `J_p`-fibrant spectra,
and the derived stable groups of any `E` are the naive groups of its local fibrant replacement,
`π_q^{(p)} E = π_q^{seq} U(Lc p E)` with functoriality `LcFun p`.

* **`WJp_iff_isIso_piSeq_Lc`**: for every map `f : E ⟶ F` of symmetric spectra, `f` is a `p`-local
  equivalence iff it induces isomorphisms on every derived group `π_q^{(p)}`, `q ∈ ℤ`;
* **`local_WJp_iff_isIso_piSeq`**: between local spectra the derived groups are the naive groups.

No identification of naive and derived groups is made for non-local spectra.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SmashingLocalization

/-- **Detection between local spectra.** -/
theorem local_WJp_iff_isIso_piSeq (p : ℕ) {E F : SymmetricSpectrum} (f : E ⟶ F)
    (hE : (Jp p).rlp (terminal.from E)) (hF : (Jp p).rlp (terminal.from F)) :
    WJp p f ↔ ∀ q : ℤ, IsIso ((piSeq q).map f) :=
  WJp_iff_piSeq_of_rlp_terminal p f hE hF

/-- **All-degree Whitehead detection in the `p`-local model**: a map is a `p`-local equivalence iff
it induces isomorphisms on every derived stable group `π_q^{seq} U(Lc p -)`. -/
theorem WJp_iff_isIso_piSeq_Lc (p : ℕ) {E F : SymmetricSpectrum} (f : E ⟶ F) :
    WJp p f ↔ ∀ q : ℤ, IsIso ((piSeq q).map ((LcFun p).map f)) := by
  refine Iff.trans ?_ (local_WJp_iff_isIso_piSeq p ((LcFun p).map f) (Lc_local p E) (Lc_local p F))
  have sq : f ≫ centralUnit p F = centralUnit p E ≫ (LcFun p).map f := (centralUnitN p).naturality f
  constructor
  · intro hf
    have h : WJp p (centralUnit p E ≫ (LcFun p).map f) := by
      rw [← sq]; exact (WJp p).comp_mem _ _ hf (centralUnit_WJp p F)
    exact (WJp p).of_precomp _ _ (centralUnit_WJp p E) h
  · intro hf
    have h : WJp p (f ≫ centralUnit p F) := by
      rw [sq]; exact (WJp p).comp_mem _ _ (centralUnit_WJp p E) hf
    exact (WJp p).of_postcomp _ _ (centralUnit_WJp p F) h

end StableAdams.PLocalPicardGroup.LocalSphere
