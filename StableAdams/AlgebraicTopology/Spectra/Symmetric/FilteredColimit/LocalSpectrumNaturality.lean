/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.LocalSpectrum
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.Representability
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.ExtensionUniqueness
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the derived colimit formulas

The isomorphism `localColimDerivedIso` is the canonical comparison map:

* **`localColimDerivedIso_ι`**: for a filtered diagram of local spectra, the stage-`k` composite
  `π_q(D_k) --π(η)--> π_q(Lc D_k) --π(Lc ι_k)--> π_q(Lc colim D) ≅ colim π_q(D_•)` is the colimit inclusion;
* `piSeq_Lc_unit_eq`: `π_q(Lc η_A) = π_q(η_{Lc A})` (idempotence of the central reflection on stable
  groups, `piSeq_map_eq_of_comp_eq`).
-/

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SmashingLocalization

variable (p : ℕ)

/-- **The local derived colimit isomorphism is the canonical comparison.** -/
theorem localColimDerivedIso_ι {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ SymmetricSpectrum)
    (hD : ∀ k, (Jp p).rlp (terminal.from (D.obj k))) (q : ℤ) (k : J) :
    (piSeq q).map (centralUnit p (D.obj k) ≫ (LcFun p).map (colimit.ι D k)) ≫
        (localColimDerivedIso p D hD q).hom = colimit.ι (D ⋙ piSeq q) k := by
  have := isIso_piSeq_centralUnit_of_local p (colimit_local p D hD) q
  have sq : centralUnit p (D.obj k) ≫ (LcFun p).map (colimit.ι D k) =
      colimit.ι D k ≫ centralUnit p (colimit D) := ((centralUnitN p).naturality (colimit.ι D k)).symm
  erw [sq, Functor.map_comp, Category.assoc]
  change (piSeq q).map (colimit.ι D k) ≫ (piSeq q).map (centralUnit p (colimit D)) ≫
      inv ((piSeq q).map (centralUnit p (colimit D))) ≫
        ((isColimit_piSeq_colimit D (fun k => local_kan_omega p (hD k)) q).coconePointUniqueUpToIso
          (colimit.isColimit _)).hom = _
  rw [IsIso.hom_inv_id_assoc]
  exact (isColimit_piSeq_colimit D _ q).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) k

/-- **Idempotence on stable groups**: `π_q(Lc η_A) = π_q(η_{Lc A})`. -/
theorem piSeq_Lc_unit_eq (A : SymmetricSpectrum) (q : ℤ) :
    (piSeq q).map ((LcFun p).map (centralUnit p A)) = (piSeq q).map (centralUnit p (Lc p A)) :=
  piSeq_map_eq_of_comp_eq p (centralUnit p A) (central_unit_reflection p A).1 (Lc_local p (Lc p A))
    ((centralUnitN p).naturality (centralUnit p A)).symm q
