module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# True stable homotopy groups: detection, and agreement with the ordered groups on `Ω`-representatives

The true stable homotopy groups of a symmetric spectrum `E` are the ordered sequential groups of its
functorial injective `Ω`-replacement, `π_q^{seq} U (R E)` with `R = omegaRep` and unit
`η_E : E ⟶ R E` (`omegaRepη`).

* (detection by these groups is the sealed `WOmega_iff_piSeq_omegaRep`, no semistability);
* **`isIso_piSeq_omegaRepη`**: on a level-Kan `Ω`-spectrum `E` the unit `η_E` induces isomorphisms
  `π_q^{seq} U E ≅ π_q^{seq} U (R E)`, so the true groups agree there with the ordered sequential
  groups (`η_E ∈ W_Ω` between `J`-fibrant spectra); for arbitrary `E` no such agreement is claimed;
* **`trueGroups_naturality`**: these identifications are natural (`omegaRepη_natural`).
* **`derivedShiftEquiv`**, `derivedShiftEquiv_natural`: the derived sphere-shift set
  `π₀ Map(F_nK, Z)` is in natural bijection with `π₀ Map_*(K, Z_n)` (the enriched free adjunction
  `phiG`), the first step from derived sphere-shift classes to level homotopy groups.
-/

open CategoryTheory Limits MorphismProperty MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- **On level-Kan `Ω`-spectra the true groups agree with the ordered sequential groups.** -/
theorem isIso_piSeq_omegaRepη {E : SymmetricSpectrum} (hK : IsLevelKan E) (hΩ : IsOmegaSpectrum E)
    (q : ℤ) : IsIso ((piSeq q).map (omegaRepη.app E)) :=
  (WOmega_iff_piSeq_of_rlp_terminal (omegaRepη.app E)
    ((rlp_genJ_terminal_iff_omega E).2 ⟨hK, hΩ⟩) (omegaRep_rlp E)).1 (omegaRepη_WOmega E) q

/-- The identifications are natural. -/
theorem trueGroups_naturality {X Y : SymmetricSpectrum} (f : X ⟶ Y) (q : ℤ) :
    (piSeq q).map f ≫ (piSeq q).map (omegaRepη.app Y) =
      (piSeq q).map (omegaRepη.app X) ≫ (piSeq q).map (omegaRep.map f) := by
  rw [← Functor.map_comp, ← Functor.map_comp, omegaRepη_natural]

/-- `π₀` of an isomorphism of simplicial sets, as an equivalence (generic). -/
def mapπ₀Equiv {X Y : SSet.{0}} (e : X ≅ Y) : SSet.π₀ X ≃ SSet.π₀ Y where
  toFun := SSet.mapπ₀ e.hom
  invFun := SSet.mapπ₀ e.inv
  left_inv x := by rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply]
  right_inv y := by rw [← SSet.mapπ₀_comp_apply, e.inv_hom_id, SSet.mapπ₀_id_apply]

/-- `π₀` of an isomorphism of pointed simplicial sets (generic). -/
def underIsoRight {X Y : PointedSSet.{0}} (e : X ≅ Y) : X.right ≅ Y.right :=
  (CategoryTheory.Under.forget _).mapIso e

/-- **Derived sphere-shift classes are level classes**: `π₀ Map(F_nK, Z) ≃ π₀ Map_*(K, Z_n)`. -/
def derivedShiftEquiv (n : ℕ) (K : PointedSSet.{0}) (Z : SymmetricSpectrum) :
    SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj K))).obj Z).right ≃
      SSet.π₀ ((ihom K).obj ((evSpectrum n).obj Z)).right :=
  mapπ₀Equiv (underIsoRight ((phiG n K).app Z))

/-- Naturality of `derivedShiftEquiv` in `Z`. -/
theorem derivedShiftEquiv_natural (n : ℕ) (K : PointedSSet.{0}) {Z Z' : SymmetricSpectrum}
    (g : Z ⟶ Z') (x : SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj K))).obj Z).right) :
    derivedShiftEquiv n K Z' (SSet.mapπ₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj K))).map g).right x) =
      SSet.mapπ₀ ((ihom K).map ((evSpectrum n).map g)).right (derivedShiftEquiv n K Z x) := by
  have h := congrArg CommaMorphism.right ((phiG n K).hom.naturality g)
  change SSet.mapπ₀ ((phiG n K).hom.app Z').right (SSet.mapπ₀ _ x) =
    SSet.mapπ₀ _ (SSet.mapπ₀ ((phiG n K).hom.app Z).right x)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
  exact congrArg (fun φ => SSet.mapπ₀ φ x) h

end

end StableAdams.ConnectiveComplexKTheory.SymStab
