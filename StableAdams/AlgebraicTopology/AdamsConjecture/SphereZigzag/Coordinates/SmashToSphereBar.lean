module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.SmashToSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeToSphereBar
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.NormalizerActionOnSmash
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.TorusLabels
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientPresentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `(E, N)` coordinate as a `P(N_{m+1})`-space and the `E → 𝕊` map

* `firstCountable_sigma`, `seqPtN`: `P(N_n)` is first countable, hence sequential;
* `actXE`: the realized `(E, N)` coordinate `enBlock.Xr (m + 1)` as an honest continuous `P(N_{m+1})`-space;
* `rhoN`, `csNE`: `𝕊^{m+1}` as a `P(N_{m+1})`-space through `psiT ∘ nPtHom`;
* `xeToCS`, `xeToCS_he`: `eToCS ∘ xrE` is a homotopy equivalence.
-/

noncomputable section

open CategoryTheory Topology OnePoint StableAdams.SimplicialSpaceRealization StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

instance firstCountable_sigma {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, FirstCountableTopology (X i)] : FirstCountableTopology (Σ i, X i) :=
  ⟨fun p => by
    obtain ⟨i, x⟩ := p
    rw [Sigma.nhds_mk]
    infer_instance⟩

variable (n : ℕ)

instance fcTor : FirstCountableTopology (Pt (torStr SpecC n)) :=
  (isOpenEmbedding_torPtEmb n).isEmbedding.isInducing.firstCountableTopology

instance fcPtN : FirstCountableTopology (Pt (NStr SpecC n)) :=
  (NPtHomeomorph n).symm.isEmbedding.isInducing.firstCountableTopology

instance seqPtN : SequentialSpace (Pt (NStr SpecC n)) := inferInstance

variable (m : ℕ)

instance cgXrEN : UCompactlyGeneratedSpace.{0} (enBlock.Xr (m + 1)) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{0} (StableAdams.SimplicialSpaceRealization.Qk (anSO (PEN.X (m + 1)))))

instance cgXrEN_prod (p : ℕ) :
    UCompactlyGeneratedSpace.{0} (enBlock.Xr (m + 1) × (Fin p → Pt (NStr SpecC (m + 1)))) :=
  StableAdams.AlgebraicPermutativeCategories.compactlyGenerated_prod

instance cgCSN_prod (p : ℕ) : UCompactlyGeneratedSpace.{0} (CS (Fin (m + 1)) × (Fin p → Pt (NStr SpecC (m + 1)))) :=
  StableAdams.AlgebraicPermutativeCategories.compactlyGenerated_prod

/-- **The realized `(E, N)` coordinate as an honest `P(N_{m+1})`-space.** -/
def actXE : ContRightAction (enBlock.Xr (m + 1)) (Pt (NStr SpecC (m + 1))) :=
  labAct (enBlock.actR (m + 1)) (BlockPres.actR_one _) (BlockPres.actR_mul _) (enBlock.continuous_actR (m + 1))
    (MonoidHom.id _) continuous_id

/-- `P(N_{m+1}) → GL_{m+1}(ℂ)`, `n ↦ psiT (nPtHom n)`. -/
def rhoN : Pt (NStr SpecC (m + 1)) →* MatGL (Fin (m + 1)) := (psiT (m + 1)).comp (nPtHom (m + 1))

theorem continuous_rhoN : Continuous (rhoN m) := (continuous_psiT (m + 1)).comp (continuous_nPtHom (m + 1))

/-- `𝕊^{m+1}` as a `P(N_{m+1})`-space. -/
abbrev csNE : ContRightAction (CS (Fin (m + 1))) (Pt (NStr SpecC (m + 1))) := csAction (rhoN m) (continuous_rhoN m)

/-- The `E → 𝕊` comparison on the realized coordinate. -/
def xeToCS : C(enBlock.Xr (m + 1), CS (Fin (m + 1))) := (eToCS m).comp ((xrE m : _ ≃ₜ _) : C(_, _))

/-- `xeToCS` is a homotopy equivalence. -/
def xeToCS_he : ContinuousMap.HomotopyEquiv (enBlock.Xr (m + 1)) (CS (Fin (m + 1))) :=
  (xrE m).toHomotopyEquiv.trans (eToCS_he m)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
