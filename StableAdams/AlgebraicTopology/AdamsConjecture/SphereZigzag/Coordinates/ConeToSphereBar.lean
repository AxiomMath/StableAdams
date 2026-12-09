module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLActionOnMappingCone
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientPresentation
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLLabelGroup
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.GLPoints
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivariance of the `𝒟 → 𝕊` coordinate map

* `labT`, `actXD`: the realized coordinate `dglBlock.Xr (m + 1)` as an honest continuous `GL_{m+1}(ℂ)`-space, the
  labels entering through the inverse transpose;
* `xrToCS_actXD`: the `𝒟 → 𝕊` map `xrToCS` is strictly equivariant into `csGL`.
-/

noncomputable section

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.SimplicialSpaceRealization Matrix

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-! ### The honest `GL_{m+1}` action on the realized coordinate -/

variable (m : ℕ)

/-- The label change `GL_{m+1}(ℂ) → P(G_{m+1})`, `h ↦ (glPtMulEquiv)⁻¹ (psiT h)`. -/
def labT : MatrixUnits (m + 1) →* GradedPermCat.GP PDGL (m + 1) :=
  (glPtMulEquiv (m + 1)).symm.toMonoidHom.comp (psiT (m + 1))

theorem continuous_labT : Continuous (labT m) :=
  (continuous_glPtMulEquiv_symm (m + 1)).comp (continuous_psiT (m + 1))

theorem psiT_labT (h : MatrixUnits (m + 1)) : psiT (m + 1) (glPtMulEquiv (m + 1) (labT m h)) = h := by
  change psiT (m + 1) (glPtMulEquiv (m + 1) ((glPtMulEquiv (m + 1)).symm (psiT (m + 1) h))) = h
  rw [MulEquiv.apply_symm_apply, psiT_involutive]

instance seqGLm (k : ℕ) : SequentialSpace (MatrixUnits k) :=
  haveI : FirstCountableTopology (Mat k) := inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℂ))
  haveI : FirstCountableTopology (Mat k)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.firstCountableTopology
  haveI : FirstCountableTopology (MatrixUnits k) :=
    Units.isEmbedding_embedProduct.firstCountableTopology
  inferInstance

instance cgXrDGL : UCompactlyGeneratedSpace.{0} (dglBlock.Xr (m + 1)) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{0} (StableAdams.SimplicialSpaceRealization.Qk (anSO (PDGL.X (m + 1)))))

instance cgXrDGL_prod (p : ℕ) : UCompactlyGeneratedSpace.{0} (dglBlock.Xr (m + 1) × (Fin p → MatrixUnits (m + 1))) :=
  StableAdams.AlgebraicPermutativeCategories.compactlyGenerated_prod

instance cgCS_prod (p : ℕ) : UCompactlyGeneratedSpace.{0} (CS (Fin (m + 1)) × (Fin p → MatrixUnits (m + 1))) :=
  StableAdams.AlgebraicPermutativeCategories.compactlyGenerated_prod

section LabelChange

variable {X K H : Type} [TopologicalSpace X] [TopologicalSpace K] [Monoid K] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [SequentialSpace H] [T2Space H] [UCompactlyGeneratedSpace.{0} X] [T2Space X]
  (a : X → K → X) (ha1 : ∀ x, a x 1 = x) (ham : ∀ x g h, a x (g * h) = a (a x g) h)
  (hac : Continuous fun p : KSpace (X × K) => a (show X × K from p).1 (show X × K from p).2)
  (φ : H →* K) (hφ : Continuous φ)

include hac hφ in
theorem continuous_labAct : Continuous fun p : KSpace (X × H) => a (show X × H from p).1 (φ (show X × H from p).2) := by
  have hc : Continuous fun p : X × H => (show X × K from (p.1, φ p.2)) := continuous_fst.prodMk (hφ.comp continuous_snd)
  have hk : Continuous (fun p : KSpace (X × H) =>
      (show KSpace (X × K) from (show X × K from ((show X × H from p).1, φ (show X × H from p).2)))) :=
    StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨fun p : X × H => (p.1, φ p.2), hc⟩
  exact hac.comp hk

/-- The action `x · h = a x (φ h)` through a continuous label homomorphism. -/
def labAct : ContRightAction X H where
  act x h := a x (φ h)
  act_one x := by rw [map_one, ha1]
  act_mul x g h := by rw [map_mul, ham]
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction H).continuous_mul
  continuous_act := continuous_labAct a hac φ hφ

end LabelChange

/-- **The realized `(𝒟, GL)` coordinate as an honest `GL_{m+1}(ℂ)`-space**, `x · h = x · labT h`. -/
def actXD : ContRightAction (dglBlock.Xr (m + 1)) (MatrixUnits (m + 1)) :=
  labAct (dglBlock.actR (m + 1)) (BlockPres.actR_one _) (BlockPres.actR_mul _) (dglBlock.continuous_actR (m + 1))
    (labT m) (continuous_labT m)

/-- **`xrToCS` is strictly `GL_{m+1}`-equivariant** from `actXD` to `csGL`. -/
theorem xrToCS_actXD (x : dglBlock.Xr (m + 1)) (h : MatrixUnits (m + 1)) :
    xrToCS m ((actXD m).act x h) = (csGL (m + 1)).act (xrToCS m x) h := by
  change xrToCS m (dglBlock.actR (m + 1) x (labT m h)) = _
  rw [xrToCS_actR_csGL, psiT_labT]

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
