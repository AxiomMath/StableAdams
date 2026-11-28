module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.GroupScheme
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.WittVector.IsPoly
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized general linear group `P(G_n) = Pt(glStr ℂ n)` is `GL_n(ℂ)` as a topological group

* `glPtEmb_eq`: the open-embedding coordinates `glPtEmb` of a complex point of `G_n = D(det)` are the
  entries of its matrix under the group isomorphism `glPtMulEquiv` (both evaluate the coordinate
  functions of `𝔸^{n×n}`; `Scheme.ΓSpecIso_inv_naturality` and `AffineSpace.SpecIso_inv_appTop_coord`);
* `continuous_glPtMulEquiv`, `continuous_glPtMulEquiv_symm`: hence `glPtMulEquiv` is a homeomorphism
  onto `GL_n(ℂ) = (Mat n)ˣ` with its units topology.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology StableAdams.AlgebraicPermutativeCategories StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable (n : ℕ)

/-- **The coordinates of a point of `G_n` are the entries of its matrix.** -/
theorem glPtEmb_eq (g : Pt (glStr SpecC n)) (i j : Fin n) :
    glPtEmb n g (i, j) = (glPtMulEquiv n g : Matrix (Fin n) (Fin n) ℂ) i j := by
  change (Spec.preimage ((g.1 ≫ (glOpens SpecC n).ι) ≫
      (AffineSpace.SpecIso (Fin n × Fin n) (CommRingCat.of ℂ)).hom)).hom (MvPolynomial.X (i, j)) =
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((g.1 ≫ (glOpens SpecC n).ι).appTop
      (AffineSpace.coord SpecC (i, j)))
  set f := g.1 ≫ (glOpens SpecC n).ι
  set h := (AffineSpace.SpecIso (Fin n × Fin n) (CommRingCat.of ℂ)).hom
  have hn := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (f ≫ h))
  rw [Spec.map_preimage] at hn
  have key := congrArg (fun k => k (MvPolynomial.X (i, j))) (congrArg CommRingCat.Hom.hom hn)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, Scheme.Hom.comp_appTop] at key
  have hc : h.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n × Fin n) ℂ))).inv
      (MvPolynomial.X (i, j))) = AffineSpace.coord SpecC (i, j) := by
    have e := AffineSpace.SpecIso_inv_appTop_coord (n := Fin n × Fin n) (CommRingCat.of ℂ) (i, j)
    have e2 : h.appTop ((AffineSpace.SpecIso (Fin n × Fin n) (CommRingCat.of ℂ)).inv.appTop
        (AffineSpace.coord _ (i, j))) = AffineSpace.coord SpecC (i, j) := by
      change (h ≫ (AffineSpace.SpecIso (Fin n × Fin n) (CommRingCat.of ℂ)).inv).appTop _ = _
      simp [h]
    erw [e] at e2
    exact e2
  rw [hc] at key
  rw [← key]
  simp

theorem continuous_glPtMulEquiv_val :
    Continuous fun g : Pt (glStr SpecC n) => ((glPtMulEquiv n g : Matrix (Fin n) (Fin n) ℂ)) := by
  have hc := (isOpenEmbedding_glPtEmb n).continuous
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have : (fun g : Pt (glStr SpecC n) => (glPtMulEquiv n g : Matrix (Fin n) (Fin n) ℂ) i j) =
      fun g => glPtEmb n g (i, j) := funext fun g => (glPtEmb_eq n g i j).symm
  rw [this]
  exact (continuous_apply (i, j)).comp hc

theorem continuous_glPtMulEquiv : Continuous (glPtMulEquiv n : Pt (glStr SpecC n) → MatrixUnits n) := by
  refine Units.continuous_iff.2 ⟨continuous_glPtMulEquiv_val n, ?_⟩
  have : (fun g : Pt (glStr SpecC n) => (((glPtMulEquiv n g)⁻¹ : MatrixUnits n) : Mat n)) =
      (fun g => (glPtMulEquiv n g : Mat n)) ∘ fun g => g⁻¹ := funext fun g =>
    congrArg (fun u : MatrixUnits n => (u : Mat n)) (map_inv (glPtMulEquiv n) g).symm
  rw [this]
  exact (continuous_glPtMulEquiv_val n).comp continuous_inv

theorem continuous_glPtMulEquiv_symm :
    Continuous ((glPtMulEquiv n).symm : MatrixUnits n → Pt (glStr SpecC n)) := by
  refine (isOpenEmbedding_glPtEmb n).isEmbedding.continuous_iff.2 ?_
  refine continuous_pi fun ij => ?_
  have : (fun A : MatrixUnits n => (glPtEmb n ∘ (glPtMulEquiv n).symm) A ij) =
      fun A : MatrixUnits n => A.val ij.1 ij.2 := funext fun A => by
    change glPtEmb n ((glPtMulEquiv n).symm A) (ij.1, ij.2) = _
    rw [glPtEmb_eq, MulEquiv.apply_symm_apply]
  rw [this]
  exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp (Units.continuous_val (M := Mat n)))

instance firstCountable_glPt : FirstCountableTopology (Pt (glStr SpecC n)) :=
  (isOpenEmbedding_glPtEmb n).isEmbedding.isInducing.firstCountableTopology

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
