module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.GaloisStructure
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RingMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.Composition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois compatibility of the integral-to-`ℂ`-form points bridge

Under the bridge `ptsBaseChangeIso J S : (E0F ℂ)(D_J^S over ℤ) ≅ ptDisc(D_J^S over ℂ)`, precomposition with
`Spec ρ⁻¹` on the integral complex points (the action of a field automorphism `ρ⁻¹` of `ℂ`, `preNat`) is
the semilinear Galois action `y ↦ Spec ρ⁻¹ ≫ y ≫ gD(ρ)` on the points of the `ℂ`-form rigid nerve, with `gD(ρ)` the
Galois base change `diagBC (galSN ρ)` (`ptsBaseChangeIso_gal`). This is, degreewise, the formula of the
semilinear point action `gPts` on `gDN`. The proof is the composite law `diagBC_left_trans` for
`galSN ρ` followed by `bcSN πZ` (`gal_bc_trans`), together with the characterization of bridged points by their
underlying integral point (`ptsBaseChangeIso_fst`, `ptC_ext`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (k : SimplexCategoryᵒᵖ)

lemma diagBC_eq_bcCmp : (diagBC (bcSN πZ) J S k).left = (bcCmp J S k).left ≫ pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).symm

/-- **A bridged point is characterized by its underlying integral point.** -/
theorem ptsBaseChangeIso_fst (x : TF ℂ ⟶ (rigN PZ J S).obj k) :
    ((ptsBaseChangeIso J S).hom.app k x).1 ≫ (diagBC (bcSN πZ) J S k).left = x.left := by
  have h := congrArg CommaMorphism.left ((bcNerveIso J S).inv_hom_id_app k)
  simp only [Over.comp_left, Over.id_left] at h
  change ((bcPt x).1 ≫ ((bcNerveIso J S).inv.app k).left) ≫ _ = _
  rw [diagBC_eq_bcCmp, Category.assoc, ← Category.assoc ((bcNerveIso J S).inv.app k).left]
  change (bcPt x).1 ≫ (((bcNerveIso J S).inv.app k).left ≫ ((bcNerveIso J S).hom.app k).left) ≫ _ = _
  rw [h]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (pullback.lift_fst _ _ _)

/-- **Points of the `ℂ`-form rigid nerve are determined by their image in the integral nerve.** -/
theorem ptC_ext (y y' : Pt ((rigN fixedSN J S).obj k).hom)
    (h : y.1 ≫ (diagBC (bcSN πZ) J S k).left = y'.1 ≫ (diagBC (bcSN πZ) J S k).left) : y = y' := by
  apply Subtype.ext
  have : IsIso (bcCmp J S k).left := by
    change IsIso ((Over.forget _).map (bcCmp J S k)); infer_instance
  refine (cancel_mono (bcCmp J S k).left).1 (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, ← diagBC_eq_bcCmp, h]
  · change y.1 ≫ (bcCmp J S k).left ≫ pullback.snd _ _ = y'.1 ≫ (bcCmp J S k).left ≫ pullback.snd _ _
    simp only [bcCmp, Over.homMk_left, pullback.lift_snd]
    rw [y.2, y'.2]

/-- The composite law of the Galois and the integral base changes on the rigid nerves. -/
theorem gal_bc_trans (ρ : StableAdams.AlgebraicPermutativeCategories.Gal ℂ) :
    (diagBC (bcSN πZ) J S k).left = (diagBC (galSN ρ) J S k).left ≫ (diagBC (bcSN πZ) J S k).left :=
  diagBC_left_trans (galSN ρ) (bcSN πZ) (bcSN πZ) (galSpec_πZ ρ)
    (fun i s => bcSN_comp_X _ _ _ (galSpec_πZ ρ) i s) (fun i => bcSN_comp_G _ _ _ (galSpec_πZ ρ) i) J S k

/-- **The semilinear Galois action on points of the `ℂ`-form rigid nerve**: `y ↦ Spec ρ⁻¹ ≫ y ≫ gD(ρ)`. -/
def galPt (ρ : StableAdams.AlgebraicPermutativeCategories.Gal ℂ) (y : Pt ((rigN fixedSN J S).obj k).hom) : Pt ((rigN fixedSN J S).obj k).hom :=
  ⟨galSpec ρ⁻¹ ≫ y.1 ≫ (diagBC (galSN ρ) J S k).left, by
    have hw : (diagBC (galSN ρ) J S k).left ≫ ((rigN fixedSN J S).obj k).hom =
        ((rigN fixedSN J S).obj k).hom ≫ galSpec ρ := Over.w (diagBC (galSN ρ) J S k)
    rw [Category.assoc, Category.assoc, hw, ← Category.assoc y.1, y.2, Category.id_comp, ← galSpec_mul,
      inv_mul_cancel, galSpec_one]⟩

/-- **The points bridge intertwines the field automorphism `ρ⁻¹` of the integral points with the semilinear
Galois action on the `ℂ`-form points.** -/
theorem ptsBaseChangeIso_gal (ρ : StableAdams.AlgebraicPermutativeCategories.Gal ℂ) (x : TF ℂ ⟶ (rigN PZ J S).obj k) :
    (ptsBaseChangeIso J S).hom.app k (specOv (ρ⁻¹).toRingHom ≫ x) = galPt J S k ρ ((ptsBaseChangeIso J S).hom.app k x) := by
  apply ptC_ext
  rw [ptsBaseChangeIso_fst]
  change galSpec ρ⁻¹ ≫ x.left = (galSpec ρ⁻¹ ≫ ((ptsBaseChangeIso J S).hom.app k x).1 ≫ (diagBC (galSN ρ) J S k).left) ≫ _
  rw [Category.assoc, Category.assoc, ← gal_bc_trans, ptsBaseChangeIso_fst]

end StableAdams.ArithmeticFractureSquare.PointNerve
