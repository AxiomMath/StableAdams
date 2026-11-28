module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.SphereLevel
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all Mathlib.AlgebraicTopology.SingularSet
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic

@[expose] public section

/-!
# Concatenation of the Tau Ceti sphere levels, realized

At universe `0`, for the Tau Ceti sphere levels `Sₙ = PointedSSet.circle.smashPow (Fin n)`:
the realization of the block concatenation
`(smashPowAppendIso circle (Fin n) (Fin m)).hom ≫ smashPowReindex finSumFinEquiv : Sₙ ⊗ Sₘ ⟶ Sₙ₊ₘ`
followed by `portSphereLevelHomeo (n + m)` agrees with the native concatenation
`powAppend ≫ powReindex finSumFinEquiv` of `TopSp`, through the realized comparison of
`⊗` with the compactly generated smash (`portSmashHomeo`: `SymSp.smashCmpIso` followed by
`realizationSmashHomeo`, and `topSmashHomeo` of the sphere levels).
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.RealizedSmashPower

/-- The underlying simplicial set of `toSimplicialPointed X` is `X.right` (componentwise identity). -/
noncomputable def spIso (X : PointedSSet.{0}) :
    toSSet.obj (PointedSSet.toSimplicialPointed.obj X) ≅ X.right :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The Tau Ceti sphere level, realized from the retained pointed model `toSimplicialPointed Sₙ`. -/
noncomputable def portSphereLevelHomeo' (n : ℕ) :
    |toSSet.obj (PointedSSet.toSimplicialPointed.obj (PointedSSet.circle.smashPow (Fin n)))| ≃ₜ
      powObj PtCGWH.circle.{0} (Fin n) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (spIso _))).trans (portSphereLevelHomeo n)

lemma portSphereLevelHomeo'_simplex (n : ℕ) {k : ℕ}
    (s : (PointedSSet.toSimplicialPointed.obj (PointedSSet.circle.smashPow (Fin n))).obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    portSphereLevelHomeo' n (simplex (sx s) t) =
      portSphereLevelHomeo n (simplex (K := (PointedSSet.circle.smashPow (Fin n)).right) s t) :=
  congrArg (portSphereLevelHomeo n) (simplex_naturality (spIso _).hom (sx s) t)

lemma portSphereLevelHomeo'_realBase (n : ℕ) :
    portSphereLevelHomeo' n (realBase (PointedSSet.toSimplicialPointed.obj
      (PointedSSet.circle.smashPow (Fin n)))) = (powObj PtCGWH.circle.{0} (Fin n)).pt := by
  rw [realBase_eq_simplex]
  exact (portSphereLevelHomeo'_simplex n _ _).trans (portSphereLevelHomeo_simplex_point n _)

/-- **The realized comparison of `⊗`**:
`|(X ⊗ Y).right| ≅ |toSSet (toSP X ∧ toSP Y)| ≃ₜ |toSP X| ∧ |toSP Y|`, through the smash
comparison `SymSp.smashCmpIso` and `realizationSmashHomeo`. -/
noncomputable def portSmashHomeo (X Y : PointedSSet.{0}) :
    |(X ⊗ Y).right| ≃ₜ TopSmash (realBase (PointedSSet.toSimplicialPointed.obj X))
      (realBase (PointedSSet.toSimplicialPointed.obj Y)) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso
    ((spIso (X ⊗ Y)).symm ≪≫ toSSet.mapIso (SymSp.smashCmpIso X Y).symm))).trans
    (realizationSmashHomeo _ _)

lemma portSmashHomeo_simplex (X Y : PointedSSet.{0}) {k : ℕ} (x : (PointedSSet.toSimplicialPointed.obj X).obj (op ⦋k⦌))
    (y : (PointedSSet.toSimplicialPointed.obj Y).obj (op ⦋k⦌)) (t : stdSimplex ℝ (Fin (k + 1))) :
    portSmashHomeo X Y (simplex (K := (X ⊗ Y).right) (PointedSSet.smashMk (n := op ⦋k⦌) x y) t) =
      TopSmash.mk (kpair (simplex (sx x) t) (simplex (sx y) t)) := by
  let φ : (X ⊗ Y).right ⟶ toSSet.obj (smash (PointedSSet.toSimplicialPointed.obj X)
      (PointedSSet.toSimplicialPointed.obj Y)) :=
    (spIso (X ⊗ Y)).inv ≫ toSSet.map (SymSp.smashCmpIso X Y).inv
  have h1 : ∀ w, portSmashHomeo X Y w = realizationSmashHomeo _ _ (SSet.toTop.map φ w) := fun _ => rfl
  have h3 : φ.app _ (PointedSSet.smashMk (n := op ⦋k⦌) x y) =
      sx (X := smash (PointedSSet.toSimplicialPointed.obj X) (PointedSSet.toSimplicialPointed.obj Y))
        (PointedSmash.mk x y) := rfl
  rw [h1, simplex_naturality, h3]
  exact realizationSmashHomeo_simplex _ _ x y t

/-- The block concatenation `Sₙ ⊗ Sₘ ⟶ Sₙ₊ₘ`. -/
noncomputable abbrev portAppend (n m : ℕ) :
    PointedSSet.circle.smashPow (Fin n) ⊗ PointedSSet.circle.smashPow (Fin m) ⟶
      PointedSSet.circle.smashPow (Fin (n + m)) :=
  (PointedSSet.smashPowAppendIso PointedSSet.circle (Fin n) (Fin m)).hom ≫
    PointedSSet.circle.smashPowReindex finSumFinEquiv

/-- **Sphere concatenation.** For all `n m`, the realization of the block
concatenation `(smashPowAppendIso circle (Fin n) (Fin m)).hom ≫ smashPowReindex finSumFinEquiv`
followed by `portSphereLevelHomeo (n + m)` is the native concatenation
`powAppend ≫ powReindex finSumFinEquiv` after the realized comparison `portSmashHomeo` of
`⊗` (via `SymSp.smashCmpIso` and `realizationSmashHomeo`) and `topSmashHomeo` of the sphere
levels. -/
theorem port_sphere_concatenation (n m : ℕ)
    (z : |(PointedSSet.circle.smashPow (Fin n) ⊗ PointedSSet.circle.smashPow (Fin m)).right|) :
    portSphereLevelHomeo (n + m) (SSet.toTop.map (portAppend n m).right z) =
      (powAppend PtCGWH.circle.{0} (Fin n) (Fin m) ≫ powReindex PtCGWH.circle.{0} finSumFinEquiv)
        (topSmashHomeo (portSphereLevelHomeo' n) (portSphereLevelHomeo' m)
          (portSphereLevelHomeo'_realBase n) (portSphereLevelHomeo'_realBase m)
          (portSmashHomeo _ _ z)) := by
  obtain ⟨k, s, t, rfl⟩ := exists_simplex z
  induction s using PointedSSet.smashMk_induction with
  | h x y =>
    rw [simplex_naturality]
    erw [portSmashHomeo_simplex (PointedSSet.circle.smashPow (Fin n))
      (PointedSSet.circle.smashPow (Fin m)) x y t]
    rw [topSmashHomeo_kpair]
    erw [portSphereLevelHomeo'_simplex n x t, portSphereLevelHomeo'_simplex m y t]
    induction x using PointedSSet.smashPowMk_induction with
    | point =>
      rw [PointedSSet.smashMk_point_left, PointedSSet.app_point, portSphereLevelHomeo_simplex_point,
        portSphereLevelHomeo_simplex_point, mk_pt_left, map_pt']
    | mk f =>
      induction y using PointedSSet.smashPowMk_induction with
      | point =>
        rw [PointedSSet.smashMk_point_right, PointedSSet.app_point, portSphereLevelHomeo_simplex_point,
          portSphereLevelHomeo_simplex_point, mk_pt_right, map_pt']
      | mk g =>
        rw [PointedSSet.comp_right_app_apply, PointedSSet.smashPowAppendIso_hom,
          PointedSSet.smashPowAppend_app_smashMk, PointedSSet.smashPowReindex_app_smashPowMk,
          portSphereLevelHomeo_simplex_mk, portSphereLevelHomeo_simplex_mk,
          portSphereLevelHomeo_simplex_mk, comp_apply, powAppend_mk, powReindex_mk]
        congr 1
        funext i
        simp only [Function.comp_apply]
        cases finSumFinEquiv.symm i <;> rfl

end StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation
