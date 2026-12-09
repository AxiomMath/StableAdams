module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.Concatenation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.FreeSpectrumLevel
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH
open StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation StableAdams.SectionedFibrationClassification.RealizedSmashPower

noncomputable def base (K : PointedSSet.{0}) : |K.right| :=
  simplex (K.point (op ⦋0⦌)) (default : stdSimplex ℝ (Fin 1))

noncomputable def labelHomeo (K : PointedSSet.{0}) :
    |toSSet.obj (PointedSSet.toSimplicialPointed.obj K)| ≃ₜ |K.right| :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (spIso K))

lemma labelHomeo_base (K : PointedSSet.{0}) :
    labelHomeo K (realBase (PointedSSet.toSimplicialPointed.obj K)) = base K := by
  rw [realBase_eq_simplex]
  exact simplex_naturality (spIso K).hom _ _

noncomputable abbrev level (n : ℕ) (K : PointedSSet.{0}) : PointedSSet.{0} :=
  ((SymSp.freeSpectrum 0).obj K).X.functor.obj (FiniteBijection.mk n)

noncomputable def homeo (n : ℕ) (K : PointedSSet.{0}) :
    |(level n K).right| ≃ₜ TopSmash (TopSp.Sph.{0} n).pt (base K) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso
    ((Under.forget _).mapIso (SymSp.freeZeroLevelIso n K)))).trans
    ((portSmashHomeo (SymSp.Sph n) K).trans
      (TopSmash.mapHomeo (portSphereLevelHomeo' n) (labelHomeo K)
        (portSphereLevelHomeo'_realBase n) (labelHomeo_base K)))

theorem homeo_gen (n : ℕ) (K : PointedSSet.{0})
    (z : |(SymSp.Sph n ⊗ K).right|) :
    homeo n K (SSet.toTop.map (SymSp.genZero n K).right z) =
      TopSmash.mapHomeo (portSphereLevelHomeo' n) (labelHomeo K)
        (portSphereLevelHomeo'_realBase n) (labelHomeo_base K)
        (portSmashHomeo (SymSp.Sph n) K z) := by
  change (TopSmash.mapHomeo (portSphereLevelHomeo' n) (labelHomeo K)
    (portSphereLevelHomeo'_realBase n) (labelHomeo_base K))
    (portSmashHomeo (SymSp.Sph n) K (SSet.toTop.map (SymSp.freeZeroLevelIso n K).hom.right
      (SSet.toTop.map (SymSp.genZero n K).right z))) = _
  rw [← TopCat.comp_app, ← Functor.map_comp, ← Under.comp_right,
    SymSp.genZero_freeZeroLevelIso_hom, Under.id_right, CategoryTheory.Functor.map_id]
  rfl

theorem homeo_gen_simplex (n : ℕ) (K : PointedSSet.{0}) {k : ℕ}
    (c : (SymSp.Sph n).right.obj (op ⦋k⦌)) (a : K.right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    homeo n K (simplex ((SymSp.genZero n K).right.app (op ⦋k⦌)
      (PointedSSet.smashMk c a)) t) =
      TopSmash.mk (kpair (portSphereLevelHomeo n (simplex c t)) (simplex a t)) := by
  rw [← simplex_naturality, homeo_gen]
  erw [portSmashHomeo_simplex]
  change TopSmash.mk (kpair _ _) = _
  erw [portSphereLevelHomeo'_simplex]
  exact congrArg (fun w => TopSmash.mk
    (kpair (portSphereLevelHomeo n (simplex c t)) w))
    (simplex_naturality (spIso K).hom (sx a) t)

theorem induction_on (n : ℕ) (K : PointedSSet.{0})
    {P : |(level n K).right| → Prop} (z : |(level n K).right|)
    (h : ∀ (k : ℕ) (c : (SymSp.Sph n).right.obj (op ⦋k⦌))
      (a : K.right.obj (op ⦋k⦌)) (t : stdSimplex ℝ (Fin (k + 1))),
      P (simplex ((SymSp.genZero n K).right.app (op ⦋k⦌)
        (PointedSSet.smashMk c a)) t)) : P z := by
  have hz : SSet.toTop.map (SymSp.genZero n K).right
      (SSet.toTop.map (SymSp.freeZeroLevelIso n K).hom.right z) = z := by
    rw [SymSp.genZero_eq, ← TopCat.comp_app, ← Functor.map_comp, ← Under.comp_right,
      Iso.hom_inv_id, Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  rw [← hz]
  obtain ⟨k, s, t, hs⟩ := exists_simplex
    (SSet.toTop.map (SymSp.freeZeroLevelIso n K).hom.right z)
  rw [← hs, simplex_naturality]
  induction s using PointedSSet.smashMk_induction with
  | h c a => exact h k c a t

theorem homeo_base (n : ℕ) (K : PointedSSet.{0}) :
    homeo n K (base (level n K)) =
      TopSmash.mk (kpair (TopSp.Sph.{0} n).pt (base K)) := by
  have h := homeo_gen_simplex n K ((SymSp.Sph n).point (op ⦋0⦌))
    (K.point (op ⦋0⦌)) (default : stdSimplex ℝ (Fin 1))
  rw [PointedSSet.smashMk_point_left, PointedSSet.app_point,
    portSphereLevelHomeo_simplex_point] at h
  exact h

lemma map_base {K L : PointedSSet.{0}} (f : K ⟶ L) :
    SSet.toTop.map f.right (base K) = base L := by
  rw [base, simplex_naturality, PointedSSet.app_point]
  rfl

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel
