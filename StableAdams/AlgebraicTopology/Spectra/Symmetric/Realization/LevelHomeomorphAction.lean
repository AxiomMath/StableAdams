module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.LevelHomeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.SmashCounit
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SmashCoordinatesAction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrumAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumSphereAction

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph
open StableAdams.SectionedFibrationClassification.PointedSingularMapping StableAdams.SectionedFibrationClassification.PointedSingularCounit

theorem sphereHomeo_base (p : ℕ) :
    RealizedSmashPower.portSphereLevelHomeo p (base (SymSp.Sph p)) = (TopSp.Sph.{0} p).pt :=
  RealizedSmashPower.portSphereLevelHomeo_simplex_point p _

noncomputable def actionInputHomeo (p n : ℕ) (K : PointedSSet.{0}) :
    |(SymSp.Sph p ⊗ level n K).right| ≃ₜ
      ((TopSp.Sph p ⊗ nativeLevel n K : PtCGWH.{0}) : Type) :=
  (realizationSmash (SymSp.Sph p) (level n K)).trans
    (RealizedSmashPower.topSmashHomeo (RealizedSmashPower.portSphereLevelHomeo p) (nativeHomeo n K)
      (sphereHomeo_base p) (nativeHomeo_base n K))

theorem actionInputHomeo_simplex (p n : ℕ) (K : PointedSSet.{0}) {k : ℕ}
    (c : (SymSp.Sph p).right.obj (op ⦋k⦌)) (a : (level n K).right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    actionInputHomeo p n K (simplex (PointedSSet.smashMk c a) t) =
      PtCGWH.sm (RealizedSmashPower.portSphereLevelHomeo p (simplex c t)) (nativeHomeo n K (simplex a t)) := by
  change RealizedSmashPower.topSmashHomeo _ _ (sphereHomeo_base p) (nativeHomeo_base n K) (realizationSmash _ _ _) = _
  rw [realizationSmash_simplex]
  rfl

theorem native_genZero_action_all (p n : ℕ) (A : PtCGWH.{0}) :
    TopSp.Sph p ◁ TopSp.genZero n A ≫ TopSp.actionAt ((TopSp.freeSpectrum 0).obj A) p n =
      (α_ (TopSp.Sph p) (TopSp.Sph n) A).inv ≫
        (Functor.LaxMonoidal.μ (TopSp.smashPowFunctor PtCGWH.circle)
          (FiniteBijection.mk p) (FiniteBijection.mk n) ▷ A) ≫ TopSp.genZero (p + n) A := by
  rw [TopSp.genZero_eq_unit, TopSp.genZero_eq_unit]
  have h := TopSp.freeAction_units TopSp.sphereT (TopSp.freeSeqG 0 A)
    (FiniteBijection.mk p) (FiniteBijection.mk n) (FiniteBijection.mk 0)
    (Limits.Sigma.ι (fun _ : FiniteBijection.mk 0 ⟶ FiniteBijection.mk 0 ↦ A) (𝟙 _))
  have ha : (α_ (FiniteBijection.mk p) (FiniteBijection.mk n) (FiniteBijection.mk 0)).hom =
      𝟙 _ := FiniteBijection.hom_ext fun _ ↦ rfl
  rw [TopSp.sphere_mul_restrict, ha] at h
  refine h.trans ?_
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem nativeHomeo_action_generator (p n : ℕ) (K : PointedSSet.{0}) {k : ℕ}
    (c : (SymSp.Sph p).right.obj (op ⦋k⦌)) (d : (SymSp.Sph n).right.obj (op ⦋k⦌))
    (a : K.right.obj (op ⦋k⦌)) (t : stdSimplex ℝ (Fin (k + 1))) :
    nativeHomeo (p + n) K
      (SSet.toTop.map (SymSp.actionAt ((SymSp.freeSpectrum 0).obj K) p n).right
        (simplex (PointedSSet.smashMk c ((SymSp.genZero n K).right.app (op ⦋k⦌)
          (PointedSSet.smashMk d a))) t)) =
      TopSp.actionAt ((TopSp.freeSpectrum 0).obj (realObj K)) p n
        (actionInputHomeo p n K
          (simplex (PointedSSet.smashMk c ((SymSp.genZero n K).right.app (op ⦋k⦌)
            (PointedSSet.smashMk d a))) t)) := by
  rw [nativeHomeo_apply, RealizedFreeZeroStructure.homeo_action_generator,
    actionInputHomeo_simplex, nativeHomeo_gen_simplex]
  exact (congrArg (fun f : TopSp.Sph p ⊗ (TopSp.Sph n ⊗ realObj K) ⟶ nativeLevel (p + n) K =>
    f (PtCGWH.sm (RealizedSmashPower.portSphereLevelHomeo p (simplex c t))
      (PtCGWH.sm (RealizedSmashPower.portSphereLevelHomeo n (simplex d t)) (simplex a t))))
    (native_genZero_action_all p n (realObj K))).symm

theorem nativeHomeo_action (p n : ℕ) (K : PointedSSet.{0})
    (z : |(SymSp.Sph p ⊗ level n K).right|) :
    nativeHomeo (p + n) K
      (SSet.toTop.map (SymSp.actionAt ((SymSp.freeSpectrum 0).obj K) p n).right z) =
      TopSp.actionAt ((TopSp.freeSpectrum 0).obj (realObj K)) p n
        (actionInputHomeo p n K z) := by
  obtain ⟨k, s, t, hs⟩ := exists_simplex z
  rw [← hs]
  induction s using PointedSSet.smashMk_induction with
  | h c b =>
    have hb : (SymSp.genZero n K).right.app (op ⦋k⦌)
        ((SymSp.freeZeroLevelIso n K).hom.right.app (op ⦋k⦌) b) = b := by
      rw [SymSp.genZero_eq]
      exact congrArg (fun f : level n K ⟶ level n K => f.right.app (op ⦋k⦌) b)
        (SymSp.freeZeroLevelIso n K).hom_inv_id
    rw [← hb]
    generalize (SymSp.freeZeroLevelIso n K).hom.right.app (op ⦋k⦌) b = w
    induction w using PointedSSet.smashMk_induction with
    | h d a => exact nativeHomeo_action_generator p n K c d a t

end StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumSphereAction
