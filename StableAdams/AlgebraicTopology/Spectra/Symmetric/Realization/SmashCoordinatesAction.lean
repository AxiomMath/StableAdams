module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SmashCoordinates
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.HasLimits
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.ConcatenationSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrumAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroStructure

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedSmashPower
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation StableAdams.SectionedFibrationClassification.SphereConcatenationCoherence

theorem genZero_action_all (p n : ℕ) (K : PointedSSet.{0}) :
    SymSp.Sph p ◁ SymSp.genZero n K ≫ SymSp.actionAt ((SymSp.freeSpectrum 0).obj K) p n =
      (α_ (SymSp.Sph p) (SymSp.Sph n) K).inv ≫
        (Functor.LaxMonoidal.μ (PointedSSet.smashPowFunctor PointedSSet.circle)
          (FiniteBijection.mk p) (FiniteBijection.mk n) ▷ K) ≫ SymSp.genZero (p + n) K := by
  rw [SymSp.genZero_eq_unit, SymSp.genZero_eq_unit]
  have h := SymSp.freeAction_units SymmetricSequence.sphere (SymSp.freeSeqG 0 K)
    (FiniteBijection.mk p) (FiniteBijection.mk n) (FiniteBijection.mk 0)
    (Limits.Sigma.ι (fun _ : FiniteBijection.mk 0 ⟶ FiniteBijection.mk 0 ↦ K) (𝟙 _))
  have ha : (α_ (FiniteBijection.mk p) (FiniteBijection.mk n) (FiniteBijection.mk 0)).hom =
      𝟙 _ := FiniteBijection.hom_ext fun _ ↦ rfl
  rw [SymSp.sphere_mul_restrict, ha] at h
  refine h.trans ?_
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

set_option maxHeartbeats 1000000 in
theorem homeo_action_generator (p n : ℕ) (K : PointedSSet.{0}) {k : ℕ}
    (c : (SymSp.Sph p).right.obj (op ⦋k⦌)) (d : (SymSp.Sph n).right.obj (op ⦋k⦌))
    (a : K.right.obj (op ⦋k⦌)) (t : stdSimplex ℝ (Fin (k + 1))) :
    homeo (p + n) K (SSet.toTop.map (SymSp.actionAt ((SymSp.freeSpectrum 0).obj K) p n).right
      (simplex (PointedSSet.smashMk c
        ((SymSp.genZero n K).right.app (op ⦋k⦌) (PointedSSet.smashMk d a))) t)) =
      TopSmash.mk (kpair (nativeAppend p n
        (PtCGWH.sm (portSphereLevelHomeo p (simplex c t))
          (portSphereLevelHomeo n (simplex d t)))) (simplex a t)) := by
  rw [simplex_naturality]
  have h : (SymSp.actionAt ((SymSp.freeSpectrum 0).obj K) p n).right.app (op ⦋k⦌)
      (PointedSSet.smashMk c ((SymSp.genZero n K).right.app (op ⦋k⦌)
        (PointedSSet.smashMk d a))) =
    (SymSp.genZero (p + n) K).right.app (op ⦋k⦌)
      (PointedSSet.smashMk ((portAppend p n).right.app (op ⦋k⦌)
        (PointedSSet.smashMk c d)) a) :=
    congrArg (fun f : SymSp.Sph p ⊗ (SymSp.Sph n ⊗ K) ⟶ level (p + n) K ↦
      f.right.app (op ⦋k⦌) (PointedSSet.smashMk c (PointedSSet.smashMk d a)))
      (genZero_action_all p n K)
  rw [h]
  erw [homeo_gen_simplex]
  change TopSmash.mk (kpair (portSphereLevelHomeo (p + n)
    (simplex ((portAppend p n).right.app (op ⦋k⦌) (PointedSSet.smashMk c d)) t)) _) = _
  rw [portAppend_simplex]

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroStructure
