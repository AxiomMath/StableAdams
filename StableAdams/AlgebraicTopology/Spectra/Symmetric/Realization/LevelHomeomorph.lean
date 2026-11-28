module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpace
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.GeneratorHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence StableAdams.SectionedFibrationClassification.PointedSingularMapping

noncomputable abbrev nativeLevel (n : ℕ) (K : PointedSSet.{0}) : PtCGWH.{0} :=
  ((TopSp.freeSpectrum 0).obj (realObj K)).X.functor.obj (FiniteBijection.mk n)

noncomputable def coordinateHomeo (n : ℕ) (K : PointedSSet.{0}) :
    TopSmash (TopSp.Sph.{0} n).pt (base K) ≃ₜ
      ((TopSp.Sph.{0} n ⊗ realObj K : PtCGWH.{0}) : Type) :=
  RealizedSmashPower.topSmashHomeo (Homeomorph.refl (TopSp.Sph.{0} n))
    (Homeomorph.refl |K.right|) rfl rfl

noncomputable def nativeHomeo (n : ℕ) (K : PointedSSet.{0}) :
    |(level n K).right| ≃ₜ nativeLevel n K :=
  ((homeo n K).trans (coordinateHomeo n K)).trans (genHomeo n (realObj K))

theorem nativeHomeo_apply (n : ℕ) (K : PointedSSet.{0}) (z : |(level n K).right|) :
    nativeHomeo n K z = TopSp.genZero n (realObj K) (coordinateHomeo n K (homeo n K z)) := by
  change genHomeo n (realObj K) _ = _
  rw [genHomeo_apply]
  rfl

theorem nativeHomeo_gen_simplex (n : ℕ) (K : PointedSSet.{0}) {k : ℕ}
    (c : (SymSp.Sph n).right.obj (op ⦋k⦌)) (a : K.right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    nativeHomeo n K (simplex ((SymSp.genZero n K).right.app (op ⦋k⦌)
      (PointedSSet.smashMk c a)) t) =
      TopSp.genZero n (realObj K)
        (PtCGWH.sm (RealizedSmashPower.portSphereLevelHomeo n (simplex c t)) (simplex a t)) := by
  change genHomeo n (realObj K) (coordinateHomeo n K (homeo n K _)) = _
  rw [homeo_gen_simplex, genHomeo_apply]
  rfl

theorem nativeHomeo_base (n : ℕ) (K : PointedSSet.{0}) :
    nativeHomeo n K (base (level n K)) = (nativeLevel n K).pt := by
  change genHomeo n (realObj K) (coordinateHomeo n K (homeo n K _)) = _
  rw [homeo_base, genHomeo_apply]
  change TopSp.genZero n (realObj K) (PtCGWH.sm (TopSp.Sph.{0} n).pt (base K)) = _
  erw [PtCGWH.mk_eq_pt_of (Or.inl rfl)]
  exact PtCGWH.map_pt' _

end StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph
