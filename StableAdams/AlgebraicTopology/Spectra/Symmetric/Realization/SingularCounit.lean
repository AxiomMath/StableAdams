module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SmashCoordinates
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
import StableAdams.AlgebraicTopology.GammaSpace.Delooping.AssemblyMapWeakEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedSmashPower
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel

noncomputable def sing (A : PtCGWH.{0}) : PointedSSet.{0} :=
  PointedSSet.fromSimplicialPointed.obj (PtTop.sing ⟨TopCat.of A, A.pt⟩)

noncomputable def singIso (A : PtCGWH.{0}) :
    (sing A).right ≅ TopCat.toSSet.obj (TopCat.of A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

noncomputable def counit (A : PtCGWH.{0}) : C(|(sing A).right|, A) :=
  (sSetTopAdj.counit.app (TopCat.of A)).hom.comp (SSet.toTop.map (singIso A).hom).hom

theorem counit_simplex (A : PtCGWH.{0}) {k : ℕ}
    (a : (sing A).right.obj (op ⦋k⦌)) (t : stdSimplex ℝ (Fin (k + 1))) :
    counit A (simplex a t) = ((TopCat.of A).toSSetObjEquivSet _ a) t := by
  change (sSetTopAdj.counit.app (TopCat.of A))
    (SSet.toTop.map (singIso A).hom (simplex a t)) = _
  rw [simplex_naturality, DeloopingAssemblyMap.counit_simplex]
  rfl

theorem counit_base (A : PtCGWH.{0}) : counit A (base (sing A)) = A.pt := by
  rw [base, counit_simplex]
  rfl

noncomputable def singMap {A B : PtCGWH.{0}} (f : A ⟶ B) : sing A ⟶ sing B :=
  PointedSSet.fromSimplicialPointed.map (PtTop.singMap
    (show (⟨TopCat.of A, A.pt⟩ : PtTop) ⟶ ⟨TopCat.of B, B.pt⟩ from
      ⟨PtCGWH.Hom.toFun f, PtCGWH.map_pt' f⟩))

theorem counit_natural {A B : PtCGWH.{0}} (f : A ⟶ B) (z : |(sing A).right|) :
    counit B (SSet.toTop.map (singMap f).right z) = f (counit A z) := by
  obtain ⟨k, a, t, rfl⟩ := exists_simplex z
  rw [simplex_naturality, counit_simplex, counit_simplex]
  rfl

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
