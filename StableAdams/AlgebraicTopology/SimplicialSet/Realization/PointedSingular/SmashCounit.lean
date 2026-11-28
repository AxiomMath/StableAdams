module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.SmashComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularCounit

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.PointedSingularSmash StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation StableAdams.SectionedFibrationClassification.RealizedSmashPower

theorem labelHomeo_simplex (K : PointedSSet.{0}) {k : ℕ}
    (a : K.right.obj (op ⦋k⦌)) (t : stdSimplex ℝ (Fin (k + 1))) :
    labelHomeo K (simplex (sx a) t) = simplex a t :=
  simplex_naturality (spIso K).hom (sx a) t

noncomputable def realizationSmash (K L : PointedSSet.{0}) :
    |(K ⊗ L).right| ≃ₜ TopSmash (base K) (base L) :=
  (portSmashHomeo K L).trans
    (TopSmash.mapHomeo (labelHomeo K) (labelHomeo L) (labelHomeo_base K) (labelHomeo_base L))

theorem realizationSmash_simplex (K L : PointedSSet.{0}) {k : ℕ}
    (a : K.right.obj (op ⦋k⦌)) (b : L.right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    realizationSmash K L (simplex (PointedSSet.smashMk a b) t) =
      TopSmash.mk (kpair (simplex a t) (simplex b t)) := by
  change TopSmash.mapHomeo (labelHomeo K) (labelHomeo L)
    (labelHomeo_base K) (labelHomeo_base L) (portSmashHomeo K L _) = _
  erw [portSmashHomeo_simplex]
  change TopSmash.mk (kpair (labelHomeo K (simplex (sx a) t))
    (labelHomeo L (simplex (sx b) t))) = _
  rw [labelHomeo_simplex, labelHomeo_simplex]

noncomputable def counitSmash (A B : PtCGWH.{0}) :
    C(TopSmash (base (sing A)) (base (sing B)), ((A ⊗ B : PtCGWH.{0}) : Type)) :=
  let e : TopSmash A.pt B.pt ≃ₜ ((A ⊗ B : PtCGWH.{0}) : Type) :=
    topSmashHomeo (Homeomorph.refl A) (Homeomorph.refl B) rfl rfl
  (show C(TopSmash A.pt B.pt, ((A ⊗ B : PtCGWH.{0}) : Type))
    from ⟨e, e.continuous⟩).comp
      ⟨TopSmash.map (counit A) (counit B) (counit_base A) (counit_base B),
        TopSmash.continuous_map _ _ _ _⟩

theorem counitSmash_mk (A B : PtCGWH.{0}) (a : |(sing A).right|)
    (b : |(sing B).right|) :
    counitSmash A B (TopSmash.mk (kpair a b)) = PtCGWH.sm (counit A a) (counit B b) := rfl

theorem counit_square (A B : PtCGWH.{0}) (z : |(sing A ⊗ sing B).right|) :
    counit (A ⊗ B) (SSet.toTop.map (chi A B).right z) =
      counitSmash A B (realizationSmash (sing A) (sing B) z) := by
  obtain ⟨k, s, t, rfl⟩ := exists_simplex z
  induction s using PointedSSet.smashMk_induction with
  | h a b =>
    rw [counit_chi_simplex, realizationSmash_simplex, counitSmash_mk]

end StableAdams.SectionedFibrationClassification.PointedSingularCounit
