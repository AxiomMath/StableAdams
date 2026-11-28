module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.Sections
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.ULift
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.MaySectionMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedGammaSpace
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.SupportNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidRetractionMayMap
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidArrowMayMap
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet

/-!
# The section maps of the bridge from the realized May model of `(𝒟, GL)` to the topological `GL(𝒟)` row

For a grading `I : Vec n` and a rigid support `S`:

* **`glPsi n I S`**: the sections of `mayRigSObj` of `realizedDGL` go to the singular nerve of the
  realized rigid action category of the topological row: the grade transport `toNG I = extGrade (gradeOf (vecI I))`, the support transport `S = up (nz S)` (`up_nz`), then `psiSec`;
* **`glSec n I S`**: the universe lift of `glPsi ≫ glMayToTop` (the topological comparison), followed by
  the collapse projection `collπ` onto the section `GU (WtopGL n I) (I = 0)` of `glDiskRigidSections (singularAnalyticRealization 𝟭)` — the
  same formula in every grade, including `I = 0`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset
  StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section CastNat

variable {Q : GradedTPC.{0}} (hC : Q.ConstantSymmetry) (hpt : PointedLabels Q) {n : ℕ}

/-- Forward rigid retractions commute with the grade and support transports. -/
theorem rigMap_retr_cast {G : NatGrade (Fin (n + 1)) 0} {J : JJ n → ℕ} (e : G = extGrade J)
    {S T S' T' : RigidSubset (Fin (n + 1)) 0} (hS : S = S') (hT : T = T') (h : T.carrier ⊆ S.carrier)
    (h' : T'.carrier ⊆ S'.carrier) :
    (rigMap (toFixedSmash hC hpt) G (retr h)).nerveMap ≫ (frCastF hC hpt e T).nerveMap ≫
        (frCast2 hC hpt (rfl : J = J) hT).nerveMap =
      (frCastF hC hpt e S).nerveMap ≫ (frCast2 hC hpt (rfl : J = J) hS).nerveMap ≫
        (rigMap (toFixedSmash hC hpt) (extGrade J) (retr h')).nerveMap := by
  subst e hS hT; rfl

/-- Forward rigid inclusions commute with the grade and support transports. -/
theorem rigMap_incl_cast {G : NatGrade (Fin (n + 1)) 0} {J : JJ n → ℕ} (e : G = extGrade J)
    {S T S' T' : RigidSubset (Fin (n + 1)) 0} (hS : S = S') (hT : T = T') (h : S.carrier ⊆ T.carrier)
    (h' : S'.carrier ⊆ T'.carrier) :
    (rigMap (toFixedSmash hC hpt) G (incl h)).nerveMap ≫ (frCastF hC hpt e T).nerveMap ≫
        (frCast2 hC hpt (rfl : J = J) hT).nerveMap =
      (frCastF hC hpt e S).nerveMap ≫ (frCast2 hC hpt (rfl : J = J) hS).nerveMap ≫
        (rigMap (toFixedSmash hC hpt) (extGrade J) (incl h')).nerveMap := by
  subst e hS hT; rfl

end CastNat

/-- **The May side of the `GL` bridge at `(I, S)`.** -/
def glPsi (n : ℕ) (I : Vec n) (S : RS n) :
    ((mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.sec n I).obj S ⟶
      diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n I S)) :=
  sdiag.map (frCastF realizedDGL_constSym realizedDGL_pointedLabels (toNG_eq_extGrade I) S).nerveMap ≫
    sdiag.map (frCast2 realizedDGL_constSym realizedDGL_pointedLabels (rfl : gradeOf (vecI I) = gradeOf (vecI I))
      (up_nz S).symm).nerveMap ≫
      psiSec dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels (vecI I)
        (fun _ _ => realizedDGL_vui _) (up (nz S.carrier)) (whY_realizedDGL n _) (whM_realizedDGL n _)

/-- **The section maps of the `GL` bridge.** -/
def glSec (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) (S : RS n) :
    ((rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels)).X.sec n I).obj S ⟶
      ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S :=
  SSet.uliftFunctor.{1, 0}.map (glPsi n I S ≫ glMayToTop n I S) ≫
    collπ (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) _

variable {n : ℕ} (I : Vec n)

/-- **`glPsi` is natural for rigid retractions.** -/
theorem glPsi_retr {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    ((mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.sec n I).map (retr h) ≫ glPsi n I T =
      glPsi n I S ≫ (realLower dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
        realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _) (nz T.carrier)
        (nz S.carrier)).singNerveMap := by
  have c := congrArg sdiag.map (rigMap_retr_cast realizedDGL_constSym realizedDGL_pointedLabels
    (J := gradeOf (vecI I)) (toNG_eq_extGrade I) (up_nz S).symm (up_nz T).symm h (up_subset (nz_mono h)))
  simp only [Functor.map_comp] at c
  have p := psiSec_lower dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels (vecI I)
    (fun _ _ => realizedDGL_vui _) (whY_realizedDGL n _) (whM_realizedDGL n _) (nz_mono h)
  refine ((reassoc_of% c) _).trans ?_
  exact congrArg (fun z => sdiag.map (frCastF realizedDGL_constSym realizedDGL_pointedLabels
      (toNG_eq_extGrade I) S).nerveMap ≫ sdiag.map (frCast2 realizedDGL_constSym realizedDGL_pointedLabels
      (rfl : gradeOf (vecI I) = gradeOf (vecI I)) (up_nz S).symm).nerveMap ≫ z) p

/-- **`glPsi` is natural for rigid inclusions.** -/
theorem glPsi_incl {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    ((mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.sec n I).map (incl h) ≫ glPsi n I T =
      glPsi n I S ≫ (realRaise dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
        realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _) (nz_mono h)).singNerveMap := by
  have c := congrArg sdiag.map (rigMap_incl_cast realizedDGL_constSym realizedDGL_pointedLabels
    (J := gradeOf (vecI I)) (toNG_eq_extGrade I) (up_nz S).symm (up_nz T).symm h (up_subset (nz_mono h)))
  simp only [Functor.map_comp] at c
  have p := psiSec_raise dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels (vecI I)
    (fun _ _ => realizedDGL_vui _) (whY_realizedDGL n _) (whM_realizedDGL n _) (nz_mono h)
  refine ((reassoc_of% c) _).trans ?_
  exact congrArg (fun z => sdiag.map (frCastF realizedDGL_constSym realizedDGL_pointedLabels
      (toNG_eq_extGrade I) S).nerveMap ≫ sdiag.map (frCast2 realizedDGL_constSym realizedDGL_pointedLabels
      (rfl : gradeOf (vecI I) = gradeOf (vecI I)) (up_nz S).symm).nerveMap ≫ z) p

/-- A rigid morphism is its retraction onto its support followed by the inclusion of the support. -/
theorem rs_hom_factor {S T : RS n} (g : S ⟶ T) :
    g = (retr (T := (⟨g.supp, g.base_mem⟩ : RS n)) g.le_src) ≫ incl (S := (⟨g.supp, g.base_mem⟩ : RS n)) g.le_tgt :=
  RigidSubset.Hom.ext (Finset.inter_self _).symm

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

theorem glSec_retr {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    ((rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels)).X.sec n I).map (retr h) ≫
        glSec eT n I T =
      glSec eT n I S ≫ ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).map (retr h) := by
  have k : ((mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.sec n I).map (retr h) ≫
      glPsi n I T ≫ glMayToTop n I T = (glPsi n I S ≫ glMayToTop n I S) ≫ (WtopGL n I).map (retr h) :=
    ((reassoc_of% glPsi_retr I h) (glMayToTop n I T)).trans
      ((congrArg (glPsi n I S ≫ ·) (glMayToTop_lower I h).symm).trans (Category.assoc _ _ _).symm)
  show SSet.uliftFunctor.{1, 0}.map _ ≫ SSet.uliftFunctor.{1, 0}.map (glPsi n I T ≫ glMayToTop n I T) ≫
      collπ _ _ = (SSet.uliftFunctor.{1, 0}.map (glPsi n I S ≫ glMayToTop n I S) ≫ collπ _ _) ≫
      (collapseF _).map (SSet.uliftFunctor.{1, 0}.map ((WtopGL n I).map (retr h)))
  rw [← Category.assoc, ← Functor.map_comp, k, Functor.map_comp, Category.assoc]
  exact (congrArg (SSet.uliftFunctor.{1, 0}.map (glPsi n I S ≫ glMayToTop n I S) ≫ ·)
    (collπ_natural _ _)).trans (Category.assoc _ _ _).symm

theorem glSec_incl {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    ((rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels)).X.sec n I).map (incl h) ≫
        glSec eT n I T =
      glSec eT n I S ≫ ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).map (incl h) := by
  have k : ((mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.sec n I).map (incl h) ≫
      glPsi n I T ≫ glMayToTop n I T = (glPsi n I S ≫ glMayToTop n I S) ≫ (WtopGL n I).map (incl h) :=
    ((reassoc_of% glPsi_incl I h) (glMayToTop n I T)).trans
      ((congrArg (glPsi n I S ≫ ·) (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayToTop_raise I h).symm).trans (Category.assoc _ _ _).symm)
  show SSet.uliftFunctor.{1, 0}.map _ ≫ SSet.uliftFunctor.{1, 0}.map (glPsi n I T ≫ glMayToTop n I T) ≫
      collπ _ _ = (SSet.uliftFunctor.{1, 0}.map (glPsi n I S ≫ glMayToTop n I S) ≫ collπ _ _) ≫
      (collapseF _).map (SSet.uliftFunctor.{1, 0}.map ((WtopGL n I).map (incl h)))
  rw [← Category.assoc, ← Functor.map_comp, k, Functor.map_comp, Category.assoc]
  exact (congrArg (SSet.uliftFunctor.{1, 0}.map (glPsi n I S ≫ glMayToTop n I S) ≫ ·)
    (collπ_natural _ _)).trans (Category.assoc _ _ _).symm

/-- **The `GL` bridge section maps are natural for every rigid map** (`hnat` of `rigSHomOfSec`). -/
theorem glSec_natural {S T : RS n} (g : S ⟶ T) :
    ((rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels)).X.sec n I).map g ≫
        glSec eT n I T =
      glSec eT n I S ≫ ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).map g := by
  rw [rs_hom_factor g, Functor.map_comp, Functor.map_comp, Category.assoc, glSec_incl, ← Category.assoc,
    glSec_retr, Category.assoc]

end StableAdams.ArithmeticFractureSquare.Coherent
