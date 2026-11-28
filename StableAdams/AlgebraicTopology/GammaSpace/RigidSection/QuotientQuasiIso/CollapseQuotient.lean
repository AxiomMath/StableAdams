module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.QuotientUnit
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Union
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.QuotientQuasiIso.FiniteUnion
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.RigidQuotientQuasiIso

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {G G' : GradedGamma.{w}} {X : RigS G} {Y : RigS G'}
  {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

theorem quasiIso_rQuot_map_of_sections (φ : X.sec m I ⟶ Y.sec m I)
    (q : rQuot X d I U ⟶ rQuot Y d I U)
    (hqE : rQuotMap X d I U ≫ q = φ.app U ≫ rQuotMap Y d I U)
    (hqB : rQuotSec X d I U ≫ q = φ.app (zeroRS m) ≫ rQuotSec Y d I U)
    (hφ : ∀ V : RS m, V.carrier ⊆ U.carrier →
      QuasiIso (SSet.chainComplexMap (φ.app V) R)) :
    QuasiIso (SSet.chainComplexMap q R) := by
  obtain ⟨hL, qL⟩ := quasiIsoOn_rUnion R d I U φ hφ
  refine quasiIso_chainComplexMap_of_isPushout R
    (IsPushout.of_hasPushout (rUnion X d I U).ι (rUnionRetr X d I U))
    (IsPushout.of_hasPushout (rUnion Y d I U).ι (rUnionRetr Y d I U))
    (rest (φ.app U) hL) (φ.app U) (φ.app (zeroRS m)) q
    (rest_ι _ _).symm ?_ hqE hqB qL (hφ U subset_rfl)
    (hφ (zeroRS m) (zeroRS_le m U))
  change ((rUnion X d I U).ι ≫ rretr X I U) ≫ φ.app (zeroRS m) =
    rest (φ.app U) hL ≫ ((rUnion Y d I U).ι ≫ rretr Y I U)
  rw [Category.assoc, φ.naturality (retr (zeroRS_le m U)),
    ← Category.assoc, ← rest_ι, Category.assoc]

theorem quasiIso_rQuotUnit (p : ℕ) [Fact p.Prime] (A : RigSObj.{w})
    (hη : ∀ V : RS m, V.carrier ⊆ U.carrier →
      QuasiIso (SSet.chainComplexMap ((ηFS p).app ((A.X.sec m I).obj V)) R)) :
    QuasiIso (SSet.chainComplexMap (rQuotUnit p A d I U) R) := by
  let φ : A.X.sec m I ⟶ (componentwisePLocalization p A).X.sec m I :=
    { app := fun V ↦ (ηFS p).app ((A.X.sec m I).obj V)
      naturality := fun _ _ f ↦ ηFS_nat p ((A.X.sec m I).map f) }
  exact quasiIso_rQuot_map_of_sections R d I U φ (rQuotUnit p A d I U)
    (quotMap_rQuotUnit p A d I U) (quotSec_rQuotUnit p A d I U) hη

theorem quasiIso_plQuotCmp_of_unit (p : ℕ) [Fact p.Prime] (A : RigSObj.{w})
    (hη : ∀ V : RS m, V.carrier ⊆ U.carrier →
      QuasiIso (SSet.chainComplexMap ((ηFS p).app ((A.X.sec m I).obj V)) R))
    (hQ : QuasiIso
      (SSet.chainComplexMap ((ηFS p).app (rQuot A.X d I U)) R)) :
    QuasiIso (SSet.chainComplexMap (plQuotCmp p A d I U) R) := by
  have hU := quasiIso_rQuotUnit R d I U p A hη
  let F := (SSet.chainComplexFunctor C).obj R
  have hcomp : QuasiIso (F.map (rQuotUnit p A d I U) ≫
      F.map (plQuotCmp p A d I U)) := by
    rw [← Functor.map_comp, rQuotUnit_cmp]
    exact hQ
  exact _root_.quasiIso_of_comp_left
    (F.map (rQuotUnit p A d I U)) (F.map (plQuotCmp p A d I U))

end StableAdams.RigidQuotientQuasiIso
