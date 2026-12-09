module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.ColumnwiseReduction
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Kification
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.TorusPowerCovering
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.UnitChart
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Additivity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev columnCoefficients := ModuleCat.of ℚ ℚ

private theorem finPower_rat_homology {U : TopCat.{0}} (D : AnalyticUnitChart U)
    (k : ℕ) (hk : 0 < k) (r : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (D.finPower k)) columnCoefficients r) := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let F := (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) r).obj columnCoefficients
  let X (l : D.Label) : TopCat.{0} := TopCat.of (Fin (D.dimension l) → ℂˣ)
  let V := TopCat.of (Σ l, X l)
  let P : V ⟶ V := D.finPower k
  let p (l : D.Label) : X l ⟶ X l := projTop (analytic_power_quotient_cover (D.dimension l) k)
  let ι (l : D.Label) : F.obj (X l) ⟶ F.obj V := F.map (TopCat.sigmaι X l)
  let f (l : D.Label) : F.obj (X l) ⟶ F.obj (X l) := F.map (p l)
  let c : Cofan (fun l ↦ F.obj (X l)) := Cofan.mk (F.obj V) ι
  have hc : IsColimit c :=
    TauCeti.isColimitCofanSingularHomology
      X (ModuleCat.{0} ℚ) columnCoefficients r
  have hleg (l : D.Label) : ι l ≫ F.map P = f l ≫ ι l := by
    have htop : TopCat.sigmaι X l ≫ P = p l ≫ TopCat.sigmaι X l := by
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      change (⟨l, fun i ↦ x i ^ k⟩ : Σ j, X j) = ⟨l, p l x⟩
      exact congrArg (Sigma.mk l) (funext fun i ↦
        (analytic_power_quotient_proj_apply (D.dimension l) k x i).symm)
    change F.map (TopCat.sigmaι X l) ≫ F.map P = F.map (p l) ≫ F.map (TopCat.sigmaι X l)
    simpa only [F.map_comp] using congrArg (fun g : X l ⟶ V ↦ F.map g) htop
  letI : ∀ l, IsIso (f l) := fun l ↦ by
    letI : Fintype ((powMonoidHom (α := Fin (D.dimension l) → ℂˣ) k).ker) :=
      Fintype.ofFinite _
    change IsIso (SSet.homologyMap (TopCat.toSSet.map (p l)) columnCoefficients r)
    exact original_power_quotient_projection_ratHomology
      (analytic_power_quotient_cover (D.dimension l) k) r
      (analytic_power_deck_rat_homology (D.dimension l) k r)
  let g : F.obj V ⟶ F.obj V := Cofan.IsColimit.desc hc (fun l ↦ inv (f l) ≫ ι l)
  have hg (l : D.Label) : ι l ≫ g = inv (f l) ≫ ι l :=
    Cofan.IsColimit.fac hc (fun l ↦ inv (f l) ≫ ι l) l
  change IsIso (F.map P)
  refine ⟨⟨g, ?_, ?_⟩⟩
  · refine Cofan.IsColimit.hom_ext hc _ _ fun l ↦ ?_
    change ι l ≫ (F.map P ≫ g) = ι l ≫ 𝟙 _
    calc
      ι l ≫ (F.map P ≫ g) = f l ≫ (ι l ≫ g) := by
        rw [← Category.assoc, hleg, Category.assoc]
      _ = (f l ≫ inv (f l)) ≫ ι l := by rw [hg, Category.assoc]
      _ = ι l ≫ 𝟙 _ := by simp
  · refine Cofan.IsColimit.hom_ext hc _ _ fun l ↦ ?_
    change ι l ≫ (g ≫ F.map P) = ι l ≫ 𝟙 _
    calc
      ι l ≫ (g ≫ F.map P) = inv (f l) ≫ (ι l ≫ F.map P) := by
        rw [← Category.assoc, hg, Category.assoc]
      _ = (inv (f l) ≫ f l) ≫ ι l := by rw [hleg, Category.assoc]
      _ = ι l ≫ 𝟙 _ := by simp

/-- The literal outer-degree analytic power map is an isomorphism on rational homology. -/
theorem original_analytic_power_columnwise (k : ℕ) (hk : 0 < k) :
    OriginalAnalyticPowerColumnwise k hk := by
  intro n J T a r
  let U : TopCat.{0} := (topDiag (anAct J T)).obj (op ⦋a⦌)
  let D : AnalyticUnitChart U := AnalyticUnitChart.nerve J T (op ⦋a⦌)
  let V : TopCat.{0} := TopCat.of (Σ l, Fin (D.dimension l) → ℂˣ)
  let e : U ≅ V := TopCat.isoOfHomeo D.finHomeo
  let P : V ⟶ V := D.finPower k
  let f : U ⟶ U := (psiAnTop k hk J T).app (op ⦋a⦌)
  have hs : f ≫ e.hom = e.hom ≫ P :=
    ConcreteCategory.hom_ext _ _ fun x ↦ D.fin_law k (AnalyticUnitChart.nerve_law J T _ k hk x)
  let F := (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) r).obj columnCoefficients
  haveI : IsIso (F.map P) := finPower_rat_homology D k hk r
  haveI : IsIso (F.map f ≫ F.map e.hom) := by
    rw [← F.map_comp, hs, F.map_comp]
    infer_instance
  change IsIso (F.map f)
  exact IsIso.of_isIso_comp_right (F.map f) (F.map e.hom)

end StableAdams.SectionedFibrationClassification.CBar
