module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.EuclideanSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.WeakEquivalenceIso
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive unary geometric GL fibre

In unary rank (m+1), the fibre of the GL row has one active coordinate.
Use the compactified complex representation and its Euclidean sphere
homeomorphism to compute the top normalized singular homology.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar TauCeti
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section
set_option maxHeartbeats 1500000

universe u

namespace StableAdams.RankOneFiberDegree

/-- Singular homology is invariant along a zigzag of weak equivalences. -/
def topWE_singularHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {A B : TopCat.{u}} (h : TopWE A B) :
    NH R k (TopCat.toSSet.obj A) ≅ NH R k (TopCat.toSSet.obj B) := by
  apply Classical.choice
  induction h with
  | rel A B hr =>
    obtain ⟨g, hg⟩ := hr
    exact ⟨weakSingularHomologyIso R k (TopCat.ofHom g) hg⟩
  | refl A => exact ⟨Iso.refl _⟩
  | symm A B _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.symm⟩
  | trans A B C _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁ ≪≫ e₂⟩

private def unaryProductCoordinate (r : ℕ) :
    FibX 1 (fun _ => r + 1) Finset.univ ≃ₜ CS (Fin (r + 1)) where
  toFun z := (z 0).val
  invFun z := fun _ => ⟨z, by simp only [Finset.mem_univ, decide_true, sphSet, ite_true]; exact Set.mem_univ _⟩
  left_inv z := by
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    change Continuous (fun z : FibX 1 (fun _ => r + 1) Finset.univ => ((z 0).val : SphT (r + 1)))
    exact continuous_subtype_val.comp (continuous_apply 0)
  continuous_invFun := continuous_pi fun _ => continuous_id.subtype_mk _

private def unaryActualProductCoordinate (m : ℕ) :
    FibX 1 (Iv (positiveAnalyticUnaryGrade m)) (Sv rankOneSupport) ≃ₜ CS (Fin (m + 1)) := by
  have h : Iv (positiveAnalyticUnaryGrade m) = fun _ : Fin 1 => m + 1 :=
    positiveAnalyticUnaryGrade_vecI m
  rw [h, rankOneSupport_Sv]
  exact unaryProductCoordinate m

/-- The geometric GL fibre in positive unary rank is the sphere of real
dimension twice that rank. -/
def positiveUnaryGLFibreSphereHomeomorph (m : ℕ) :
    glFib (positiveAnalyticUnaryGrade m) rankOneSupport ≃ₜ TopCat.sphere.{1} (2 * (m + 1)) := by
  let e : CS (Fin (m + 1)) ≃ₜ Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (2 * (m + 1) + 1))) 1 := by
    let h : 2 * Fintype.card (Fin (m + 1)) + 1 = 2 * (m + 1) + 1 :=
      congrArg (fun n => 2 * n + 1) (Fintype.card_fin (m + 1))
    exact (csHomeo (Fin (m + 1))).trans
      (StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.unitSphereHomeomorphOfLinearIsometryEquiv
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)))
  exact Homeomorph.ulift.trans ((unaryActualProductCoordinate m).trans
    (e.trans ((LocalizedSphereDegree.uHomeo.{1} (2 * (m + 1))).trans
      (diskBoundaryHomeomorph (2 * (m + 1) + 1)).symm)))

/-- The geometric GL fibre has one copy of the coefficient ring in its
top singular homology. -/
def positiveUnaryGLFibreTopHomologyIso (R : Type 1) [CommRing R] (m : ℕ) :
    NH R (2 * (m + 1)) (TopCat.toSSet.obj (glFib (positiveAnalyticUnaryGrade m) rankOneSupport)) ≅
      ModuleCat.of R R := by
  let d := 2 * m + 1
  let X := TopCat.sphere.{1} (2 * (m + 1))
  let e := positiveUnaryGLFibreSphereHomeomorph m
  let norm := asIso (HomologicalComplex.homologyMap
    ((TopCat.toSSet.obj X).toNormalizedChainComplex (ModuleCat.of R R)) (2 * (m + 1)))
  have h : 2 * (m + 1) = d + 1 := by dsimp [d]; omega
  have red :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{1} R) (2 * (m + 1))).obj
        (ModuleCat.of R R)).obj X ≅ ModuleCat.of R R := by
    dsimp [X]
    rw [h]
    exact ((reducedSingularHomologySuccIso (ModuleCat.of R R) d).app _).symm ≪≫
      reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (d + 1)
  let f : glFib (positiveAnalyticUnaryGrade m) rankOneSupport ⟶ X :=
    TopCat.ofHom ⟨e, e.continuous⟩
  have hw : IsCubicalWeakEquivalence f.hom := isCubicalWeakEquivalence_homeomorph e
  exact weakSingularHomologyIso R _ f hw ≪≫ norm.symm ≪≫ red

end StableAdams.RankOneFiberDegree
