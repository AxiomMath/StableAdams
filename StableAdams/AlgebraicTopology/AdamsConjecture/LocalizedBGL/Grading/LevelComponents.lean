module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Components
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.AlgebraicTopology.GammaSpace.Graded.ComponentRank
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.FinitePowerPi1
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.FiberRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Components
import StableAdams.AlgebraicTopology.GammaSpace.Graded.FiberwiseSegal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grading components at every special Γ-level

The actual component Segal maps identify every level's components with its grade
vectors. Each grading fibre is connected, without making the whole level connected.
-/

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Component grading commutes with the literal Γ-action. -/
theorem gradingComponent_act (G : GradedGamma.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (a : (G.E.level m).π₀) :
    gradingComponent G n (G.E.piZeroAct d a) =
      MonoidGamma.push d (gradingComponent G m a) := by
  induction a with | mk x => exact G.grade_act d (op ⦋0⦌) x

/-- Injective one-factor grading and actual specialness give injective grading at every level. -/
theorem special_gradingComponent_injective (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (h : Function.Injective (gradingComponent G 1)) (n : ℕ) :
    Function.Injective (gradingComponent G n) := by
  intro a b hab
  apply (GammaSpace.piZeroSegal_bijective hG n).injective
  funext i
  apply h
  exact (gradingComponent_act G (FinPt.proj n i) a).trans
    ((congrArg (MonoidGamma.push (FinPt.proj n i)) hab).trans
      (gradingComponent_act G (FinPt.proj n i) b).symm)

/-- Surjective one-factor grading and actual specialness realize every grade vector. -/
theorem special_gradingComponent_surjective (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (h : Function.Surjective (gradingComponent G 1)) (n : ℕ) :
    Function.Surjective (gradingComponent G n) := by
  classical
  intro I
  let c : Fin n → (G.E.level 1).π₀ := fun i => (h (vcoord I i)).choose
  obtain ⟨a, ha⟩ := (GammaSpace.piZeroSegal_bijective hG n).surjective c
  refine ⟨a, vec_ext_vcoord fun i => ?_⟩
  exact (gradingComponent_act G (FinPt.proj n i) a).symm.trans
    ((congrArg (gradingComponent G 1) (congrFun ha i)).trans
      (h (vcoord I i)).choose_spec)

/-- Each grading-fibre inclusion is injective on actual simplicial components. -/
theorem gradingFiberIncl_piZero_injective (G : GradedGamma.{u}) (n : ℕ) (I : Vec n) :
    Function.Injective (SSet.mapπ₀ (gradingFiberIncl G n I)) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  let T : ULift.{u} (Vec n) → Type u :=
    fun J => SSet.toTop.obj (G.fiber n J.down)
  let e := TopCat.homeoOfIso (asIso (gradingRealizationMap G n))
  let ei : C(SSet.toTop.obj (G.E.level n), Σ J, T J) :=
    ⟨e.symm, e.symm.continuous⟩
  let r : C(SSet.toTop.obj (G.E.level n), SSet.toTop.obj (G.fiber n I)) :=
    (sigmaRetract (T := T) (ULift.up I) (RealizationPiZero.vertex x)).comp ei
  have hr : r.comp (SSet.toTop.map (gradingFiberIncl G n I)).hom =
      ContinuousMap.id (SSet.toTop.obj (G.fiber n I)) := by
    ext y
    have hy := gradingRealizationMap_apply G n (ULift.up I) y
    change sigmaRetract (T := T) (ULift.up I) (RealizationPiZero.vertex x)
      ((TopCat.homeoOfIso (asIso (gradingRealizationMap G n))).symm
        (SSet.toTop.map (gradingFiberIncl G n I) y)) = y
    rw [← hy]
    change sigmaRetract (T := T) (ULift.up I) (RealizationPiZero.vertex x)
      (e.symm (e ⟨ULift.up I, y⟩)) = y
    rw [e.symm_apply_apply]
    exact sigmaRetract_mk (T := T) (ULift.up I) (RealizationPiZero.vertex x) y
  apply (piZeroRealizationEquiv (G.fiber n I)).symm.injective
  have he := congrArg (fun z => zerothMap r
      ((piZeroRealizationEquiv (G.E.level n)).symm z)) hab
  simp only [piZeroRealizationEquiv_symm_naturality] at he
  rw [← Function.comp_apply (f := zerothMap r), ← zerothMap_comp, hr, zerothMap_id,
    Function.id_def, ← Function.comp_apply (f := zerothMap r), ← zerothMap_comp,
    hr, zerothMap_id, Function.id_def] at he
  exact he

/-- Injective component grading makes every actual fibre preconnected. -/
theorem gradingFiber_piZero_subsingleton (G : GradedGamma.{u}) (n : ℕ)
    (h : Function.Injective (gradingComponent G n)) (I : Vec n) :
    Subsingleton (G.fiber n I).π₀ := by
  constructor
  intro a b
  apply gradingFiberIncl_piZero_injective G n I
  apply h
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  exact x.property.trans y.property.symm

/-- Bijective component grading makes every actual fibre connected and inhabited. -/
theorem gradingFiber_isConnected (G : GradedGamma.{u}) (n : ℕ)
    (h : Function.Bijective (gradingComponent G n)) (I : Vec n) :
    (G.fiber n I).IsConnected := by
  obtain ⟨a, ha⟩ := h.surjective I
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  let _ : SSet.Nonempty (G.fiber n I) := ⟨⟨x, ha⟩⟩
  exact { toSubsingleton := gradingFiber_piZero_subsingleton G n h.injective I }

/-- Every actual localized GL zero-level component is classified by its entire grade vector. -/
theorem localizedGL_zero_allLevels_gradingComponent_bijective (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) :
    Function.Bijective (gradingComponent
      (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded n) :=
  ⟨special_gradingComponent_injective _ (localizedGL_zero_isSpecial p eT)
      (localizedGL_zero_gradingComponent_bijective p eT).injective n,
    special_gradingComponent_surjective _ (localizedGL_zero_isSpecial p eT)
      (localizedGL_zero_gradingComponent_bijective p eT).surjective n⟩

/-- Every grade fibre in every literal localized GL zero Γ-level is connected. -/
theorem localizedGL_zero_allLevels_fiber_isConnected (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber n I).IsConnected :=
  gradingFiber_isConnected _ n (localizedGL_zero_allLevels_gradingComponent_bijective p eT n) I

/-- Every grading fibre has trivial fundamental group at each of its actual realized points. -/
theorem localizedGL_zero_allLevels_fiber_piOne_subsingleton (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n)
    (x : SSet.toTop.obj
      ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber n I)) :
    Subsingleton (HomotopyGroup (Fin 1)
      (SSet.toTop.obj
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.fiber n I)) x) := by
  let _ : Subsingleton (HomotopyGroup (Fin 1)
      (SSet.toTop.obj
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded.E.level n))
      (SSet.toTop.map (gradingFiberIncl _ n I) x)) :=
    localizedGL_zero_allLevels_piOne_subsingleton p eT n
      (SSet.toTop.map (gradingFiberIncl _ n I) x)
  exact (gradingFiberIncl_homotopyGroup_bijective _ n I x 0).injective.subsingleton

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
