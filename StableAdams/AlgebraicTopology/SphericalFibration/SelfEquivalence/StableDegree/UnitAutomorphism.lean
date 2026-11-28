module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.CotensorEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IdentityFamily
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]
private abbrev A (n : ℕ) := PtTop.sing (commonRealPointed X n)
private abbrev B (n : ℕ) := ptCotensor (Δ[1] : SSet.{0}) (A X n)
private abbrev v₀ := SimplexCategory.δ (n := 0) 1
private abbrev v₁ := SimplexCategory.δ (n := 0) 0

private abbrev insert (D : PtSSet.{0}) := (unitorS0 D).hom ≫ smashSwap ptS0 D

private theorem insert_fold {C D : PtSSet.{0}} (f : C ⟶ D) :
    insert C ≫ smashMap f (𝟙 ptS0) ≫ rightUnitFold D = f := by
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  rfl

private def track {n : ℕ} (γ : C(simplexParameter 1, SM X (n+1))) : A X n ⟶ B X n :=
  cpP _ ≫ insert _ ≫ orderedAction (xs := [A X n])
    (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) [n+1]) ≫ maySingularPowerFamily X γ)

set_option backward.isDefEq.respectTransparency false in
private theorem track_vertex {n : ℕ} (γ : C(simplexParameter 1, SM X (n+1))) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    track X γ ≫ cotensorAtVertex v (A X n) =
      PtTop.singMap (nativeConstantLabelAtPoint X (γ (stdSimplex.map v.toOrderHom default))) := by
  let E := cotensorAtVertex v (A X n)
  let u := PtTop.singMap (nativeConstantLabelAtPoint X (γ (stdSimplex.map v.toOrderHom default)))
  let H := orderedAction (xs := [A X n])
    (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) [n+1]) ≫ maySingularPowerFamily X γ)
  have h := nativeOrderedAction_vertex (X := X) [n+1] γ v
  change H ≫ E = smashMap E (𝟙 ptS0) ≫ maySingularPowerFold (smallPointed X) [n+1] ≫ u at h
  rw [maySingularPowerFold_singleton] at h
  change (cpP _ ≫ insert _ ≫ H) ≫ E = u
  rw [Category.assoc, Category.assoc, h, ← Category.assoc (smashMap E _) _ u,
    ← Category.assoc (insert _) _ u]
  refine (congrArg (fun z => cpP (A X n) ≫ z ≫ u) (insert_fold E)).trans ?_
  rw [← Category.assoc]
  exact (congrArg (· ≫ u) (cotensorConstant_terminal (A X n) v)).trans (Category.id_comp u)

private abbrev F (p : ℕ) := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙
  symmetricSuspension ⋙ nativeQLoc p

theorem nativePositiveSuspendedLabel_Q_eq_of_joined (p : ℕ) {n : ℕ} {a b : SM X (n+1)}
    (h : Joined a b) :
    (nativeQLoc p).map (nativePositiveSuspendedLabel X a) =
      (nativeQLoc p).map (nativePositiveSuspendedLabel X b) := by
  obtain ⟨σ⟩ := h
  let γ : C(simplexParameter 1, SM X (n+1)) := σ.toContinuousMap.comp ⟨_, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hv₀ : γ (stdSimplex.map v₀.toOrderHom default) = a := by
    rw [LoopComparison.map_eq_vertex_of_forall (y := (0 : Fin 2)) (fun i => by fin_cases i; rfl)]
    change σ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = a
    rw [stdSimplexHomeomorphUnitInterval_zero, σ.source]
  have hv₁ : γ (stdSimplex.map v₁.toOrderHom default) = b := by
    rw [LoopComparison.map_eq_vertex_of_forall (y := (1 : Fin 2)) (fun i => by fin_cases i; rfl)]
    change σ (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = b
    rw [stdSimplexHomeomorphUnitInterval_one, σ.target]
  have e := nativeCofibrantCotensorAtVertex_Q_eq p (smallPointed X) (n+1) v₀ v₁
  change (F p).map (cotensorAtVertex v₀ (A X n)) = (F p).map (cotensorAtVertex v₁ (A X n)) at e
  have ht := congrArg ((F p).map (track X γ) ≫ ·) e
  rw [← Functor.map_comp, ← Functor.map_comp, track_vertex, track_vertex, hv₀, hv₁] at ht
  exact ht

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev S := singularLocalTwoSphere p
def originalMayLocalizedSuspendedUnit (u : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) :=
  (nativeQLoc p).map (nativePositiveSuspendedLabel (S p)
    ((originalMayPositiveLabelDegree_surjective p m u).choose))

theorem originalMayLocalizedSuspendedUnit_label (g : SM (S p) (m+1)) :
    originalMayLocalizedSuspendedUnit p m (originalMayPositiveLabelDegree p m g) =
      (nativeQLoc p).map (nativePositiveSuspendedLabel (S p) g) :=
  nativePositiveSuspendedLabel_Q_eq_of_joined _ p ((originalMayPositiveLabelDegree_joined_iff p m _ _).mpr
    (originalMayPositiveLabelDegree_surjective p m _).choose_spec)

private theorem constantLabel_mul {n : ℕ} (f g : SM X (n+1)) :
    nativeConstantLabelAtPoint X (f*g) = nativeConstantLabelAtPoint X f ≫ nativeConstantLabelAtPoint X g := by
  apply PtTop.hom_ext
  apply ContinuousMap.ext
  intro x
  change (nativeConstantLabelAtPoint X (f*g)).f x =
    (nativeConstantLabelAtPoint X g).f ((nativeConstantLabelAtPoint X f).f x)
  let e := smallPowerTensorHomeo X n
  exact congrArg (fun a => e (sv g a)) (e.symm_apply_apply (sv f (e.symm x))).symm

private theorem constantLabel_one (n : ℕ) : nativeConstantLabelAtPoint X (n := n) 1 = 𝟙 _ := by
  apply PtTop.hom_ext
  apply ContinuousMap.ext
  intro x
  rw [nativeConstantLabelAtPoint_read, sv_one]
  exact (smallPowerTensorHomeo X n).apply_symm_apply x

private abbrev Q (q : ℕ) := PtTop.singFunctor ⋙ F q

theorem originalMayLocalizedSuspendedUnit_one :
    originalMayLocalizedSuspendedUnit p m 1 = 𝟙 _ := by
  have h := originalMayLocalizedSuspendedUnit_label p m 1
  rw [map_one] at h
  refine h.trans ?_
  change (Q p).map (nativeConstantLabelAtPoint (S p) 1) = _
  rw [constantLabel_one]
  exact (Q p).map_id _

theorem originalMayLocalizedSuspendedUnit_mul (u v : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) :
    originalMayLocalizedSuspendedUnit p m (u*v) =
      originalMayLocalizedSuspendedUnit p m u ≫ originalMayLocalizedSuspendedUnit p m v := by
  obtain ⟨f,rfl⟩ := originalMayPositiveLabelDegree_surjective p m u
  obtain ⟨g,rfl⟩ := originalMayPositiveLabelDegree_surjective p m v
  rw [← map_mul, originalMayLocalizedSuspendedUnit_label, originalMayLocalizedSuspendedUnit_label,
    originalMayLocalizedSuspendedUnit_label]
  change (Q p).map (nativeConstantLabelAtPoint (S p) (f*g)) =
    (Q p).map (nativeConstantLabelAtPoint (S p) f) ≫ (Q p).map (nativeConstantLabelAtPoint (S p) g)
  rw [constantLabel_mul, Functor.map_comp]

private def unitIso (u : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ) : Aut ((nativeQLoc p).obj (asCofSpectrum (A (S p) m))) :=
  .of
    { hom := originalMayLocalizedSuspendedUnit p m u
      inv := originalMayLocalizedSuspendedUnit p m u⁻¹
      hom_inv_id := by
        rw [← originalMayLocalizedSuspendedUnit_mul, mul_inv_cancel, originalMayLocalizedSuspendedUnit_one]
      inv_hom_id := by
        rw [← originalMayLocalizedSuspendedUnit_mul, inv_mul_cancel, originalMayLocalizedSuspendedUnit_one] }

def originalMayLocalizedSuspendedUnitAut :
    (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ →* Aut ((nativeQLoc p).obj (asCofSpectrum (A (S p) m))) where
  toFun := unitIso p m
  map_one' := congrArg Aut.of (Iso.ext (originalMayLocalizedSuspendedUnit_one p m))
  map_mul' u v := by
    refine congrArg Aut.of (Iso.ext ?_)
    change originalMayLocalizedSuspendedUnit p m (u*v) =
      originalMayLocalizedSuspendedUnit p m v ≫ originalMayLocalizedSuspendedUnit p m u
    rw [mul_comm, originalMayLocalizedSuspendedUnit_mul]

theorem originalMayLocalizedSuspendedUnitAut_label (g : SM (S p) (m+1)) :
    (originalMayLocalizedSuspendedUnitAut p m (originalMayPositiveLabelDegree p m g)).asIso.hom =
      (nativeQLoc p).map (nativePositiveSuspendedLabel (S p) g) :=
  originalMayLocalizedSuspendedUnit_label p m g

end StableAdams.EvenPicardSpectrum.MayRectification
