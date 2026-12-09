module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.Coordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.ActionNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial operators of the analytic rigid nerves in coordinates

* `ptEIso`: the underlying simplicial set of the analytic points of a simplicial `ℂ`-scheme is its simplicial set of
  unit-object points.
* `anRigPtsIso`: hence the underlying simplicial set of the analytic rigid nerve `D_J^S(ℂ)^{an}` of
  the `ℂ`-form is the diagonal nerve of the point action at `T = 𝟙_` (degree `s`:
  `Pt(O_{J,S,s}) × Pt(K_J)^s`, operators the nerve formulas of the actual point action), compatibly
  with the coordinate homeomorphism (`anRigPtsIso_hom_app`); so the analytic simplicial space
  carries the nerve operators in the product topology.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- **Analytic points are maps from the unit**, naturally: the underlying simplicial set of the analytic points
of a simplicial `ℂ`-scheme is its unit-object points. -/
def ptEIso (X : SimplicialObject (Over SpecC)) :
    X ⋙ ptFunctor ⋙ forget TopCat ≅ X ⋙ coyoneda.obj (op (𝟙_ (Over SpecC))) :=
  NatIso.ofComponents (fun s => (ptE (X.obj s)).toIso) fun α => by
    ext x
    exact Over.OverMorphism.ext rfl

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The underlying simplicial set of the analytic rigid nerve is the diagonal nerve of the unit-object points**
(`diagPtsIso` at `T = 𝟙_`): degree `s` is `Pt(O_{J,S,s}) × Pt(K_J)^s` with the nerve operators of the
point action. -/
def anRigPtsIso :
    rigN fixedSN J S ⋙ ptFunctor ⋙ forget TopCat ≅ ptDiag (ptsData (actSimp fixedSN J S) (𝟙_ (Over SpecC))) :=
  ptEIso _ ≪≫ diagPtsIso _ _

/-- The identification agrees with the coordinate homeomorphism `nervePtHomeo`. -/
theorem anRigPtsIso_hom_app (s : SimplexCategoryᵒᵖ) (x : Pt ((rigN fixedSN J S).obj s).hom) :
    (anRigPtsIso J S).hom.app s x =
      (ptE _ (nervePtHomeo J S s x).1, fun k => ptE _ ((nervePtHomeo J S s x).2 k)) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · exact (ptE_symm_apply _).symm
  · change _ = ptE _ ((nervePtHomeo J S s x).2 k)
    rw [nervePtHomeo_snd]
    exact (ptE_symm_apply _).symm

end StableAdams.ArithmeticFractureSquare.PointNerve
