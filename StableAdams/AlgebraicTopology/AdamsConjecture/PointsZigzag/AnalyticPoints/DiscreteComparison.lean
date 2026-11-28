module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.RigidSection
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Discrete complex points of integral nerves and their analytic singular complexes

For a simplicial `ℤ`-scheme `X`, the `ℂ`-points `X(ℂ) = Hom_ℤ(Spec ℂ, X)` are the discrete complex points of the
base change `X_ℂ = X ×_{Spec ℤ} Spec ℂ` (`bcNat`, bijective in every degree: `bcNat_bijective`). Followed by
the constant-singular-simplex map `constSingular`, this gives the natural discrete-to-analytic comparison
`topNat : E0F ℂ ⟶ E0an`, where `E0an X = diag Sing P(X_ℂ)` uses the analytic topology. Through
`normRigSHom` it is a morphism `topRigS : rigSObjF ℂ ⟶ rigSObjAn` of Γ-spaces with rigid sections of the
`(S, N)` system, and `iotaTopRigS E = teichRigS E ≫ topRigS` is the topological Teichmüller arrow `ι^{top}`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The structure map `Spec ℂ ⟶ Spec ℤ`. -/
abbrev piZ : SpecC ⟶ ZB := toZB SpecC

/-- **Base change of simplicial `ℤ`-schemes to `ℂ`**, `X ↦ X ×_{Spec ℤ} Spec ℂ`. -/
abbrev bcC : (SimplexCategoryᵒᵖ ⥤ Over ZB) ⥤ SimplicialObject (Over SpecC) :=
  (Functor.whiskeringRight _ _ _).obj (Over.pullback piZ)

/-- The discrete complex points of the base change. -/
abbrev E0disc : CT.FullSubcategory ⥤ SSet.{0} := CT.ι ⋙ bcC ⋙ ptDiscFunctor

/-- **The analytic model**: the diagonal of the singular complexes of the analytic points of the base change. -/
abbrev E0an : CT.FullSubcategory ⥤ SSet.{0} := CT.ι ⋙ bcC ⋙ singBisimp ⋙ bisimplicialDiag

/-- A `ℂ`-point over `Spec ℤ` as a complex point of the base change. -/
def bcPt {Y : Over ZB} (x : TF ℂ ⟶ Y) : Pt ((Over.pullback piZ).obj Y).hom :=
  ⟨pullback.lift x.left (𝟙 SpecC) (toZB_eq _ _), pullback.lift_snd _ _ _⟩

lemma bcPt_map {Y Y' : Over ZB} (x : TF ℂ ⟶ Y) (f : Y ⟶ Y') :
    bcPt (x ≫ f) = Pt.map _ ((Over.pullback piZ).map f).left (Over.w _) (bcPt x) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp [bcPt, Pt.map]
  · simp [bcPt, Pt.map]

lemma bcPt_bijective (Y : Over ZB) : Function.Bijective (bcPt (Y := Y)) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have := congrArg (fun z => z.1 ≫ pullback.fst _ _) h
    simp only [bcPt, pullback.lift_fst] at this
    exact Over.OverMorphism.ext this
  · refine ⟨Over.homMk (z.1 ≫ pullback.fst _ _) (toZB_eq _ _), Subtype.ext ?_⟩
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · change pullback.lift _ (𝟙 SpecC) _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd]
      exact z.2.symm

/-- **The `ℂ`-points of an integral simplicial scheme are the discrete complex points of its base change**
(natural in every map). -/
def bcNat : E0F ℂ ⟶ E0disc where
  app X :=
    { app := fun s => TypeCat.ofHom fun x => bcPt x
      naturality := fun s s' α => by
        ext x
        exact bcPt_map x (X.obj.map α) }
  naturality X Y f := by
    ext s x
    exact bcPt_map x (f.hom.app s)

lemma bcNat_bijective (X : CT.FullSubcategory) (s : SimplexCategoryᵒᵖ) :
    Function.Bijective ((bcNat.app X).app s) := bcPt_bijective _

/-- **The discrete-to-analytic comparison of complex points** `X(ℂ)_disc ⟶ diag Sing X(ℂ)_an`
(constant singular simplices), natural in every map of simplicial `ℤ`-schemes. -/
def topNat : E0F ℂ ⟶ E0an := bcNat ≫ Functor.whiskerLeft (CT.ι ⋙ bcC) constSingular

/-- The vertex of the analytic model of the terminal nerve. -/
def eAn : (E0an.obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) := ((topNat.app _).app _) (eF ℂ)

/-- **The analytic Γ-space with rigid sections of the `(S, N)` system** (base change to `ℂ`, analytic points,
diagonal singular complexes). -/
abbrev rigSObjAn : RigSObj.{0} :=
  ⟨normGraded PZ CT hDT E0an hTT eAn, normRigS CT hDT E0an hTT eAn hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

end StableAdams.ArithmeticFractureSquare.PointNerve
