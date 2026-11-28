module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.TopologicalAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SimplicialOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic rigid nerve space is the nerve space of the analytic point action

`anAct J S` is the continuous simplicial action of the topological group `K_J(ℂ)^{an}`
(`ptTopologicalGroup`) on the analytic simplicial space of `O_{J,S}` of the `ℂ`-form, by the analytic points of the
actual action `actIS` (continuity: `continuous_ptBin`; simplicial equivariance from `ptsData`).
The coordinate homeomorphisms `nervePtHomeo` are natural for the simplicial operators
(`nervePtHomeo_natural`, through `anRigPtsIso` and the bijective coordinate functor `anCoordE`), so the
analytic rigid nerve space is the nerve space of this action: `anRigTopIso : D_J^S(ℂ)^{an} ≅ topDiag (anAct J S)`.
Generic helpers `topDiag_map_apply`, `natTop_apply` avoid expensive unfolding at the scheme-valued instances.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

section generic

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

lemma topDiag_map_apply (A : TopSimpAct X H) {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (p : (topDiag A).obj s) :
    (topDiag A).map α p = (ptDiag A.D).map α p := rfl

lemma natTop_apply {C : Type*} [Category C] (F : C ⥤ TopCat.{0}) {G : C ⥤ Type} (e : F ⋙ forget TopCat ⟶ G)
    {s t : C} (α : s ⟶ t) (x : F.obj s) : e.app t (F.map α x) = G.map α (e.app s x) :=
  ConcreteCategory.congr_hom (e.naturality α) x

end generic

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The analytic point action of `K_J(ℂ)` on `O_{J,S}(ℂ)` in degree `s`. -/
def anActData (s : SimplexCategoryᵒᵖ) : RightActData (Pt (fixedSN.OIS J s S).hom) (Pt (fixedSN.KI J).hom) where
  act o g := (ptE _).symm (lift (ptE _ o) (ptE _ g) ≫ (fixedSN.actIS J s S).act)
  act_one o := by
    rw [ptHomEquiv_one, (fixedSN.actIS J s S).act_one, Equiv.symm_apply_apply]
  act_mul o g h := by
    rw [ptE_symm_apply, ptHomEquiv_mul]
    exact congrArg _ (((fixedSN.actIS J s S).pts (𝟙_ (Over SpecC))).act_mul _ _ _)

/-- **The continuous simplicial analytic point action** on the analytic simplicial space of `O_{J,S}`. -/
def anAct : TopSimpAct (OIsimp fixedSN J S ⋙ ptFunctor) (Pt (fixedSN.KI J).hom) where
  D :=
    { act := fun s => anActData J S s
      equivariant := fun α x g => by
        apply (ptE _).injective
        have h := (ptsData (actSimp fixedSN J S) (𝟙_ (Over SpecC))).equivariant α (ptE _ x) (ptE _ g)
        change ptE _ ((ptE _).symm (lift (ptE _ x) (ptE _ g) ≫ (fixedSN.actIS J _ S).act)) ≫ fixedSN.OISmap J S α =
          ptE _ ((ptE _).symm (lift (ptE _ x ≫ fixedSN.OISmap J S α) (ptE _ g) ≫ (fixedSN.actIS J _ S).act))
        rw [ptE_symm_apply, ptE_symm_apply]
        exact h }
  cont s := continuous_ptBin _

/-- The point coordinate functor from the analytic action to the unit-point action (`ptE` on objects and labels). -/
def anCoordE : SimpCoord (anAct J S).D (ptsData (actSimp fixedSN J S) (𝟙_ (Over SpecC))) where
  Φ _ :=
    { F := fun o => ptE _ o
      L := fun _ g => ptE _ g
      tgt := fun _ _ => ptE_symm_apply _
      one := fun _ => ptHomEquiv_one _
      mul := fun _ _ _ => ptHomEquiv_mul _ _ _ }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

theorem isIso_anCoordE : IsIso (anCoordE J S).ptDiagHom :=
  isIso_ptDiagHom_of_bijective _ (ptE _) (ptE _).bijective (fun _ => (ptE _).bijective) (fun _ _ _ => rfl)

lemma anRigPtsIso_eq (s : SimplexCategoryᵒᵖ) (x : Pt ((rigN fixedSN J S).obj s).hom) :
    (anRigPtsIso J S).hom.app s x = (anCoordE J S).ptDiagHom.app s (nervePtHomeo J S s x) :=
  anRigPtsIso_hom_app J S s x

lemma anCoordE_injective (t : SimplexCategoryᵒᵖ) :
    Function.Injective ((anCoordE J S).ptDiagHom.app t) := by
  have := isIso_anCoordE J S
  exact ((isIso_iff_bijective _).mp (inferInstance : IsIso ((anCoordE J S).ptDiagHom.app t))).1

/-- **Naturality of the coordinate homeomorphisms**: the simplicial operators of the analytic rigid nerve are the nerve
operators of the analytic point action. -/
theorem nervePtHomeo_natural {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (x : Pt ((rigN fixedSN J S).obj s).hom) :
    nervePtHomeo J S t ((rigN fixedSN J S ⋙ ptFunctor).map α x) =
      (topDiag (anAct J S)).map α (nervePtHomeo J S s x) := by
  refine Eq.trans ?_ (topDiag_map_apply (anAct J S) α (nervePtHomeo J S s x)).symm
  apply anCoordE_injective J S t
  refine (anRigPtsIso_eq J S t _).symm.trans ?_
  refine (natTop_apply (rigN fixedSN J S ⋙ ptFunctor) (anRigPtsIso J S).hom α x).trans ?_
  refine (congrArg _ (anRigPtsIso_eq J S s x)).trans ?_
  exact (ConcreteCategory.congr_hom ((anCoordE J S).ptDiagHom.naturality α) _).symm

/-- **The analytic rigid nerve space of the `ℂ`-form is the nerve space of the analytic point action.** -/
def anRigTopIso : rigN fixedSN J S ⋙ ptFunctor ≅ topDiag (anAct J S) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (nervePtHomeo J S s))
    fun α => ConcreteCategory.hom_ext _ _ fun x => nervePtHomeo_natural J S α x

end StableAdams.ArithmeticFractureSquare.PointNerve
