module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IdentityFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.SimplexEvaluation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.RightUnit
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Multiplicativity of the native power operators in the family of self-equivalences

The pointwise product `g * h` of two continuous families in the monoid `SM X n` acts by *first*
`g`, *then* `h` (`sv (f * g) x = sv g (sv f x)`).  There is no `Mul` instance on
`C(simplexParameter q, SM X n)` (no `ContinuousMul (SM X n)` instance), so products of families
are expressed by a third family `gh` with `∀ u, gh u = g u * h u`.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-! ### Post-composition of a cotensor with a parametrized family -/

section Pointed

variable {L : SSet.{0}} {B C D : PtSSet.{0}}

/-- Evaluate a point of the cotensor at the parameter, then apply the family at that parameter. -/
def familyPostEvaluation (H : smash (plus.obj L) C ⟶ D) :
    smash (plus.obj L) (ptCotensor L C) ⟶ D where
  app U := PointedSmash.lift
    (fun t f ↦ (H.app U).toFun (PointedSmash.mk t ((evalAt U t).toFun f)))
    (fun _ ↦ by rw [PointedSmash.mk_point_left]; exact (H.app U).map_point)
    (fun t ↦ by rw [(evalAt U t).map_point, PointedSmash.mk_point_right]; exact (H.app U).map_point)
  naturality {U V} θ := PointedSmash.hom_ext fun t f ↦ by
    change (H.app V).toFun (PointedSmash.mk (((plus.obj L).map θ).toFun t)
      ((evalAt V (((plus.obj L).map θ).toFun t)).toFun (((ptCotensor L C).map θ).toFun f))) =
      (D.map θ).toFun ((H.app U).toFun (PointedSmash.mk t ((evalAt U t).toFun f)))
    rw [evalAt_natural θ, ← app_naturality_toFun H θ]
    rfl

/-- **The action of a parametrized family `H : L₊ ∧ C ⟶ D` on the cotensor**: a point `f` of
`C^L` goes to `t ↦ H (t, f t)`. -/
def cotensorPostAction (H : smash (plus.obj L) C ⟶ D) : ptCotensor L C ⟶ ptCotensor L D :=
  curryEquiv (familyPostEvaluation H)

theorem cotensorPostAction_apply (H : smash (plus.obj L) C ⟶ D)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U) (f : (ptCotensor L C).obj U) :
    ((((cotensorPostAction H).app U).toFun f).app U (𝟙 _)).toFun t =
      (H.app U).toFun (PointedSmash.mk t ((f.app U (𝟙 _)).toFun t)) := by
  unfold cotensorPostAction
  rw [curry_app_app, op_id, map_id_toFun]
  rfl

/-- The composite of two parametrized families at a common parameter: `(t, x) ↦ H (t, F (t, x))`. -/
def familyComp (F : smash (plus.obj L) B ⟶ C) (H : smash (plus.obj L) C ⟶ D) :
    smash (plus.obj L) B ⟶ D where
  app U := PointedSmash.lift
    (fun t x ↦ (H.app U).toFun (PointedSmash.mk t ((F.app U).toFun (PointedSmash.mk t x))))
    (fun _ ↦ by rw [PointedSmash.mk_point_left]; exact (H.app U).map_point)
    (fun t ↦ by
      rw [PointedSmash.mk_point_right, (F.app U).map_point, PointedSmash.mk_point_right]
      exact (H.app U).map_point)
  naturality {U V} θ := PointedSmash.hom_ext fun t x ↦ by
    have h1 := app_naturality_toFun F θ (PointedSmash.mk t x)
    have h2 := app_naturality_toFun H θ (PointedSmash.mk t ((F.app U).toFun (PointedSmash.mk t x)))
    exact (congrArg (fun y ↦ (H.app V).toFun
      (PointedSmash.mk (((plus.obj L).map θ).toFun t) y)) h1).trans h2

theorem familyComp_apply (F : smash (plus.obj L) B ⟶ C) (H : smash (plus.obj L) C ⟶ D)
    (U : SimplexCategoryᵒᵖ) (t : (plus.obj L).obj U) (x : B.obj U) :
    ((familyComp F H).app U).toFun (PointedSmash.mk t x) =
      (H.app U).toFun (PointedSmash.mk t ((F.app U).toFun (PointedSmash.mk t x))) := rfl

theorem familyComp_smashMap {B' : PtSSet.{0}} (u : B' ⟶ B) (F : smash (plus.obj L) B ⟶ C)
    (H : smash (plus.obj L) C ⟶ D) :
    familyComp (smashMap (𝟙 _) u ≫ F) H = smashMap (𝟙 _) u ≫ familyComp F H :=
  NatTrans.ext (funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl)

/-- **Pointed-space level composition law.** -/
theorem orderedAction_comp_postAction {xs : List PtSSet.{0}}
    (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) (H : smash (plus.obj L) C ⟶ D) :
    orderedAction F ≫ cotensorPostAction H = orderedAction (familyComp F H) := by
  apply ptCotensor_hom_ext
  intro U x t
  refine (cotensorPostAction_apply H U t (((orderedAction F).app U).toFun x)).trans ?_
  refine (congrArg (fun y ↦ (H.app U).toFun (PointedSmash.mk t y))
    (orderedAction_apply F U t x)).trans ?_
  exact (orderedAction_apply (familyComp F H) U t x).symm

theorem asCofSpectrumMap_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g := by
  unfold asCofSpectrumMap
  rw [Functor.map_comp, Functor.map_comp]

/-- **Spectrum level composition law.** -/
theorem cofibrantOrderedAction_comp_postAction {xs : List PtSSet.{0}}
    (F : smash (plus.obj L) (orderedTensor xs) ⟶ C) (H : smash (plus.obj L) C ⟶ D) :
    cofibrantOrderedAction F ≫ asCofSpectrumMap (cotensorPostAction H) =
      cofibrantOrderedAction (familyComp F H) := by
  unfold cofibrantOrderedAction asCofSpectrumMap
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, orderedAction_comp_postAction]

end Pointed

/-! ### Multiplicativity of the native power family -/

section Family

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

/-- **The power family of a pointwise product is the composite of the families**: first `g`,
then `h`. -/
theorem maySingularPowerFamily_mul {q n : ℕ} (g h gh : C(simplexParameter q, SM X n))
    (hgh : ∀ u, gh u = g u * h u) :
    maySingularPowerFamily X gh = familyComp (maySingularPowerFamily X g) (maySingularPowerFamily X h) := by
  let A := maySingularPower (smallPointed X) n
  let lhs := maySingularPowerFamily X gh
  let rhs := familyComp (maySingularPowerFamily X g) (maySingularPowerFamily X h)
  change lhs = rhs
  apply NatTrans.ext
  funext U
  apply PointedSmash.hom_ext
  intro t x
  cases t with
  | none =>
    let S := (plus.obj (Δ[q] : SSet.{0})).obj U
    have hp : PointedSmash.mk (X := S) (Y := A.obj U) S.point x =
        (PointedSmash.obj S (A.obj U)).point :=
      PointedSmash.mk_point_left x
    exact (congrArg (lhs.app U).toFun hp).trans ((lhs.app U).map_point.trans
      ((rhs.app U).map_point.symm.trans (congrArg (rhs.app U).toFun hp).symm))
  | some t =>
    obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.{0}.symm.surjective t
    apply nativeSimplexRead_injective (smallPointed X) U n
    funext z
    refine (maySingularPowerFamily_read X gh U α x z).trans ?_
    refine Eq.trans ?_ (maySingularPowerFamily_read X h U α
      (((maySingularPowerFamily X g).app U).toFun
        (PointedSmash.mk (some (SSet.stdSimplex.objEquiv.{0}.symm α)) x)) z).symm
    rw [maySingularPowerFamily_read X g U α x z, hgh, nativeSmallLabelAct_mul]

/-- **Target 1: multiplicativity of the cofibrant power operator in the family**, any block
list.  The operator of the product `g * h` is the operator of `g` followed by the pointwise
action of `h` on the target cotensor. -/
theorem maySingularPowerOperator_mul {q : ℕ} (is : List ℕ)
    (g h gh : C(simplexParameter q, SM X is.sum)) (hgh : ∀ u, gh u = g u * h u) :
    maySingularPowerOperator X is gh =
      maySingularPowerOperator X is g ≫
        asCofSpectrumMap (cotensorPostAction (maySingularPowerFamily X h)) := by
  unfold maySingularPowerOperator
  rw [cofibrantOrderedAction_comp_postAction, familyComp_smashMap,
    ← maySingularPowerFamily_mul X g h gh hgh]

/-- The single-block cofibrant operator is the unitor followed by the pointwise action. -/
theorem maySingularPowerOperator_single {q : ℕ} (k : ℕ)
    (h : C(simplexParameter q, SM X k)) :
    maySingularPowerOperator X [k] h =
      (ρ_ (asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) k)))).hom ≫
        asCofSpectrumMap (cotensorPostAction (maySingularPowerFamily X h)) := by
  refine (maySingularPowerOperator_mul X [k]
    (ContinuousMap.const (simplexParameter q) (1 : SM X k)) h h
    (fun u ↦ (one_mul (h u)).symm)).trans ?_
  exact congrArg (· ≫ asCofSpectrumMap (cotensorPostAction (maySingularPowerFamily X h)))
    (cofibrantOrderedAction_eq_rightUnit _ _ _ (orderedAction_power_one X q k))

/-- The single-block power operator of a simplex operator: unitor, restriction, pointwise
action. -/
theorem maySingularPowerOperatorOfSimplex_single {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (k : ℕ)
    (h : C(simplexParameter q, SM X k)) :
    maySingularPowerOperatorOfSimplex X θ [k] h =
      (ρ_ (asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) k)))).hom ≫
        asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.{0}.map θ)
          (maySingularPower (smallPointed X) k)) ≫
        asCofSpectrumMap (cotensorPostAction (maySingularPowerFamily X
          (h.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩))) := by
  let R := asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.{0}.map θ)
    (maySingularPower (smallPointed X) k))
  let P := asCofSpectrumMap (cotensorPostAction (maySingularPowerFamily X
    (h.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩)))
  have hR : orderedCofibrantRestriction (SSet.stdSimplex.{0}.map θ)
      ([k].map (maySingularPower (smallPointed X))) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ R :=
    (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id R (𝟙_ CofSp))).trans (rightUnitor_naturality R)
  unfold maySingularPowerOperatorOfSimplex
  exact (congrArg (orderedCofibrantRestriction _ _ ≫ ·)
    (maySingularPowerOperator_single X k _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) hR).trans (Category.assoc _ _ _)))

end Family

/-! ### The rank-`k` family simplices: functoriality of the fibre arrows for arbitrary `θ` -/

variable (X : PtSSet.{1}) (k : ℕ)
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

end StableAdams.EvenPicardSpectrum.MayRectification
