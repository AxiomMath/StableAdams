module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import StableAdams.Topology.Category.CGWH.Pointed.Circle
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The realization of the simplicial circle is the native circle `I/∂I`

Mathlib's simplicial circle `SSet.S1` is the coequalizer of the two vertices
`δ 0, δ 1 : Δ[0] ⇉ Δ[1]` (equivalently `Δ[1]/∂Δ[1]`, `StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.isPushout`),
and the realization is Mathlib's `SSet.toTop` (left adjoint in `sSetTopAdj`). This file proves:

* `realI : |Δ[1]| ≃ₜ I` (Mathlib's `toTopObjIsoI`), with `δ 1 ↦ 0`, `δ 0 ↦ 1`;
* `circleCofork`: `I → I/∂I` is a coequalizer of `|δ 0|, |δ 1| : |Δ[0]| ⇉ |Δ[1]|` in `TopCat`;
* `circleRealizationIso : |S1| ≅ I/∂I` (realization preserves the coequalizer) with
  `|quotient| ≫ e = circleMk ∘ realI`;
* `circleRealizationHomeo`: the homeomorphism `|S1| ≃ₜ circle.{0}`, compatible with
  the two quotient maps (`circleRealizationHomeo_quotient`);
* the same for the retained `StableAdams.GammaSpaceHomotopyTheory.ptCircle` (via `SymSp.circleIsoSSet`).

Universe: everything is in universe `0`, as `SSet.S1` is.
-/

open CategoryTheory Limits Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.SimplicialCircleRealization

open PtCGWH StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- `|Δ[1]| ≃ₜ I` (Mathlib's `SSet.stdSimplex.toTopObjIsoI`). -/
noncomputable def realI : SSet.toTop.obj (Δ[1] : SSet.{0}) ≃ₜ IU.{0} :=
  TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{0}

lemma realI_down (x : SSet.toTop.obj (Δ[1] : SSet.{0})) :
    (realI x).down = Convexity.StdSimplex.homeomorphI (SimplexCategory.toTopHomeo _ x) := rfl

/-- `|δ 1|` hits `0`. -/
lemma realI_δ_one (x : SSet.toTop.obj (Δ[0] : SSet.{0})) :
    realI ((SSet.toTop.map (SSet.stdSimplex.δ 1)) x) = ULift.up 0 := by
  apply ULift.ext
  rw [realI_down, ← Convexity.StdSimplex.homeomorphI_single_zero]
  congr 1
  refine (SimplexCategory.toTopHomeo_naturality_apply _ _).trans ?_
  rw [Subsingleton.elim (SimplexCategory.toTopHomeo ⦋0⦌ x) (Convexity.StdSimplex.single 0),
    Convexity.StdSimplex.map_single]
  rfl

/-- `|δ 0|` hits `1`. -/
lemma realI_δ_zero (x : SSet.toTop.obj (Δ[0] : SSet.{0})) :
    realI ((SSet.toTop.map (SSet.stdSimplex.δ 0)) x) = ULift.up 1 := by
  apply ULift.ext
  rw [realI_down, ← Convexity.StdSimplex.homeomorphI_single_one]
  congr 1
  refine (SimplexCategory.toTopHomeo_naturality_apply _ _).trans ?_
  rw [Subsingleton.elim (SimplexCategory.toTopHomeo ⦋0⦌ x) (Convexity.StdSimplex.single 0),
    Convexity.StdSimplex.map_single]
  rfl

/-- The composite `|Δ[1]| ≃ I → I/∂I`. -/
noncomputable def circleπ : SSet.toTop.obj (Δ[1] : SSet.{0}) ⟶ TopCat.of CircleT.{0} :=
  TopCat.ofHom (circleMk.{0}.comp ⟨realI, realI.continuous⟩)

lemma circleπ_apply (x : SSet.toTop.obj (Δ[1] : SSet.{0})) :
    circleπ x = circleMk.{0} (realI x) := rfl

lemma circleπ_condition :
    SSet.toTop.map (SSet.stdSimplex.δ 0) ≫ circleπ =
      SSet.toTop.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫ circleπ := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, circleπ_apply, circleπ_apply,
    realI_δ_zero, realI_δ_one, circleMk_one, circleMk_zero]

/-- The cofork `|Δ[0]| ⇉ |Δ[1]| → I/∂I`. -/
noncomputable def circleCofork :
    Cofork (SSet.toTop.map (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]))
      (SSet.toTop.map (SSet.stdSimplex.δ 1)) :=
  Cofork.ofπ circleπ circleπ_condition

/-- **`I/∂I` is the coequalizer of the two realized vertices of `|Δ[1]|`.** -/
noncomputable def circleCoforkIsColimit : IsColimit circleCofork := by
  refine Cofork.IsColimit.mk _ (fun s => TopCat.ofHom ⟨Quot.lift (fun t => s.π (realI.symm t)) ?_,
    continuous_quot_lift _ (s.π.hom.continuous.comp realI.symm.continuous)⟩) ?_ ?_
  · have hc := ConcreteCategory.congr_hom s.condition (default : SSet.toTop.obj (Δ[0] : SSet.{0}))
    have hb : ∀ a ∈ boundary.{0}, s.π (realI.symm a) =
        s.π (SSet.toTop.map (SSet.stdSimplex.δ 0) (default : SSet.toTop.obj (Δ[0] : SSet.{0}))) := by
      intro a ha
      rcases ha with ha | ha
      · have : a = realI (SSet.toTop.map (SSet.stdSimplex.δ 1) default) := by
          rw [realI_δ_one]; exact ULift.ext ha
        rw [this, Homeomorph.symm_apply_apply]
        exact hc.symm
      · have : a = realI (SSet.toTop.map (SSet.stdSimplex.δ 0) default) := by
          rw [realI_δ_zero]; exact ULift.ext ha
        rw [this, Homeomorph.symm_apply_apply]
    rintro a b ⟨ha, hb'⟩
    exact (hb a ha).trans (hb b hb').symm
  · intro s
    ext x
    change s.π (realI.symm (realI x)) = s.π x
    rw [Homeomorph.symm_apply_apply]
  · intro s m hm
    ext y
    induction y using Quot.ind with
    | mk t =>
      have := ConcreteCategory.congr_hom hm (realI.symm t)
      change m (circleMk (realI (realI.symm t))) = _ at this
      rw [Homeomorph.apply_symm_apply] at this
      exact this

/-- The realized quotient `|Δ[1]| → |S1|` is a coequalizer (realization preserves colimits). -/
noncomputable def realizedS1IsColimit :
    IsColimit (Cofork.ofπ (SSet.toTop.map SSet.S1.quotient)
      (by rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ (coequalizer.condition _ _)) :
      Cofork (SSet.toTop.map (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]))
        (SSet.toTop.map (SSet.stdSimplex.δ 1))) :=
  isColimitCoforkMapOfIsColimit SSet.toTop _
    (coequalizerIsCoequalizer (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) (SSet.stdSimplex.δ 1))

/-- **`|S1| ≅ I/∂I`** in `TopCat`. -/
noncomputable def circleRealizationIso : SSet.toTop.obj SSet.S1 ≅ TopCat.of CircleT.{0} :=
  realizedS1IsColimit.coconePointUniqueUpToIso circleCoforkIsColimit

lemma quotient_circleRealizationIso_hom :
    SSet.toTop.map SSet.S1.quotient ≫ circleRealizationIso.hom = circleπ :=
  realizedS1IsColimit.comp_coconePointUniqueUpToIso_hom circleCoforkIsColimit WalkingParallelPair.one

/-- **The circle comparison homeomorphism** `|Δ[1]/∂Δ[1]| ≃ₜ I/∂I`. -/
noncomputable def circleRealizationHomeo : SSet.toTop.obj SSet.S1 ≃ₜ circle.{0} :=
  TopCat.homeoOfIso circleRealizationIso

lemma circleRealizationHomeo_quotient (x : SSet.toTop.obj (Δ[1] : SSet.{0})) :
    circleRealizationHomeo (SSet.toTop.map SSet.S1.quotient x) = circleMk.{0} (realI x) :=
  ConcreteCategory.congr_hom quotient_circleRealizationIso_hom x

/-- The same comparison for the retained circle `StableAdams.GammaSpaceHomotopyTheory.ptCircle` (`Δ[1]/∂Δ[1]`
combinatorially), through `SymSp.circleIsoSSet`. -/
noncomputable def ptCircleRealizationHomeo :
    SSet.toTop.obj (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0}) ≃ₜ circle.{0} :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso SymSp.circleIsoSSet.symm)).trans circleRealizationHomeo

lemma ptCircleRealizationHomeo_quot (x : SSet.toTop.obj (Δ[1] : SSet.{0})) :
    ptCircleRealizationHomeo (SSet.toTop.map StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.quot.{0} x) =
      circleMk.{0} (realI x) := by
  change circleRealizationHomeo (SSet.toTop.map SymSp.circleIsoSSet.inv
    (SSet.toTop.map StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.quot.{0} x)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SymSp.quot_circleIsoSSet_inv,
    circleRealizationHomeo_quotient]

end StableAdams.SectionedFibrationClassification.SimplicialCircleRealization
