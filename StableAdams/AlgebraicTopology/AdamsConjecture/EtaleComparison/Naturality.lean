module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.RealizationLeg
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.MappingSpace
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.LiftNaturalPairing
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.ConstantTargetLeg
public import Mathlib.Tactic.Lemma
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict naturality and point transport of the extra-leg comparison

For a map `φ : Yo ⟶ Xo` of simplicial complex schemes (locally noetherian terms) and any coefficient
functor `C`, with `K = ét_C(Spec ℂ)`, `H = singTargetC`, `L = liftTarget = ulift C(diag Sing)` and
`R = ulift C(Sing |X^{an}|)`:

* `Hmap φ : H_Y ⟶ H_X`: the map of `β`-targets, i.e. `singTargetMap φ` conjugated by the explicit
  `holim(constComp)` isomorphisms (not a definitional identification).
* **`betaC_natural`**: `setMap φ ≫ β_X = β_Y ≫ Hmap φ` (from `setMap_betaRaw`).
* **`tgtLeg_natural`**: `tgtLeg_Y ≫ Hmap φ = ulift C(Sing φ) ≫ tgtLeg_X` (the composite leg, including the
  constComp identification; from `constTarget_natural`).
* **`realLeg_natural`**: `realLeg_Y ≫ realMap φ = ulift C(Sing φ) ≫ realLeg_X`, where `realMap φ` is
  `ulift C(Sing |φ^{an}|)` (from `cMap_natural`).
* Evaluation at a vertex `e` of `K`: `evalAt_natural`. **`etaTilde_betaE`**: after evaluation,
  `η̃ ≫ β̃ ≫ ev_e = ulift C(constSingular) ≫ tgtLeg`, the paper's point source followed by the leg.

All of these are strict equations. No inverse of `tgtLeg` is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed CartesianMonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace RigidNerveEtaleComparison

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover EtaLift HoLim AnalyticMiddle

set_option maxHeartbeats 4000000

variable {Yo Xo : SimplicialObject (Over SpecC)} (φ : Yo ⟶ Xo)
  [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]
  [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]
  (C : SSet.{0} ⥤ SSet.{0})

/-- The canonical identification of the raw and the constant `β`-targets. -/
abbrev hc (Zo : SimplicialObject (Over SpecC)) :=
  (holim (PS ℂ (Zo ⋙ Over.forget SpecC))).mapIso
    (Functor.constComp (PS ℂ (Zo ⋙ Over.forget SpecC)) ((singBisimp ⋙ bisimplicialDiag).obj Zo) C)

/-- The map of `β`-targets induced by `φ`. -/
def Hmap : singTargetC ℂ C Yo ⟶ singTargetC ℂ C Xo :=
  (hc C Yo).inv ≫ singTargetMap (Ω := ℂ) φ C ≫ (hc C Xo).hom

/-- **Naturality of `β`.** -/
theorem betaC_natural : setMap φ C ≫ betaC ℂ C Xo = betaC ℂ C Yo ≫ Hmap φ C := by
  have h := setMap_betaRaw (Ω := ℂ) φ C
  rw [betaC_eq, betaC_eq, Hmap]
  have e1 : setMap φ C ≫ betaRaw (Ω := ℂ) C Xo ≫ (hc C Xo).hom =
      (betaRaw (Ω := ℂ) C Yo ≫ singTargetMap (Ω := ℂ) φ C) ≫ (hc C Xo).hom := by
    rw [← Category.assoc, h]
  exact e1.trans (by simp only [Category.assoc, Iso.hom_inv_id_assoc]; rfl)

/-- **Naturality of the composite target leg.** -/
theorem tgtLeg_natural :
    tgtLeg Yo C ≫ Hmap φ C =
      SSet.uliftFunctor.map (C.map ((singBisimp ⋙ bisimplicialDiag).map φ)) ≫ tgtLeg Xo C := by
  have h := constTarget_natural (Ω := ℂ) C Xo φ
  rw [tgtLeg, tgtLeg, Hmap]
  have e1 : (constTarget (Ω := ℂ) C Yo ≫ (hc C Yo).hom) ≫ (hc C Yo).inv ≫ singTargetMap (Ω := ℂ) φ C ≫
      (hc C Xo).hom = (constTarget (Ω := ℂ) C Yo ≫ singTargetMap (Ω := ℂ) φ C) ≫ (hc C Xo).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact e1.trans (by rw [h, Category.assoc]; rfl)

/-- The map of realization targets induced by `φ`. -/
def realMap : SSet.uliftFunctor.{1, 0}.obj (C.obj (TopCat.toSSet.obj (realAn Yo))) ⟶
    SSet.uliftFunctor.{1, 0}.obj (C.obj (TopCat.toSSet.obj (realAn Xo))) :=
  SSet.uliftFunctor.map (C.map (TopCat.toSSet.map
    (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight φ ptFunctor)))))

omit [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]
  [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))] in
/-- **Naturality of the realization leg.** -/
theorem realLeg_natural :
    realLeg Yo C ≫ realMap φ C =
      SSet.uliftFunctor.map (C.map ((singBisimp ⋙ bisimplicialDiag).map φ)) ≫ realLeg Xo C := by
  have h := cMap_natural φ
  rw [realLeg, realLeg, realMap, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact (C.map_comp _ _).symm.trans ((congrArg C.map h).trans (C.map_comp _ _))

local notation "Kt" C => etC ℂ C (constSpec ℂ)

/-! ### Evaluation at a vertex of `K` -/

/-- Evaluation at a vertex is natural in the target. -/
theorem evalAt_natural {E F F' : SSet.{1}} (e : 𝟙_ SSet.{1} ⟶ E) (g : F ⟶ F') :
    (ihom E).map g ≫ evalAt E F' e = evalAt E F e ≫ g := by
  rw [evalAt, evalAt, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (_ ◁ _), whisker_exchange, Category.assoc, ihom.ev_naturality]
  simp only [Category.assoc]

/-- `pointProj` is the constant-map embedding. -/
lemma pointProj_eq_constMap (Y : SSet.{1}) : pointProj C Y = constMap (Kt C) Y := rfl

variable (Zo : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Zo ⋙ Over.forget SpecC).obj (op n))]

/-- `β` evaluated at a vertex `e` of `K`. -/
def betaE (e : 𝟙_ SSet.{1} ⟶ Kt C) : (ihom (Kt C)).obj (setC ℂ C Zo) ⟶ singTargetC ℂ C Zo :=
  betaTilde Zo C ≫ evalAt _ _ e

/-- **The evaluated `β` lift identity**: `η̃ ≫ β_e = ulift C(constSingular) ≫ tgtLeg`. -/
theorem etaTilde_betaE (P : StableAdams.ComplexPointsEtaleComparison.NaturalPairing C) (hC : SndCompatibleP C P)
    (e : 𝟙_ SSet.{1} ⟶ Kt C) :
    etaTildeP Zo C P ≫ betaE C Zo e =
      SSet.uliftFunctor.map (C.map (constSingular.app Zo)) ≫ tgtLeg Zo C := by
  rw [betaE, ← Category.assoc, etaTildeP_betaTilde Zo C P hC, Category.assoc, pointProj_eq_constMap,
    constMap_evalAt, Category.comp_id, ptsToSingC_eq]

variable {A B : LFTSimp} (f : A ⟶ B)

end RigidNerveEtaleComparison

end StableAdams.EtaleHomotopyType
