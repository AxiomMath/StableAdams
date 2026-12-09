module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.ModPCompletionMap
public import StableAdams.AlgebraicTopology.FractureSquare.Naturality
import StableAdams.AlgebraicTopology.FractureSquare.FractureTheorem
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The arithmetic fracture square for the actual `𝔽_p`-completion

* `FractureConclusion p X C κ`: the six clauses of `StableAdams.ArithmeticFractureSquare.ArithmeticFracture.Statement` for
  a completion model `κ : X → C`, verbatim;
* **`fracture_completion`**: let `X` be a simply connected space with finitely generated
  `π_{k+2}(X)`. The realized actual completion `kappaC p X : |Sing X| ⟶ |completion p (Sing X)|`
  is then a `p`-completion map, and `(|Sing X|, |completion p (Sing X)|, kappaC p X)` satisfies every
  clause of the arithmetic fracture theorem;
* `counit_natural`: the counit square of `|Sing X| → X` commutes strictly for every pointed map
  `f : X → Y`.
-/

open TensorProduct CategoryTheory
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open ContinuousMap
open scoped unitInterval Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [hp : Fact p.Prime]

/-- **The conclusion of `ArithmeticFracture.Statement`** for a completion model `κ : X → C`
(verbatim the six clauses of `StableAdams.ArithmeticFractureSquare.ArithmeticFracture.Statement`). -/
def FractureConclusion (X C : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace C.carrier] (κ : PtHom X C) : Prop :=
    -- 1. the homotopy pullback is simply connected
    SimplyConnectedSpace (FracPullback κ) ∧
    -- 2. the canonical maps
    ((hoFst (rQ κ) (lQ C)).comp (theta κ) = κ.toFun ∧
      (hoY (rQ κ) (lQ C)).comp (theta κ) = eta.{u} SQ X) ∧
    -- 3. homotopy groups: `π_n P ≅ π_n X ⊗ ℤ_(p)`, `ℤ_(p)`-local
    (∀ k : ℕ, ∃ ψ : Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] PLocal.R p ≃+
        Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)),
      ∀ a, ψ (a ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (theta κ) rfl (Additive.toMul a))) ∧
    (∀ k : ℕ, LocalizationCalculus.IsLocal (SP p)
      (Additive (HomotopyGroup (Fin (k + 2)) (FracPullback κ) (theta κ X.base)))) ∧
    -- 4. the Mayer–Vietoris surjectivity
    (∀ (k : ℕ) (w : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ C) (lQ C (κ.toFun X.base))),
      ∃ (y : HomotopyGroup (Fin (k + 2)) (LS.{u} SQ X) (eta.{u} SQ X X.base))
        (c : HomotopyGroup (Fin (k + 2)) C.carrier (κ.toFun X.base)),
        w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (rQ κ) (baseEq κ) y *
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (lQ C) rfl c) ∧
    -- 5. the weak equivalence `X_(p) ≃ X_ℚ ×^h_{C_ℚ} C`
    (∃ g : C(LS.{u} (SP p) X, FracPullback κ), g (lsBase.{u} (SP p) X) = theta κ X.base ∧
      HomotopicRel (g.comp (eta.{u} (SP p) X)) (theta κ) {X.base} ∧
      (∀ g' : C(LS.{u} (SP p) X, FracPullback κ), g' (lsBase.{u} (SP p) X) = theta κ X.base →
        HomotopicRel (g'.comp (eta.{u} (SP p) X)) (theta κ) {X.base} →
          HomotopicRel g' g {lsBase.{u} (SP p) X} ∧ IsCubicalWeakEquivalence g')) ∧
    -- 6. naturality
    (∀ {X' C' : PtSp.{u}} {κ' : PtHom X' C'} (f : PtHom X X') (fC : PtHom C C')
        (hsq : PtHom.comp κ' f = PtHom.comp fC κ),
      (fracPullbackMap f fC hsq).comp (theta κ) = (theta κ').comp f.toFun ∧
      (hoFst (rQ κ') (lQ C')).comp (fracPullbackMap f fC hsq) =
        fC.toFun.comp (hoFst (rQ κ) (lQ C)) ∧
      (hoY (rQ κ') (lQ C')).comp (fracPullbackMap f fC hsq) =
        (lsMap.{u} SQ f).comp (hoY (rQ κ) (lQ C)) ∧
      ([SimplyConnectedSpace X'.carrier] → [SimplyConnectedSpace C'.carrier] →
        IsClosedHEP.{u} ({X'.base} : Set X'.carrier) → HasPointedCWType X'.carrier X'.base →
        IsClosedHEP.{u} ({C'.base} : Set C'.carrier) → HasPointedCWType C'.carrier C'.base →
        IsPCompletionMap p κ' →
        ∀ (g : C(LS.{u} (SP p) X, FracPullback κ)), g (lsBase.{u} (SP p) X) = theta κ X.base →
          HomotopicRel (g.comp (eta.{u} (SP p) X)) (theta κ) {X.base} →
        ∀ (g' : C(LS.{u} (SP p) X', FracPullback κ')),
          g' (lsBase.{u} (SP p) X') = theta κ' X'.base →
          HomotopicRel (g'.comp (eta.{u} (SP p) X')) (theta κ') {X'.base} →
          HomotopicRel ((fracPullbackMap f fC hsq).comp g) (g'.comp (lsMap.{u} (SP p) f))
            {lsBase.{u} (SP p) X}))

/-- **The arithmetic fracture square for the actual `𝔽_p`-completion.** For a simply connected
space `X` with finitely generated `π_{k+2}(X)`, the realized actual unit
`kappaC p X : |Sing X| ⟶ |completion p (Sing X)|` is a `p`-completion map, and all six clauses of
the arithmetic fracture theorem hold for it. -/
theorem fracture_completion (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hfg : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base))) :
    letI := simplyConnected_XR X
    letI := simplyConnected_XC p X
    IsPCompletionMap p (kappaC p X) ∧ FractureConclusion p (XR X) (XC p X) (kappaC p X) := by
  let _ := simplyConnected_XR X
  let _ := simplyConnected_XC p X
  have hκ := isPCompletionMap_kappaC p X hfg
  have : T2Space (XR X).carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space (singX X)
  have : T2Space (XC p X).carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space (Totalization.completion p (singX X))
  let _ : Topology.CWComplex (Set.univ : Set (XR X).carrier) :=
    StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex (singX X)
  let _ : Topology.CWComplex (Set.univ : Set (XC p X).carrier) :=
    StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex (Totalization.completion p (singX X))
  exact ⟨hκ, arithmetic_fracture_nilpotent_spaces p (XR X) (XC p X)
    (CWCat.isClosedHEP_singleton_univ _) (CWCat.hasPointedCWType_of_cw inferInstance _)
    (CWCat.isClosedHEP_singleton_univ _) (CWCat.hasPointedCWType_of_cw inferInstance _)
    (kappaC p X) hκ⟩

/-- The counit square of a pointed map. -/
theorem counit_natural {X Y : PtSp.{u}} (f : PtHom X Y) :
    (sSetTopAdj.counit.app (TopCat.of Y.carrier)).hom.comp (singMapPt f).toFun =
      f.toFun.comp (sSetTopAdj.counit.app (TopCat.of X.carrier)).hom :=
  congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality (TopCat.ofHom f.toFun))

end StableAdams.ArithmeticFractureSquare.ModP
