module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localized singleton projection square

For a rigid section `S` and `s : Fin n`, the actual singleton projection `d_s = rigidProjGL S s : E(I, S) → E(i_s, 1)`
(over `dBase s : B_I → B_{i_s}`, fibre map `fibProj`) is a strict map of pointed fibre sequences; hence the
StrictLocalizationFiber comparison `c : L_S F → hofib(L_S p)` commutes with it (`localized_proj_square`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) (s : Fin n)

theorem fibProj_bpt : fibProj n I S s (bpt n I S) = bpt 1 (singI (I := I) s) Finset.univ :=
  funext fun _ => Subtype.ext rfl

theorem projGL_bpt : (rigidProjGL (I := I) S s).app _
      (((rigidUntwist n I S).incl (y₀ n I)).app _ (Untwist.vF (bpt n I S))) =
    ((rigidUntwist 1 (singI (I := I) s) Finset.univ).incl (y₀ 1 (singI (I := I) s))).app _
      (Untwist.vF (bpt 1 (singI (I := I) s) Finset.univ)) := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) (Untwist.vF (bpt n I S))) (fib_d n I S s)
  refine h.trans ?_
  change ((rigidUntwist 1 (singI (I := I) s) Finset.univ).incl (y₀ 1 (singI (I := I) s))).app _
    (Untwist.vF (fibProj n I S s (bpt n I S))) = _
  rw [fibProj_bpt]

/-- The pointed projection square of `d_s`: `p_{1} ∘ d_s = dBase_s ∘ p_S`. -/
theorem proj_hp : PtHom.comp ((rigidUntwist 1 (singI (I := I) s) Finset.univ).pPt (y₀ 1 (singI (I := I) s))
      (bpt 1 (singI (I := I) s) Finset.univ)) (realPt (rigidProjGL (I := I) S s) (projGL_bpt S s)) =
    PtHom.comp (realPt (dBase (I := I) s) (dBase_y₀ s)) ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)) :=
  PtHom.ext (ContinuousMap.ext fun w => by
    change SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL Finset.univ ∅))
        (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := I) S s)) w) =
      SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (dBase (I := I) s))
        (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL S ∅)) w)
    rw [StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply', StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply',
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, proj_d])

/-- **Localized naturality of the singleton projection `d_s`**: the comparison `c` of the localized actual fibre
sequences commutes with the maps induced by `rigidProjGL S s`, its fibre map `fibProj` and the base map `dBase s`. -/
theorem localized_proj_square (L : Submonoid ℤ) :
    (lsHofibMap ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S))
        ((rigidUntwist 1 (singI (I := I) s) Finset.univ).pPt (y₀ 1 (singI (I := I) s))
          (bpt 1 (singI (I := I) s) Finset.univ)) L
        (realPt (rigidProjGL (I := I) S s) (projGL_bpt S s)) (realPt (dBase (I := I) s) (dBase_y₀ s))
        (proj_hp S s)).comp
      (comparison ((rigidUntwist n I S).jPt (y₀ n I) (bpt n I S)) ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)) L
        (rigid_zero n I S)) =
    (comparison ((rigidUntwist 1 (singI (I := I) s) Finset.univ).jPt (y₀ 1 (singI (I := I) s))
          (bpt 1 (singI (I := I) s) Finset.univ))
        ((rigidUntwist 1 (singI (I := I) s) Finset.univ).pPt (y₀ 1 (singI (I := I) s))
          (bpt 1 (singI (I := I) s) Finset.univ)) L (rigid_zero 1 (singI (I := I) s) Finset.univ)).comp
      (lsMap L (realPt (TopCat.toSSet.map (fibProj n I S s)) ((singMap_vF _ _).trans
        (congrArg Untwist.vF (fibProj_bpt S s))))) := by
  apply comparison_natural
  exact realPt_comp_eq _ _ _ _ _ rfl rfl _ (fib_d n I S s).symm

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
