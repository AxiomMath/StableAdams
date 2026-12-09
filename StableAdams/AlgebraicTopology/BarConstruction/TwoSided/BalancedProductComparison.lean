module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.PointCoefficient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficient principal bars and the contractible derived-bar comparison

Models:
* the group `H` with its CGWH data and the principal bundle `P : E → B` with principal charts:
  `StableAdams.ArithmeticFractureSquare.Bar.PrincipalBundle` / `PrincipalChart` (CGWH total space, continuous local section
  and fiber coordinate);
* the coefficient action `β : StableAdams.SectionedFibrationClassification.ContLeftAction H X` (CGWH `X`);
* `Y = E ×_H X = Bal P β`: the ordinary quotient of `E ×ₖ X` by `(e h, x) ∼ (e, h x)`;
* `B(E, H, X)`: the internal nerve of the two-sided category `P.α.twoSidedCat β`
  (levels `E ×ₖ Hⁿ ×ₖ X`); `B(*, H, X)` the same for the terminal right `H`-space;
* `|−|`: the ordinary coend `StableAdams.SimplicialSpaceRealization.Q`; `L_b diag R_b` and the comparison
  `q_Z[σ, t] = [σ(t), t]`: `StableAdams.SimplicialSpaceRealization.qZ`;
* weak homotopy equivalences: `StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence`; Serre fibrations:
  `StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration` (finite cubes).

Proof: the
coefficient bar `B(E, H, X)` is isomorphic as a simplicial CGWH space to the one-sided bar
`B(E ×ₖ X, H, *)` of the diagonal action `(e, x) h = (e h, h⁻¹ x)` (`barHomeo`, by an explicit pair of
inverse internal functors preserving vertex strings), and `E ×ₖ X → E ×_H X` is a locally trivial
principal `H`-bundle (`coefBundle`, charts over `(E ×_H X)|_U ≃ₜ U ×ₖ X` built from those of `P`).
The principal-bar augmentation theorem (local charts, contractible fiber `V_H`, finite-cube Serre
fibration by pullback, fiberwise weak equivalence) applied to `coefBundle` then gives every clause,
transported along `realQHomeo : Real ≃ₜ Q`.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

open StableAdams.ArithmeticFractureSquare.Bar StableAdams.SimplicialSpaceRealization.BarLatch

theorem forget_toLevel₂ {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace H] [TopologicalSpace X] [Group H] (P : PrincipalBundle E B H)
    (β : ContLeftAction H X) (n : ℕ) (e : E) (h : Fin n → H) (x : X)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{u} ⦋n⦌) :
    StableAdams.SimplicialSpaceRealization.map (forgetMap P β) (StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ (P.α.toLevel₂ β (e, h, x)) t) =
      StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ ((ptAct P).toLevel₂ β (PUnit.unit, h, x)) t := by
  change StableAdams.SimplicialSpaceRealization.mk (Z := pointBar P β) ⦋n⦌ ((forgetFun P β).levelMap n _) t = _
  congr 1
  have inj : Function.Injective ((ptAct P).ofLevel₂ β (n := n)) :=
    Function.LeftInverse.injective ((ptAct P).toLevel₂_ofLevel₂ β)
  apply inj
  rw [ofLevel₂_forget, P.α.ofLevel₂_toLevel₂, (ptAct P).ofLevel₂_toLevel₂]

/-- **The contractible derived-bar comparison.** Under the coefficient
principal-bar hypotheses, with `E` contractible:
1. the zigzag `E ×_H X ← |B(E, H, X)| → |B(*, H, X)|` consists of weak homotopy equivalences: the
   left arrow is the augmentation `[e, h, x; t] ↦ [e, h₁ ⋯ hₙ x]`, the right arrow the realized
   forgetful projection `[e, h, x; t] ↦ [*, h, x; t]`;
2. the last term is compared with `L_b diag R_b B(*, H, X)` (the realized singular bar, i.e. the
   realization of `diag` of the levelwise baseline singular functor) by the fixed natural weak
   equivalence `q[σ, t] = [σ(t), t]`;
3. each arrow commutes with the actual maps induced by a compatible bundle, group and coefficient
   map (no chosen inverse or contraction enters an arrow);
4. for `X = *` the actual quotient-base map `E ×_H * → B` is a homeomorphism identifying the
   augmentation with the original principal-bar augmentation `|B(E, H, *)| → B`, and the zigzag
   continues by the forgetful map to `|B(*, H, *)|` and the singular classifying-bar comparison. -/
theorem contractible_principal_balanced_derived_bar_comparison
    {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H]
    [TopologicalSpace X] [Group H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [T2Space E] [T2Space B] [UCompactlyGeneratedSpace.{u} B] [T2Space X]
    (hu : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} ({1} : Set H))
    (P : PrincipalBundle E B H) (β : ContLeftAction H X) [ContractibleSpace E] :
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (coefAug P β) ∧
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.map (forgetMap P β))) ∧
    (∀ (n : ℕ) (e : E) (h : Fin n → H) (x : X) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} ⦋n⦌),
      coefAug P β (StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ (P.α.toLevel₂ β (e, h, x)) t) =
          bmk e (β.act (List.ofFn h).prod x) ∧
        StableAdams.SimplicialSpaceRealization.map (forgetMap P β) (StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ (P.α.toLevel₂ β (e, h, x)) t) =
          StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ ((ptAct P).toLevel₂ β (PUnit.unit, h, x)) t) ∧
    ((pointBarCat P β).singNerve = diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P β)) ∧
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.qZ (pointBar P β)) ∧
      ∀ {n : ℕ} (σ : (diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P β))) _⦋n⦌)
        (t : stdSimplex ℝ (Fin (n + 1))),
        StableAdams.SimplicialSpaceRealization.qZ (pointBar P β) (simplex σ t) =
          StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ (((pointBar P β).obj (op ⦋n⦌)).toSSetObjEquivSet (op ⦋n⦌) σ t)
            ((SimplexCategory.toTopSet ⦋n⦌).symm t : StableAdams.SimplicialSpaceRealization.Δ.{u} ⦋n⦌)) ∧
    (∀ {E' B' H' X' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace H']
      [TopologicalSpace X'] [Group H'] [IsTopologicalGroup H']
      {P' : PrincipalBundle E' B' H'} {β' : ContLeftAction H' X'}
      (Ψ : PrincipalBundle.Hom P P') (fX : C(X, X'))
      (hfX : ∀ h x, fX (β.act h x) = β'.act (Ψ.φ h) (fX x)),
      (coefAug P' β').comp (StableAdams.SimplicialSpaceRealization.map (coefBarMap Ψ fX hfX).nerveMap) =
          (balMap Ψ fX hfX).comp (coefAug P β) ∧
        (StableAdams.SimplicialSpaceRealization.map (forgetMap P' β')).comp
            (StableAdams.SimplicialSpaceRealization.map (coefBarMap Ψ fX hfX).nerveMap) =
          (StableAdams.SimplicialSpaceRealization.map (pointBarMap Ψ fX hfX).nerveMap).comp
            (StableAdams.SimplicialSpaceRealization.map (forgetMap P β)) ∧
        ∀ x : |diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P β))|,
          StableAdams.SimplicialSpaceRealization.qZ (pointBar P' β')
              (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap (pointBarMap Ψ fX hfX).nerveMap)) x) =
            StableAdams.SimplicialSpaceRealization.map (pointBarMap Ψ fX hfX).nerveMap (StableAdams.SimplicialSpaceRealization.qZ (pointBar P β) x)) ∧
    ((∀ y, baseHomeo P y = balProj P (trivLeft H) y) ∧
      (∀ z, baseHomeo P (coefAug P (trivLeft H) z) = P.aug ((realQHomeo (bar P.α)).symm z)) ∧
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (coefAug P (trivLeft H)) ∧
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.map (forgetMap P (trivLeft H))) ∧
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.qZ (pointBar P (trivLeft H)))) := by
  have hZ := StableAdams.SimplicialSpaceRealization.BarLatch.isCGWHSimplicial_nerve (pointBarCat P β)
  have hZ' := StableAdams.SimplicialSpaceRealization.BarLatch.isCGWHSimplicial_nerve (pointBarCat P (trivLeft H))
  have hc := StableAdams.SimplicialSpaceRealization.BarSingular.singular_diagonal_comparison hZ (isProper_pointBar P β hu)
  refine ⟨⟨isWeak_coefAug P β, isWeak_forget P β hu⟩,
    fun n e h x t => ⟨coefAug_toLevel₂ P β n e h x t, forget_toLevel₂ P β n e h x t⟩,
    ⟨rfl, hc.1, hc.2.2.1⟩,
    fun Ψ fX hfX => ⟨coefAug_natural Ψ fX hfX, forget_natural Ψ fX hfX, qZ_point_natural Ψ fX hfX⟩,
    fun _ => rfl, balProj_coefAug_point P, isWeak_coefAug P _, isWeak_forget P _ hu,
    (StableAdams.SimplicialSpaceRealization.BarSingular.singular_diagonal_comparison hZ'
      (isProper_pointBar P (trivLeft H) hu)).1⟩

end StableAdams.ArithmeticFractureSquare.DerivedBar
