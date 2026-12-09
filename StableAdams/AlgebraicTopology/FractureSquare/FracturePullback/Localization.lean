module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.FinitelyGeneratedHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localization endpoint of `𝒫_p` on arbitrary simplicial sets

For an arbitrary simplicial set `K` (no Kan condition) with a vertex `x`, simply connected
realization and finitely generated integral homology (`serreFG` is
used through the Kan replacement `Sing |K|`):

* `pU_endpoint_general`: `π_{k+2}(|K|, x) ⊗ ℤ_(p) ≅ π_{k+2}(𝒫_p K, ϑ x)` with `t ⊗ 1 ↦ ϑ_* t`;
  in addition `𝒫_p K` is simply connected and its higher homotopy groups at `ϑ x` are
  `ℤ_(p)`-local.

The isomorphism is the composite of `|K| → |Sing |K||` on `π` (a weak equivalence), the unit
calculation `pU_pi` for the Kan complex `Sing |K|`, and the inverse of the Kan replacement weak
equivalence `𝒫_p K → 𝒫_p (Sing |K|)`.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory SSet
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-- **The unit calculation for `𝒫_p` on an arbitrary simplicial set** with simply connected
realization of finite integral homology. -/
theorem pU_endpoint_general (p : ℕ) [_root_.Fact p.Prime] (K : SSet.{u}) (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n)) :
    (∀ k : ℕ, ∃ ψ : Additive (π_ (k + 2) (SSet.toTop.obj K) (vPt K x)) ⊗[ℤ] PLocal.R p ≃+
        Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (vPt K x))),
      ∀ t, ψ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p K).hom rfl (Additive.toMul t))) ∧
    SimplyConnectedSpace (PUp p K) ∧
    (∀ k : ℕ, LocalizationCalculus.IsLocal (SP p)
      (Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (vPt K x))))) := by
  let X : PtSp.{u} := ⟨SSet.toTop.obj K, vPt K x⟩
  have : SimplyConnectedSpace X.carrier := inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj K))
  have : T2Space X.carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space K
  let _ : Topology.CWComplex (Set.univ : Set X.carrier) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex K
  have hfg := sing_fg X (serreFG.{u} X hH)
  have hv : sx₀ X = (sSetTopAdj.unit.app K).app _ x := Equiv.symm_apply_apply _ _
  rw [hv] at hfg
  have W := weq_PUMap_unit p K x (sing_h0 X) (sing_h1 X) hfg
  set S := TopCat.toSSet.obj (SSet.toTop.obj K)
  set uK := sSetTopAdj.unit.app K
  set s := uK.app _ x
  have hu : (SSet.toTop.map uK).hom (vPt K x) = realPt S s :=
    (vPt_natural uK x).trans (vPt_eq_realPt S s)
  have hβ : (PUMap p uK).hom ((thetaPU p K).hom (vPt K x)) = (thetaPU p S).hom (realPt S s) := by
    have h := congrArg (fun φ => φ.hom (vPt K x)) (thetaPU_natural p uK)
    exact h.symm.trans (congrArg (thetaPU p S).hom hu)
  have key : ∀ (k : ℕ) (a : π_ (k + 2) (SSet.toTop.obj K) (vPt K x)),
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p S).hom rfl
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (SSet.toTop.map uK).hom hu a) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (PUMap p uK).hom hβ
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p K).hom rfl a) := by
    intro k a
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
    exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (thetaPU_natural p uK)) _ _ a
  have hpi : ∀ k : ℕ, ∃ ψ : Additive (π_ (k + 2) (SSet.toTop.obj K) (vPt K x)) ⊗[ℤ] PLocal.R p ≃+
        Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (vPt K x))),
      ∀ t, ψ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p K).hom rfl (Additive.toMul t)) := by
    intro k
    obtain ⟨ψS, hψS⟩ := pU_pi p S s (sing_h0 X) (sing_h1 X) hfg k
    have bα := bijective_sffc01_transport (N := Fin (k + 2)) _ _ hu
      (bij_sffc01_of_weq (KanQuillen.isWeakEquivalence_unit K) (k + 1) (vPt K x))
    have bβ := bijective_sffc01_transport (N := Fin (k + 2)) _ _ hβ (W.2.2 (k + 2) _)
    let α := (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) _ hu) bα).toAdditive
    let β := (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) _ hβ) bβ).toAdditive
    let αT := (TensorProduct.congr α.toIntLinearEquiv (LinearEquiv.refl ℤ (PLocal.R p))).toAddEquiv
    refine ⟨αT.trans (ψS.trans β.symm), fun t => ?_⟩
    show β.symm (ψS (αT (t ⊗ₜ 1))) = _
    rw [AddEquiv.symm_apply_eq]
    have : αT (t ⊗ₜ 1) = α t ⊗ₜ 1 := rfl
    rw [this, hψS]
    exact congrArg Additive.ofMul (key k (Additive.toMul t))
  have hscS : SimplyConnectedSpace (PUp p S) := simplyConnected_PU p S s (sing_h0 X) (sing_h1 X) hfg
  have : SimplyConnectedSpace (PUp p ((SSet.toTop ⋙ TopCat.toSSet).obj K)) := hscS
  obtain ⟨hpc, hπ1⟩ := conn_of_weakHE
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence W)
  refine ⟨hpi, @StableAdams.ArithmeticFractureSquare.SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 _ _ hpc hπ1,
    fun k => ?_⟩
  obtain ⟨ψ, -⟩ := hpi k
  exact isLocal_of_addEquiv p ψ (isLocal_tensorPL p)

end StableAdams.ArithmeticFractureSquare.ModP
