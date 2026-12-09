module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.FinitelyGeneratedHomology
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
public import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Homotopy invariance of `𝒫_p` on arbitrary simplicial sets

`pU_weq_general`: for a weak equivalence `f : K ⟶ L` of arbitrary simplicial sets (no Kan
condition on either side) whose realizations are simply connected with finitely generated integral
homology, `𝒫_p f` is a weak equivalence. The proof compares `f` with `Sing |f|` through the natural
Kan replacements `𝒫_p K → 𝒫_p (Sing |K|)` and `𝒫_p L → 𝒫_p (Sing |L|)`.
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory SSet
open scoped Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-- **`𝒫_p` preserves weak equivalences between arbitrary simplicial sets** with simply connected
realizations of finite integral homology. -/
theorem pU_weq_general (p : ℕ) [_root_.Fact p.Prime] {K L : SSet.{u}} (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence f) (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)] [SimplyConnectedSpace (SSet.toTop.obj L)]
    (hHK : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (hHL : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj L)) n)) :
    IsCubicalWeakEquivalence (PUMap p f).hom := by
  have hscK := (pU_endpoint_general p K x hHK).2.1
  have hscL := (pU_endpoint_general p L (f.app _ x) hHL).2.1
  have WK := pU_kanReplacement_endpoint p K x hHK
  have WL := pU_kanReplacement_endpoint p L (f.app _ x) hHL
  -- the Kan-side comparison `Sing |f|`
  let uK := sSetTopAdj.unit.app K
  let uL := sSetTopAdj.unit.app L
  let g := (SSet.toTop ⋙ TopCat.toSSet).map f
  have nat : f ≫ uL = uK ≫ g := sSetTopAdj.unit.naturality f
  have hg : SSetW.IsWeakEquivalence g := SSetW.IsWeakEquivalence.of_comp_right
    (KanQuillen.isWeakEquivalence_unit K)
    (by rw [← nat]; exact hf.comp (KanQuillen.isWeakEquivalence_unit L))
  let XL : PtSp.{u} := ⟨SSet.toTop.obj L, vPt L (f.app _ x)⟩
  have : SimplyConnectedSpace XL.carrier := inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj L))
  have : T2Space XL.carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space L
  let _ : Topology.CWComplex (Set.univ : Set XL.carrier) := StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex L
  have hfg := sing_fg XL (serreFG.{u} XL hHL)
  have hv : sx₀ XL = uL.app _ (f.app _ x) := Equiv.symm_apply_apply _ _
  have hx : uL.app _ (f.app _ x) = g.app _ (uK.app _ x) :=
    congrArg (fun φ => φ.app _ x) nat
  rw [hv, hx] at hfg
  have WV := weq_PUMap (p := p) (K' := (SSet.toTop ⋙ TopCat.toSSet).obj L) (h0 := sing_h0 XL)
    (h1 := sing_h1 XL) (f := g) (hf := hg) (x := uK.app _ x) (hfg := hfg)
  have sq : (PUMap p uL).hom.comp (PUMap p f).hom = (PUMap p g).hom.comp (PUMap p uK).hom := by
    have := congrArg (fun φ => (pbUFunctor p).map φ) nat
    simp only [Functor.map_comp] at this
    exact congrArg TopCat.Hom.hom this
  refine isCubicalWeakEquivalence_of_simplyConnected (PUMap p f).hom
    ((thetaPU p K).hom (vPt K x)) fun k => ?_
  set a₀ := (thetaPU p K).hom (vPt K x)
  have hV : (PUMap p g).hom ((PUMap p uK).hom a₀) = (PUMap p uL).hom ((PUMap p f).hom a₀) :=
    (DFunLike.congr_fun sq a₀).symm
  have hcomp : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (PUMap p uL).hom rfl ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (PUMap p f).hom (rfl : (PUMap p f).hom a₀ = _) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (PUMap p g).hom hV ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (PUMap p uK).hom rfl := by
    funext a
    simp only [Function.comp_apply]
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
    exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr sq _ _ a
  have hR : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (PUMap p g).hom hV ∘
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) (PUMap p uK).hom rfl) :=
    (bijective_sffc01_transport _ _ hV (WV.2.2 (k + 2) _)).comp (WK.2.2 (k + 2) a₀)
  rw [← hcomp] at hR
  exact (Function.Bijective.of_comp_iff' (WL.2.2 (k + 2) _) _).1 hR

end StableAdams.ArithmeticFractureSquare.ModP
