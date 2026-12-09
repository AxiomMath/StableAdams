module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.TransitionImage
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.RealizedLoopShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.Transport
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The single twist from the sign law on `σ1`-suspension classes

* `Sg X m y`: the loop shift of `y ∈ Ω^r |X_m|` along the realized `σ1 X m : C ∧ X_m ⟶ X_{1+m}`
  (the level structure map in `cotLevelIso` coordinates, `sigma1_circ`);
* `SignP X m s`: the action of `s ∈ Σ_{1+m}` on every `σ1`-suspension class is multiplication by
  `sign s`;
* `cube_uR`: the two-loop cube of the second transition (`uR`) is the swapped loop shift
  `zrelG ∘ Sg` (`cube2L_uGen`);
* `tau2 n`: the transposition `τ n` read in `Z_{1+(1+n)}` through the block associator, with
  `zrel_tau` and `sign_tau2`;
* **`twQ_of_signP`**: if `W` is level Kan and `SignP W (1+n) (tau2 n)` holds for all `n`, then `TwQ W`
  (`cls_cube2L_twist`, `congr_swap_eq_inv`, `cls_cube2L_inj`); no surjectivity premise.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SignSusp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistSign
open StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist StableAdams.ConnectiveComplexKTheory.SymStab.TwistIter StableAdams.ConnectiveComplexKTheory.SymStab.TowerTwist
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk

/-- The loop shift along the realized `σ1 X m`. -/
def Sg (X : SymmetricSpectrum) (m : ℕ) {r : ℕ} (y : Ω^ (Fin r) (|((evSpectrum m).obj X).right|) (rbase _)) :
    Ω^ (Fin (r + 1)) (|((evSpectrum (1 + m)).obj X).right|) (rbase _) :=
  sLoop (rPsi (σ1 X m)) (rPsi_base _) (fun y _ ht => rPsi_end _ y ht) y

/-- The action of `s` on `X_k`. -/
abbrev actX (X : SymmetricSpectrum) {k : ℕ} (s : 𝔪 k ⟶ 𝔪 k) : (evSpectrum k).obj X ⟶ (evSpectrum k).obj X :=
  X.X.functor.map s

/-- **The sign law on `σ1`-suspension classes.** -/
def SignP (X : SymmetricSpectrum) (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) : Prop :=
  ∀ (r : ℕ) (y : Ω^ (Fin (r + 1)) (|((evSpectrum m).obj X).right|) (rbase _)),
    CubeSwap.cls (basedLoopMap (SSet.toTop.map (actX X s).right).hom (rbase_map _) (Sg X m y)) =
      CubeSwap.cls (Sg X m y) ^ ((Equiv.Perm.sign s.toEquiv : ℤˣ) : ℤ)

/-- **The cube of the second transition.** -/
lemma cube_uR (W : SymmetricSpectrum) (m : ℕ) {r : ℕ}
    (x : Ω^ (Fin r) (|((ihom C).obj ((evSpectrum (1 + m)).obj W)).right|) (rbase _)) :
    cube2L ((evSpectrum (1 + 1 + m)).obj W)
        (basedLoopMap (SSet.toTop.map (uR W m).right).hom (rbase_map _) x) =
      GenLoop.congr _ (swL r) (basedLoopMap (SSet.toTop.map (zrelG 1 1 m W).right).hom (rbase_map _)
        (Sg W (1 + m) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht) x))) := by
  refine (cube2L_uGen _ _ _ x).trans ?_
  congr 1
  exact sLoop_comp _ _ _ _ _ _ _ _ (fun v => rPsi_comp _ _ v) _

/-- `τ n` read through the block associator. -/
def tau2 (n : ℕ) : 𝔪 (1 + (1 + n)) ⟶ 𝔪 (1 + (1 + n)) :=
  (α_ (𝔪 1) (𝔪 1) (𝔪 n)).inv ≫ ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n) ≫ (α_ (𝔪 1) (𝔪 1) (𝔪 n)).hom

lemma zrel_tau (n : ℕ) (W : SymmetricSpectrum) :
    zrelG 1 1 n W ≫ actτ n W = actX W (tau2 n) ≫ zrelG 1 1 n W := by
  have h : (α_ (𝔪 1) (𝔪 1) (𝔪 n)).inv ≫ ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n) =
      tau2 n ≫ (α_ (𝔪 1) (𝔪 1) (𝔪 n)).inv := by
    simp only [tau2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ((W.X.functor.map_comp _ _).symm.trans (congrArg W.X.functor.map h)).trans (W.X.functor.map_comp _ _)

lemma sign_tau2 (n : ℕ) : Equiv.Perm.sign (tau2 n).toEquiv = -1 := by
  have e : (α_ (𝔪 1) (𝔪 1) (𝔪 n)).inv.toEquiv = (α_ (𝔪 1) (𝔪 1) (𝔪 n)).hom.toEquiv.symm := by
    have h := congrArg (fun f => FiniteBijection.Hom.toEquiv f) (α_ (𝔪 1) (𝔪 1) (𝔪 n)).inv_hom_id
    simp only [FiniteBijection.toEquiv_comp, FiniteBijection.toEquiv_id] at h
    exact Equiv.ext fun x => (Equiv.eq_symm_apply _).mpr (congrArg (fun e => e x) h)
  rw [tau2, FiniteBijection.toEquiv_comp, FiniteBijection.toEquiv_comp, e, ← Equiv.trans_assoc,
    Equiv.Perm.sign_symm_trans_trans]
  exact sign_tau n

/-- The cube of the second tower transition in the twist coordinates. -/
lemma cube_trans (W : SymmetricSpectrum) (n : ℕ) {r : ℕ}
    (p : Ω^ (Fin r) (|((evSpectrum n).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    cube2L ((evSpectrum (1 + 1 + n)).obj W)
      (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ W) ≫
        (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W).right).hom (rbase_map _)
        (basedLoopMap (SSet.toTop.map ((evSpectrum n).map ((ihom F1C).map (rMap W))).right).hom
          (rbase_map _) p)) =
      GenLoop.congr _ (swL r) (basedLoopMap (SSet.toTop.map (zrelG 1 1 n W).right).hom (rbase_map _)
        (Sg W (1 + n) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
          (basedLoopMap (SSet.toTop.map ((cotLevelIso 1 C n).hom.app W).right).hom (rbase_map _) p)))) := by
  have hR : (evSpectrum n).map ((ihom F1C).map (rMap W)) ≫ ((evSpectrum n).map (TwistBlock.Ψ W) ≫
      (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W) = (cotLevelIso 1 C n).hom.app W ≫ uR W n := by
    rw [← Category.assoc, ← Functor.map_comp]
    exact Rr_twist n W
  rw [blm_comp, blm_congr hR, ← blm_comp]
  exact cube_uR W n _

/-- **The twist fixes the transition image, from the sign law.** -/
theorem twQ_of_signP (W : SymmetricSpectrum) (hW : IsLevelKan W) (hP : ∀ n, SignP W (1 + n) (tau2 n)) :
    TwQ W := by
  intro n r p
  have := kan_lev hW (1 + 1 + n)
  rw [blm_ev_comp]
  have hR : (evSpectrum n).map ((ihom F1C).map (rMap W)) ≫ ((evSpectrum n).map (TwistBlock.Ψ W) ≫
      (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W) = (cotLevelIso 1 C n).hom.app W ≫ uR W n := by
    rw [← Category.assoc, ← Functor.map_comp]
    exact Rr_twist n W
  set p' := basedLoopMap (SSet.toTop.map ((cotLevelIso 1 C n).hom.app W).right).hom (rbase_map _) p
  set Y := Sg W (1 + n) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht) p')
  have hcube : cube2L ((evSpectrum (1 + 1 + n)).obj W)
      (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ W) ≫
        (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W).right).hom (rbase_map _)
        (basedLoopMap (SSet.toTop.map ((evSpectrum n).map ((ihom F1C).map (rMap W))).right).hom
          (rbase_map _) p)) =
      GenLoop.congr _ (swL (r + 1)) (basedLoopMap (SSet.toTop.map (zrelG 1 1 n W).right).hom (rbase_map _) Y) := by
    rw [blm_comp, blm_congr hR, ← blm_comp]
    exact cube_uR W n p'
  have hS := hP n (r + 1) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht) p')
  rw [sign_tau2, Units.val_neg, Units.val_one, zpow_neg_one] at hS
  have hT : CubeSwap.cls (cube2L _ (basedLoopMap (SSet.toTop.map ((evSpectrum n).map
      ((RTwist.twist W).hom ≫ TwistBlock.Ψ W) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W).right).hom
        (rbase_map _) (basedLoopMap (SSet.toTop.map ((evSpectrum n).map ((ihom F1C).map (rMap W))).right).hom
              (rbase_map _) p))) =
      CubeSwap.cls (cube2L ((evSpectrum (1 + 1 + n)).obj W)
          (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ W) ≫
            (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W).right).hom (rbase_map _)
            (basedLoopMap (SSet.toTop.map ((evSpectrum n).map ((ihom F1C).map (rMap W))).right).hom
              (rbase_map _) p))) := by
    rw [cls_cube2L_twist, hcube, CubeSwap.congr_swap_eq_inv _ _ (swL_ne (r + 1))]
    simp only [inv_inv]
    rw [← SignTransport.cls_basedLoopMap, blm_comp, blm_congr (zrel_tau n W), ← blm_comp,
      SignTransport.cls_basedLoopMap, hS, map_inv, ← SignTransport.cls_basedLoopMap]
  have e : (evSpectrum n).map ((RTwist.twist W).hom ≫ TwistBlock.Ψ W) ≫
      (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W = (evSpectrum n).map (RTwist.twist W).hom ≫
        ((evSpectrum n).map (TwistBlock.Ψ W) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app W) := by
    rw [Functor.map_comp, Category.assoc]
  rw [blm_congr e, ← blm_comp] at hT
  exact cls_blm_iso_inj _ _ _ (cls_cube2L_inj _ _ _ hT)

end StableAdams.ConnectiveComplexKTheory.SymStab.SignSusp
