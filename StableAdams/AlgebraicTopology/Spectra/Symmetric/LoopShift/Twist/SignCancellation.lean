module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.TwoLoopCube
public import Mathlib.GroupTheory.Perm.Sign
public import StableAdams.Topology.Homotopy.HomotopyGroup.CubePermutationSign
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.Transport
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level twist on the last-coordinate two-loop cube

* `cube2L X p`: the two-loop cube of `Map_*(C ∧ C, X)` with the two circle coordinates in the
  last two places of `Iʳ⁺²` (the index layout of the retained suspension loops);
  `cube2L_pre_braid`: restriction along the circle swap `β_{C,C}` is the swap `swL r` of these
  two coordinates; `cube2L_post`: postcomposition with `g : X ⟶ X'` is `|g| ∘ -`;
* **`cube2L_twist`**, **`cls_cube2L_twist`**: under the level identification `Ψ ≫ cotLevelIso`, the
  level-`n` twist of `R (R Z)` is the coordinate swap followed by `|Z(τ n)|`, and on classes
  `[cube2L (twist ∘ p)] = |Z(τ n)|_* ([cube2L p]⁻¹)`;
* **`sign_tau`**: the transposition `τ n = β_{𝔪 1,𝔪 1} ▷ 𝔪 n` has sign `-1`;
* `rb_eq`: the retained base point of `|(U Z)_m|` is the realized base point of `Z_m`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TwistSign

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk

/-- The two-loop cube with the circle coordinates last. -/
def cube2L (X : PointedSSet.{0}) {r : ℕ} (p : Ω^ (Fin r) (|((ihom (C ⊗ C)).obj X).right|) (rbase _)) :
    Ω^ (Fin (r + 2)) (|X.right|) (rbase X) :=
  ⟨⟨fun y => rEv2 X (p (fun j => y (Fin.castSucc (Fin.castSucc j))),
      (y (Fin.castSucc (Fin.last r)), y (Fin.last (r + 1)))),
    (rEv2 X).continuous.comp ((p.1.continuous.comp
      (continuous_pi fun j => continuous_apply (Fin.castSucc (Fin.castSucc j)))).prodMk
      ((continuous_apply (Fin.castSucc (Fin.last r))).prodMk (continuous_apply (Fin.last (r + 1)))))⟩,
    fun y hy => by
      obtain ⟨k, hk⟩ := hy
      change rEv2 X (p (fun j => y (Fin.castSucc (Fin.castSucc j))),
        (y (Fin.castSucc (Fin.last r)), y (Fin.last (r + 1)))) = rbase X
      induction k using Fin.lastCases with
      | last => exact rEv2_endpoint_right X _ _ hk
      | cast k =>
        induction k using Fin.lastCases with
        | last => exact rEv2_endpoint_left X _ hk _
        | cast j =>
          rw [GenLoop.boundary p _ ⟨j, hk⟩]
          exact rEv2_base_map X _⟩

/-- The swap of the two circle coordinates. -/
abbrev swL (r : ℕ) : Equiv.Perm (Fin (r + 2)) := Equiv.swap (Fin.castSucc (Fin.last r)) (Fin.last (r + 1))

lemma swL_ne (r : ℕ) : (Fin.castSucc (Fin.last r) : Fin (r + 2)) ≠ Fin.last (r + 1) :=
  Fin.castSucc_lt_last _ |>.ne

lemma swL_cc {r : ℕ} (j : Fin r) : swL r (Fin.castSucc (Fin.castSucc j)) = Fin.castSucc (Fin.castSucc j) :=
  Equiv.swap_apply_of_ne_of_ne (fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h))
    (Fin.castSucc_lt_last _).ne

theorem cube2L_pre_braid (X : PointedSSet.{0}) {r : ℕ}
    (p : Ω^ (Fin r) (|((ihom (C ⊗ C)).obj X).right|) (rbase _)) :
    cube2L X (basedLoopMap (SSet.toTop.map ((pre (β_ C C).hom).app X).right).hom
      (rbase_map ((pre (β_ C C).hom).app X)) p) = GenLoop.congr _ (swL r) (cube2L X p) := by
  ext y
  change rEv2 X (SSet.toTop.map ((pre (β_ C C).hom).app X).right (p (fun j => y (Fin.castSucc (Fin.castSucc j)))),
    (y (Fin.castSucc (Fin.last r)), y (Fin.last (r + 1)))) =
    rEv2 X (p (fun j => y (swL r (Fin.castSucc (Fin.castSucc j)))),
      (y (swL r (Fin.castSucc (Fin.last r))), y (swL r (Fin.last (r + 1)))))
  rw [rEv2_pre]
  simp only [swL_cc, swL, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem cube2L_post {X X' : PointedSSet.{0}} (g : X ⟶ X') {r : ℕ}
    (p : Ω^ (Fin r) (|((ihom (C ⊗ C)).obj X).right|) (rbase _)) :
    cube2L X' (basedLoopMap (SSet.toTop.map ((ihom (C ⊗ C)).map g).right).hom
      (rbase_map ((ihom (C ⊗ C)).map g)) p) =
      basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) (cube2L X p) := by
  ext y
  exact rEv2_post g _ _

section twist

variable (n : ℕ) (Z : SymmetricSpectrum)

/-- **The twist on the last-coordinate two-loop cube.** -/
theorem cube2L_twist {r : ℕ}
    (p : Ω^ (Fin r) (|((evSpectrum n).obj ((ihom F1C).obj ((ihom F1C).obj Z))).right|) (rbase _)) :
    cube2L _ (basedLoopMap (SSet.toTop.map ((evSpectrum n).map
      ((RTwist.twist Z).hom ≫ TwistBlock.Ψ Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right).hom
        (rbase_map _) p) =
      basedLoopMap (SSet.toTop.map (actτ n Z).right).hom (rbase_map _)
        (GenLoop.congr _ (swL r) (cube2L ((evSpectrum (1 + 1 + n)).obj Z)
          (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ Z) ≫
            (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right).hom (rbase_map _) p))) := by
  rw [twist_loop, cube2L_pre_braid, cube2L_post, congr_basedLoopMap]

/-- **On classes**: `[cube2L (twist ∘ p)] = |Z(τ n)|_* ([cube2L p]⁻¹)`. -/
theorem cls_cube2L_twist {r : ℕ}
    (p : Ω^ (Fin r) (|((evSpectrum n).obj ((ihom F1C).obj ((ihom F1C).obj Z))).right|) (rbase _)) :
    CubeSwap.cls (cube2L _ (basedLoopMap (SSet.toTop.map ((evSpectrum n).map
      ((RTwist.twist Z).hom ≫ TwistBlock.Ψ Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right).hom
        (rbase_map _) p)) =
      basedHomotopyGroupHom (SSet.toTop.map (actτ n Z).right).hom (rbase_map _)
        (CubeSwap.cls (cube2L ((evSpectrum (1 + 1 + n)).obj Z)
          (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ Z) ≫
            (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right).hom (rbase_map _) p)))⁻¹ := by
  rw [cube2L_twist, SignTransport.cls_basedLoopMap, CubeSwap.congr_swap_eq_inv _ _ (swL_ne r)]

end twist

/-! ### The sign of the transposition -/

/-- **`τ n` is a transposition: its sign is `-1`.** -/
theorem sign_tau (n : ℕ) :
    Equiv.Perm.sign ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n).toEquiv = -1 := by
  rw [FiniteBijection.toEquiv_whiskerRight]
  change Equiv.Perm.sign ((finSumFinEquiv.symm.trans
    (((β_ (𝔪 1) (𝔪 1)).hom.toEquiv.sumCongr (Equiv.refl _)))).trans finSumFinEquiv) = -1
  rw [Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one]
  decide

variable (K : PointedSSet.{0})

/-- The retained base point of `|(U Z)_m|` is the realized base point of `Z_m`. -/
lemma rb_eq (Z : SymmetricSpectrum) (m : ℕ) : (forgetSeq.obj Z).rb m = rbase ((evSpectrum m).obj Z) := by
  change SSet.toTop.map (PtSSet.basepoint ((forgetSeq.obj Z).E m)) (stdSimplexHomeo 0 default) =
    SSet.toTop.map ((evSpectrum m).obj Z).hom (stdSimplexHomeo 0 default)
  have e : PtSSet.basepoint ((forgetSeq.obj Z).E m) = ((evSpectrum m).obj Z).hom := by
    ext K a
    exact (PointedSSet.hom_app _ K a).symm
  rw [e]
  rfl

end StableAdams.ConnectiveComplexKTheory.SymStab.TwistSign
