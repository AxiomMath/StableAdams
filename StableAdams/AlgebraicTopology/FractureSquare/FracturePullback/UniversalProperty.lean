module

public import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.Topology.Homotopy.HomotopyGroup.HomotopyInvariance
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized unit of the actual `𝒫_p`

* `varthetaR p K : |K| → |𝒫_p K|`, the realization of the simplicial unit `varthetaNat`, with
  `epsPU ∘ varthetaR = θ` (`epsPU_varthetaR`);
* for a simply connected Kan complex of finite type and an arbitrary vertex `x`: the unit
  calculation `varthetaR_pi`, `ℤ_(p)`-locality (`isLocal_R`), and a based homotopy equivalence
  `L_(p)|K| ≃ |𝒫_p K|` under `|K|` (`exists_basedHomotopyEquiv_LS`).
-/

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.CompactTest
open ContinuousMap
open scoped Topology

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### The realized unit at an arbitrary vertex -/

section Universal

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
  StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality StableAdams.GammaSpaceHomotopyTheory SSet

variable (p : ℕ) [hp : _root_.Fact p.Prime] (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌)
  (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (hfg : ∀ i, FGπ K x i)

/-- **The realized unit** `|K| → |𝒫_p K|` of the simplicial functor `pUFunctor p`. -/
def varthetaR : C(SSet.toTop.obj K, SSet.toTop.obj ((pUFunctor p).obj K)) :=
  (SSet.toTop.map ((varthetaNat p).app K)).hom

/-- The counit `|𝒫_p K| = |Sing (PUp p K)| → PUp p K`. -/
abbrev epsPU : C(SSet.toTop.obj ((pUFunctor p).obj K), PUp p K) :=
  (sSetTopAdj.counit.app (PUp p K)).hom

lemma varthetaNat_app : (varthetaNat p).app K = sSetTopAdj.homEquiv _ _ (thetaPU p K) := by
  rw [sSetTopAdj.homEquiv_unit]
  rfl

/-- **The counit after the realized unit is the topological unit** `θ`. -/
lemma epsPU_varthetaR : (epsPU p K).comp (varthetaR p K) = (thetaPU p K).hom := by
  have := sSetTopAdj.homEquiv_counit (g := sSetTopAdj.homEquiv _ _ (thetaPU p K))
  simp only [Equiv.symm_apply_apply] at this
  unfold varthetaR
  rw [varthetaNat_app]
  exact (congrArg TopCat.Hom.hom this).symm

include h0 h1 hfg in
/-- `|𝒫_p K|` is simply connected. -/
lemma simplyConnected_R : SimplyConnectedSpace (SSet.toTop.obj ((pUFunctor p).obj K)) := by
  have : SimplyConnectedSpace (PUp p K) := simplyConnected_PU p K x h0 h1 hfg
  exact (sc_sing_ratSing (⟨PUp p K, (thetaPU p K).hom (realPt K x)⟩ : PtSp.{u})).1

include h0 h1 hfg in
/-- **The realized unit calculation**: `π_{k+2}(|K|, x) ⊗ ℤ_(p) ≅ π_{k+2}(|𝒫_p K|, ϑ x)`,
`a ⊗ 1 ↦ ϑ_* a`. -/
theorem varthetaR_pi (k : ℕ) :
    ∃ ψ : Additive (π_ (k + 2) (SSet.toTop.obj K) (realPt K x)) ⊗[ℤ] PLocal.R p ≃+
        Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K)) (varthetaR p K (realPt K x))),
      ∀ t, ψ (t ⊗ₜ 1) = Additive.ofMul
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (varthetaR p K) rfl (Additive.toMul t)) := by
  obtain ⟨ψ, hψ⟩ := pU_pi p K x h0 h1 hfg k
  have hε : epsPU p K (varthetaR p K (realPt K x)) = (thetaPU p K).hom (realPt K x) :=
    DFunLike.congr_fun (epsPU_varthetaR p K) (realPt K x)
  let E : Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K)) (varthetaR p K (realPt K x))) ≃+
      Additive (π_ (k + 2) (PUp p K) ((thetaPU p K).hom (realPt K x))) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (epsPU p K) hε) (bijective_sffc01_transport _ _ hε
        (bij_sffc01_of_weakHE (KanQuillen.isWeakHomotopyEquivalence_counit _) (k + 1) _)))
  refine ⟨ψ.trans E.symm, fun t => ?_⟩
  apply E.injective
  refine (E.apply_symm_apply _).trans ?_
  refine (hψ t).trans ?_
  apply Additive.toMul.injective
  change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (thetaPU p K).hom rfl (Additive.toMul t) =
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (epsPU p K) hε
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (varthetaR p K) rfl (Additive.toMul t))
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
  exact StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (epsPU_varthetaR p K).symm _ _ _

include h0 h1 hfg in
lemma isLocal_R (k : ℕ) :
    LocalizationCalculus.IsLocal (SP p)
      (Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K)) (varthetaR p K (realPt K x)))) := by
  obtain ⟨ψ, -⟩ := varthetaR_pi p K x h0 h1 hfg k
  exact isLocal_of_addEquiv p ψ (isLocal_tensorPL p)

include h0 h1 hfg in
/-- **The comparison with `L_(p)|K|` is a based homotopy equivalence**: there is a based homotopy
equivalence `g : L_(p)|K| → |𝒫_p K|` with `g ∘ η ≃ ϑ` rel the base point. -/
theorem exists_basedHomotopyEquiv_LS :
    ∃ e : BasedHomotopyEquiv (LS.{u} (SP p) (XZ K x)) (SSet.toTop.obj ((pUFunctor p).obj K))
        (lsBase.{u} (SP p) (XZ K x)) (varthetaR p K (realPt K x)),
      HomotopicRel (e.toFun.comp (eta.{u} (SP p) (XZ K x))) (varthetaR p K) {realPt K x} := by
  have := simplyConnected_XZ K x h0 h1
  have := simplyConnected_R p K x h0 h1 hfg
  have hX := isClosedHEP_real K (realPt K x)
  have hXc := hasPointedCWType_real K (realPt K x)
  obtain ⟨hsc, hLc, hLh, -⟩ := NilpotentLocalization.localization_values (SP p) (XZ K x) hX hXc
  have hloc := isLocal_R p K x h0 h1 hfg
  have hZ : ∀ k : ℕ, Nonempty (Module (PLocal.R p)
      (Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K)) (varthetaR p K (realPt K x))))) :=
    fun k => NilpotentLocalization.nonempty_module_of_isLocal (SP p) (eP p) (hloc k)
  obtain ⟨g, hg0, hg⟩ := (NilpotentLocalization.localization_initial (SP p) (eP p) (XZ K x)
    (SSet.toTop.obj ((pUFunctor p).obj K)) (varthetaR p K (realPt K x)) hZ).1 (varthetaR p K) rfl
  have hw : IsCubicalWeakEquivalence g := by
    refine isCubicalWeakEquivalence_of_simplyConnected g (lsBase.{u} (SP p) (XZ K x)) fun k => ?_
    refine bijective_sffc01_of_bijective_map g hg0 ?_
    have hmap : HomotopyGroup.map (N := Fin (k + 2)) g hg0 = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg0 :=
      funext (SimplyConnectedRComparison.map_eq_sffc01 g hg0)
    rw [hmap]
    obtain ⟨ψ, hψ⟩ := varthetaR_pi p K x h0 h1 hfg k
    let ψX := NilpotentLocalization.piTensorEquiv (SP p) (eP p) (XZ K x) hX hXc k
    let gA : Additive (π_ (k + 2) (LS.{u} (SP p) (XZ K x)) (lsBase.{u} (SP p) (XZ K x))) →+
        Additive (π_ (k + 2) (SSet.toTop.obj ((pUFunctor p).obj K)) (varthetaR p K (realPt K x))) :=
      MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom g hg0)
    have hcomp : gA.comp ψX.toAddMonoidHom = ψ.toAddMonoidHom := by
      refine ext_of_isLocal p (hloc k) _ _ fun a => ?_
      change gA (NilpotentLocalization.piTensor (SP p) (eP p) (XZ K x) k (a ⊗ₜ 1)) = ψ (a ⊗ₜ 1)
      rw [NilpotentLocalization.piTensor_tmul_one, hψ]
      change Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg0
        (Additive.toMul (etaPi.{u} (SP p) (XZ K x) k a))) = _
      rw [toMul_etaPi]
      refine congrArg Additive.ofMul ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g hg0
        (eta.{u} (SP p) (XZ K x)) rfl (Additive.toMul a)).trans ?_)
      exact BasedHomotopyInvariance.map_eq_of_homotopicRel hg _ rfl (Additive.toMul a)
    have hbij : Function.Bijective gA := by
      have : (gA : _ → _) = ψ ∘ ψX.symm := by
        funext b
        have := DFunLike.congr_fun hcomp (ψX.symm b)
        simpa using this
      rw [this]
      exact ψ.bijective.comp ψX.symm.bijective
    exact Additive.toMul.bijective.comp (hbij.comp Additive.ofMul.bijective)
  obtain ⟨e, he⟩ := CWHEP.exists_basedHomotopyEquiv_of_weakEquivalence_cwType hLh
    (isClosedHEP_real _ _) (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType hLc)
    (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType (hasPointedCWType_real _ (varthetaR p K (realPt K x))))
    g hg0 hw
  exact ⟨e, he ▸ hg⟩

end Universal

end StableAdams.ArithmeticFractureSquare.ModP
