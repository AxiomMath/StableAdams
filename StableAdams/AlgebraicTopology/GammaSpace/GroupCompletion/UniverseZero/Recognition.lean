module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.FundamentalGroup
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationFoldAction
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.LevelOneZigzag
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.AcyclicFiberCriterion
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PositiveLevels
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.LocalizedModuleConverse
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.RectifiedTranslation
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived group-completion recognition criterion for an arbitrary special Γ-map

Let `φ : A ⟶ B` be a map of special Γ-spaces (universe `0`) with `B` grouplike. `A` is NOT assumed grouplike.
Assume:
* **components**: `π₀ A(𝟏) → π₀ B(𝟏)` (the canonical component monoid map `pi0Can`) is the group completion,
  i.e. it is initial among monoid maps from `π₀ A(𝟏)` to commutative groups;
* **homology**: for some vertex `v` of `A(𝟏)`, in every degree `q`, `H_q(φ(𝟏); ℤ)` is the sequential colimit of
  `H_q(A(𝟏))` along the Γ-fold action of `v` (`SeqData`). The target action, by `φ(v)`, is bijective.

Then **`nabla_stable_of_seqData`**: `∇(φ)` is a stable weak equivalence.

The proof is the McDuff–Segal route, with an arbitrary `φ`:
* `nabla_stable_of_fibre_acyclic`: level one suffices (`nabla_stable_weak_of_one`); the levels are path-connected
  (`pathConnectedSpace_nablaLevel`); `π₁` is bijective by `pi1_bijective_of_pi0_groupCompletion`; and the homotopy
  fibres are acyclic (`weak_of_fibre_acyclic`);
* `nabla_stable_of_rect_seq`: fibre acyclicity comes from the strict-monoid rectification
  (`tAcyclic_hofib_nablaOne`). The translation hypotheses are discharged by `GrouplikeOmegaSpectrum.rInv_AB` of the grouplike `B`;
* `nabla_stable_of_act`: rectified translations are carried to Γ-fold actions (`eH_lT`, `eH_natural`,
  `UniverseGeneralGammaRectification.zR_natural`);
* `zL_wLift` and `UniverseGeneralGammaRectification.zL_natural` locate the vertex.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Gen

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma RectBar SBar FibreAcyclic Pi1Gen Levels StableAdams.ConnectiveComplexKTheory.HomologicalFibre
  StableAdams.ConnectiveComplexKTheory.HZ.Whitehead StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport

variable {A B : GammaSpace.{0}} (hA : A.IsSpecial) (hB : B.IsSpecial)
  (hg : IsGrouplike (GrouplikeOmegaSpectrum.spB B hB)) (φ : A ⟶ B)

/-- The component group-completion hypothesis on `φ`. -/
def Pi0GroupCompletion : Prop :=
  ∀ (G : Type) [CommGroup G] (f : (lev (srcSp A hA) 1).π₀ →* G),
    ∃! g : (lev (srcSp B hB) 1).π₀ →* G, g.comp (pi0Can hA hB φ) = f

/-- The image of a vertex of the middle object of `A` in that of `B`. -/
abbrev wMap (w₀ : (PtSSet.toSSet.obj ((WB A).A.obj.obj (PiSegal.P 1))) _⦋0⦌) :
    (PtSSet.toSSet.obj ((WB B).A.obj.obj (PiSegal.P 1))) _⦋0⦌ :=
  (PtSSet.toSSet.map ((WBmap φ).f.hom.app (PiSegal.P 1))).app _ w₀

include hg

/-- **Fibre-acyclic recognition** for an arbitrary `φ`. -/
theorem nabla_stable_of_fibre_acyclic (hπ : Pi0GroupCompletion hA hB φ)
    (hF : ∀ x : SSet.toTop.obj (PtSSet.toSSet.obj (A.nabla.E 1)), ∀ m, 0 < m →
      Subsingleton (singH ℤ (fiberTop
        (endP (rl (GammaSpace.nablaMap φ) 1)) (rl (GammaSpace.nablaMap φ) 1 x)) m)) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  have i1 : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (A.nabla.E 1))) :=
    GammaConnectivity.pathConnectedSpace_nablaLevel A 0
  have i2 : PathConnectedSpace (SSet.toTop.obj (PtSSet.toSSet.obj (B.nabla.E 1))) :=
    GammaConnectivity.pathConnectedSpace_nablaLevel B 0
  have h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (rl (GammaSpace.nablaMap φ) 1)
      (rl_pt (GammaSpace.nablaMap φ) 1)) := by
    have h0 := pi1_bijective_of_pi0_groupCompletion hA hB φ hg hπ
    change Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (rl (GammaSpace.nablaMap φ) 1)
      (rl_pt (GammaSpace.nablaMap φ) 1)) at h0
    rwa [hgMap_eq_sffc] at h0
  exact nabla_stable_weak_of_one hA hB φ
    (@weak_of_fibre_acyclic _ _ (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f 1)) i1 i2 (A.nabla.rb 1) _
      (rl_pt (GammaSpace.nablaMap φ) 1) h hF)

/-- **Recognition from the rectified strict monoid map**: `H_*` of `sMonMap (ABmap φ)` is the sequential colimit
along right translation by a vertex `ℓ`, in every degree. -/
theorem nabla_stable_of_rect_seq (hπ : Pi0GroupCompletion hA hB φ) (ℓ : (sMon (AB A)).obj (op ⦋0⦌))
    (hS : ∀ q, SeqData (SSet.homologyMap (rTr ℓ).g Zc q).hom
      (SSet.homologyMap (rTrVia (sMonMap (ABmap φ)) ℓ).g Zc q).hom
      (SSet.homologyMap (kVia (sMonMap (ABmap φ))).g Zc q).hom) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  have hR := GrouplikeOmegaSpectrum.rInv_AB B hB hg
  refine nabla_stable_of_fibre_acyclic hA hB hg φ hπ fun x m hm =>
    tAcyclic_hofib_nablaOne φ hA hB ℓ (weak_lTr_sMon hR) (quasiIso_rTrVia _ hR ℓ)
      (fun q y => ?_) (fun q x x' h => ?_) x m hm
  · obtain ⟨k, x, hx⟩ := (hS q).2.2.1 y
    exact ⟨k, x, (Module.End.pow_apply _ k y).symm.trans hx⟩
  · obtain ⟨k, hk⟩ := (hS q).2.2.2 x x' h
    exact ⟨k, (Module.End.pow_apply _ k x).symm.trans (hk.trans (Module.End.pow_apply _ k x'))⟩

/-- **Recognition from the Γ-fold actions** at a vertex of the middle object. -/
theorem nabla_stable_of_act (hπ : Pi0GroupCompletion hA hB φ)
    (w₀ : (PtSSet.toSSet.obj ((WB A).A.obj.obj (PiSegal.P 1))) _⦋0⦌)
    (hS : ∀ q, SeqData (actH A hA ((UniverseGeneralGammaRectification.zL A).app _ w₀) q).hom
      (actH B hB ((UniverseGeneralGammaRectification.zL B).app _ (wMap φ w₀)) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) Zc q).hom) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  refine nabla_stable_of_rect_seq hA hB hg φ hπ ((UniverseGeneralGammaRectification.zR A).app _ w₀) fun q => ?_
  let eK := (eH A hA q).toLinearEquiv
  let eS := (eH B hB q).toLinearEquiv
  have hK := eH_lT A hA w₀ q
  have hS' := eH_lT B hB (wMap φ w₀) q
  have hN := eH_natural hA hB φ q
  have hz : (sMonMap (ABmap φ)).app _ ((UniverseGeneralGammaRectification.zR A).app _ w₀) = (UniverseGeneralGammaRectification.zR B).app _ (wMap φ w₀) :=
    (congrArg (fun ψ => ψ.app (op ⦋0⦌) w₀) (UniverseGeneralGammaRectification.zR_natural φ)).symm
  refine SeqLoc.seqData_congr _ eK.symm eS.symm (fun x => ?_) (fun y => ?_) (fun x => ?_) (hS q)
  · apply eK.injective
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (fun g => g.hom (eK.symm x)) hK
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change _ = (eH A hA q).hom.hom
      ((SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR A).app _ w₀)) Zc q).hom (eK.symm x))
    rw [this]
    change _ = (actH A hA _ q).hom (eK (eK.symm x))
    rw [LinearEquiv.apply_symm_apply]
  · apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (fun g => g.hom (eS.symm y)) hS'
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change _ = (eH B hB q).hom.hom
      ((SSet.homologyMap (GrouplikeOmegaSpectrum.lT (C := AB B) ((sMonMap (ABmap φ)).app _ ((UniverseGeneralGammaRectification.zR A).app _ w₀))) Zc q).hom
        (eS.symm y))
    rw [hz, this]
    change _ = (actH B hB _ q).hom (eS (eS.symm y))
    rw [LinearEquiv.apply_symm_apply]
  · apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (fun g => g.hom (eK.symm x)) hN
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change _ = (eH B hB q).hom.hom
      ((SSet.homologyMap (PtSSet.toSSet.map (ABmap φ).f) Zc q).hom (eK.symm x))
    rw [← this]
    change _ = (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) Zc q).hom (eK (eK.symm x))
    rw [LinearEquiv.apply_symm_apply]

/-- **The derived group-completion recognition criterion.** For special `A`, grouplike special `B`, and
`φ : A ⟶ B` which is the group completion on components, `∇(φ)` is a stable weak equivalence as soon as, for one
vertex `v` of `A(𝟏)`, `H_*(φ(𝟏); ℤ)` is the sequential colimit along the Γ-fold action of `v` in every degree. -/
theorem nabla_stable_of_seqData (hπ : Pi0GroupCompletion hA hB φ)
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌)
    (hS : ∀ q, SeqData (actH A hA v q).hom
      (actH B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) Zc q).hom) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  let w₀ := wLift A v
  have hK : (UniverseGeneralGammaRectification.zL A).app _ w₀ = v := zL_wLift A v
  have hB' : (UniverseGeneralGammaRectification.zL B).app _ (wMap φ w₀) = (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v := by
    have e := congrArg (fun ψ => ψ.app (op ⦋0⦌) w₀) (UniverseGeneralGammaRectification.zL_natural φ)
    refine e.trans ?_
    change (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ ((UniverseGeneralGammaRectification.zL A).app _ w₀) = _
    rw [hK]
  refine nabla_stable_of_act hA hB hg φ hπ w₀ fun q => ?_
  rw [hK, hB']
  exact hS q

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Gen
