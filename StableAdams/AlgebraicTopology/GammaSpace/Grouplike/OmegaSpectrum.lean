module

public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.LoopSpace
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.PowerDiagramPathSquare
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grouplike special Γ-spaces give `Ω`-spectra

For a special Γ-space `B : GammaSpace.{u}` that is grouplike (`π₀|B(𝟏)|` a group), the level-zero adjoint structure map
`|∇(B)₀| → Ω|∇(B)₁|` is a weak homotopy equivalence (**`realAdjoint_nabla_zero_weak`**), hence
`∇(B)` is an `Ω`-spectrum (**`nabla_isOmegaSpectrum_of_grouplike`**); together with
`SegalSpectrification.nabla_isPositiveOmegaSpectrum` (all special `B`, positive levels).

This is Segal's delooping at level `0` (Segal, *Categories and cohomology theories*, Prop. 1.4,
grouplike case; Bousfield–Friedlander Thm. 4.2 for very special Γ-spaces): the only new input is
that every outer square of the delooping bisimplicial map `G(P) → G(S¹)` at `n = 0` is
homotopy cartesian (**`outerHC_proj_zero`**). It is proved by transporting the squares along the
zigzag `B ← WB → R(A_B)` (objectwise weak maps of reduced `𝒟`-diagrams) to the power
diagram of the strict rectification, where they are trivial-bundle squares whose fibre maps are
right translations, weak because `A_B` is grouplike (`rInv_AB`).
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp
open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification (SuppMono pairwise_fibL pairwise_blk_one fibL_comp_of_suppMono idLab idLab_map idLab_comp idLab_id cnt_mono suppMono_circle circLab)
open StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence (weak_of_hc_id derivedFibre_cancel pt0 const_app_zero fibIncl weak_of_fibrewise
  isPullback_whiskerLeft_snd hc_of_fibrewise)

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalPath
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalDeloop StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalOmega StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.GammaSpace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

attribute [local instance] KanQuillen.modelCategory

/-! ### `A ↦ diag B(A ∧ S⁰)` is `B` -/

lemma val_smashPair_right_one {m : ℕ} (s : Fin (m + 1)) :
    (FinPt.smashPair (m := m) (n := 1) s 1).val = s.val := by
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
  · rw [FinPt.smashPair_zero_left]; rfl
  · rw [show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl, FinPt.smashPair_succ_succ]
    simp [finProdFinEquiv]

lemma smashRight_one_bijective (A : FinPt) :
    Function.Bijective (FinPt.smashRight A (FinPt.of 1) 1).toFun := by
  refine ⟨fun s s' h => Fin.ext ?_, fun k => ⟨⟨k.val, ?_⟩, Fin.ext ?_⟩⟩
  · have := congrArg Fin.val h
    rwa [FinPt.smashRight_toFun, FinPt.smashRight_toFun, val_smashPair_right_one,
      val_smashPair_right_one] at this
  · have := k.isLt
    change k.val < A.n * 1 + 1 at this
    omega
  · rw [FinPt.smashRight_toFun, val_smashPair_right_one]

variable (B : GammaSpace.{u})

/-- The comparison `B(A) → diag B(A ∧ S⁰)`, `x ↦ B(a ↦ a ∧ 1)(x)`. -/
def rhoD : B.obj ⋙ PtSSet.toSSet ⟶ Dt B 0 where
  app A :=
    { app K := TypeCat.ofHom fun x => B.act (FinPt.smashRight A (FinPt.of 1) 1) K x
      naturality K L θ := by
        ext x
        change B.act (FinPt.smashRight A (FinPt.of 1) 1) L (((B.obj.obj A).map θ).toFun x) =
          ((B.obj.obj (FinPt.smashObj A (FinPt.of 1))).map θ).toFun
            (B.act (FinPt.smashHom (𝟙 A) (𝟙 (FinPt.of 1))) K
              (B.act (FinPt.smashRight A (FinPt.of 1) 1) K x))
        have h1 : FinPt.smashHom (𝟙 A) (𝟙 (FinPt.of 1)) = 𝟙 _ :=
          FinPt.smash_hom_ext fun i j => by simp
        rw [h1]
        erw [B.act_id]
        exact B.act_naturality _ θ x }
  naturality A A' f := by
    ext K x
    change B.act (FinPt.smashRight A' (FinPt.of 1) 1) K (B.act f K x) =
      B.act (FinPt.smashHom f (𝟙 _)) K (B.act (FinPt.smashRight A (FinPt.of 1) 1) K x)
    exact ((B.act_comp _ _ K x).symm.trans (congrArg (fun φ => B.act φ K x)
      (FinPt.smashRight_naturality f (𝟙 (FinPt.of 1)) 1).symm)).trans (B.act_comp _ _ K x)

lemma rhoD_weak (A : FinPt) : SSetW.IsWeakEquivalence ((rhoD B).app A) := by
  suffices h : IsIso ((rhoD B).app A) from SSetW.isWeakEquivalence_of_isIso _
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  rw [isIso_iff_bijective]
  let f : A ⟶ FinPt.smashObj A (FinPt.of 1) := FinPt.smashRight A (FinPt.of 1) 1
  let e := Equiv.ofBijective _ (smashRight_one_bijective A)
  let ginv : FinPt.smashObj A (FinPt.of 1) ⟶ A :=
    ⟨e.symm, e.symm_apply_eq.2 (FinPt.smashRight A (FinPt.of 1) 1).map_zero.symm⟩
  have h1 : f ≫ ginv = 𝟙 _ := FinPt.hom_ext fun s => e.symm_apply_apply s
  have h2 : ginv ≫ f = 𝟙 _ := FinPt.hom_ext fun s => e.apply_symm_apply s
  refine ⟨fun (x : ((B.obj.obj A).obj K).X) (y : ((B.obj.obj A).obj K).X) hxy => ?_,
    fun (y : ((B.obj.obj (FinPt.smashObj A (FinPt.of 1))).obj K).X) => ⟨B.act ginv K y, ?_⟩⟩
  · have hxy' : B.act f K x = B.act f K y := hxy
    calc x = B.act (f ≫ ginv) K x := by rw [h1]; exact (B.act_id K x).symm
      _ = B.act ginv K (B.act f K x) := B.act_comp _ _ K x
      _ = B.act ginv K (B.act f K y) := by rw [hxy']
      _ = B.act (f ≫ ginv) K y := (B.act_comp _ _ K y).symm
      _ = y := by rw [h1]; exact B.act_id K y
  · change B.act f K (B.act ginv K y) = y
    calc B.act f K (B.act ginv K y) = B.act (ginv ≫ f) K y := (B.act_comp _ _ K y).symm
      _ = y := by rw [h2]; exact B.act_id K y

/-! ### The outer squares at level `0` -/

variable {B}

/-- **Every outer square of the level-`0` delooping map `G(P) → G(S¹)` is homotopy cartesian**
for a special grouplike Γ-space. -/
theorem outerHC_proj_zero (hB : B.IsSpecial) (hg : CoherentGamma.IsGrouplike (spB B hB)) :
    ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), MappingComplexComponents.OuterHC (proj B 0) θ := by
  intro q q' θ
  have hR : PSq (UniverseGeneralGammaRectification.PowerDiag.powerDiagram.obj (AB B)) θ := psq_powerDiagram (rInv_AB B hB hg) θ
  have hW : PSq (WB B) θ := (psq_iff_of_diagWeak (chiB B)
    (chi_weak (XB B) ((isSpecialPi_XB_iff B).2 hB)) θ).2 hR
  have hX : PSq (XB B) θ := (psq_iff_of_diagWeak (epsB B) (epsD_weak (XB B)) θ).1 hW
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    ((rhoD B).app (circle.obj q)) ((rhoD B).app (pathObj.obj q')) ((rhoD B).app (circle.obj q'))
    ((rhoD B).app (pathObj.obj q)) ?_ ?_ ?_ ?_ (rhoD_weak B _) (rhoD_weak B _) (rhoD_weak B _)
    (rhoD_weak B _)).1 hX
  · exact (rhoD B).naturality _
  · exact (rhoD B).naturality _
  · exact (rhoD B).naturality _
  · exact (rhoD B).naturality _

/-! ### Segal's delooping at level `0` -/

/-- **The level-`0` delooping square is homotopy cartesian** (special grouplike `B`). -/
theorem nablaSquare_hc_zero (hB : B.IsSpecial) (hg : CoherentGamma.IsGrouplike (spB B hB)) :
    IsHomotopyCartesian sSetFact (PtSSet.basepoint (B.nablaLevel (0 + 1)))
      (diag.map (proj B 0) ≫ (diagCircleIso B 0).hom) (PtSSet.toStdZero _)
      (iota B 0 ≫ ConstantPositiveRunCompletion.vertexChart (G B 0 pathObj) 0 0) (square_w B 0) := by
  have := isIso_smashIn_one B 0
  have := isIso_ptY B 0
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (ptY B 0) (𝟙 _) (diagCircleIso B 0).inv (iota B 0) (base_w B 0)
    (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
    (pt_w B 0) (by simp) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_of_isIso _)).2
    (ConstantPositiveRunCompletion.vertex_hc _ (outerHC_proj_zero hB hg) 0 0)

/-- **The realized level-`0` adjoint structure map of `∇(B)` is a weak homotopy equivalence**
(special grouplike `B`). -/
theorem realAdjoint_nabla_zero_weak (hB : B.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB B hB)) :
    IsWeakHomotopyEquivalence (B.nabla.realAdjoint 0) := by
  have hHC := (RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized _ _ _ _ _).1 (nablaSquare_hc_zero hB hg)
  set c := diagBase B 0 pathObj
  set κ := diag.map (pathAugDt B 0).hom ≫ (MonadicBarRectification.Cyl.diagConstIso (pathAugDt B 0).right).hom
  have hκ : SSetW.IsWeakEquivalence κ := weak_diag_pathAug B 0
  have hcκ : IsIso (c ≫ κ) := by
    refine ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      ?_⟩⟩
    ext K x
    exact @Subsingleton.elim _ (subsingleton_Dt_of_n_eq_zero B 0 (FinPt.of 0) rfl K) _ _
  have hc : SSetW.IsWeakEquivalence c :=
    SSetW.IsWeakEquivalence.of_comp_left hκ (SSetW.isWeakEquivalence_of_isIso _)
  have hcq : c ≫ diag.map (proj B 0) ≫ (diagCircleIso B 0).hom =
      PtSSet.basepoint (B.nablaLevel (0 + 1)) := by
    ext K x
    exact (((Dfun B 0).map (pathProj.app K)).app K).map_point
  let H : C(|PtSSet.toSSet.obj (B.nablaLevel 0)| × I, |diag.obj (G B 0 pathObj)|) :=
    ⟨fun p => RestrictedEndRoofComparison.rz (tau B 0) ((productHomeoOfCompact _ _).symm
        (p.1, Spectrum.intervalHomeo p.2)),
      (RestrictedEndRoofComparison.rz (tau B 0)).continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
        (continuous_fst.prodMk (Spectrum.intervalHomeo.continuous.comp continuous_snd)))⟩
  refine isWeakHomotopyEquivalence_loop _ _ _ _ _ hHC z₀ z₀ (RestrictedEndRoofComparison.rz c) hc rfl ?_ H ?_ ?_ _ ?_
  · rw [RestrictedEndRoofComparison.rz_comp_apply, hcq]
  · intro x
    change RestrictedEndRoofComparison.rz (tau B 0) ((coordEquiv _ _).symm (x, Spectrum.intervalHomeo 0)) = _
    rw [intervalHomeo_vertex B 0 1 0 Spectrum.intervalHomeo_zero, RestrictedEndRoofComparison.rz_comp_apply,
      vtx_one_tau, ← RestrictedEndRoofComparison.rz_comp_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  · intro x
    change RestrictedEndRoofComparison.rz (tau B 0) ((coordEquiv _ _).symm (x, Spectrum.intervalHomeo 1)) = _
    rw [intervalHomeo_vertex B 0 0 1 Spectrum.intervalHomeo_one, RestrictedEndRoofComparison.rz_comp_apply,
      vtx_zero_tau]
  · intro x t
    have key := congrArg (fun φ => (SSet.toTop.map φ)
      ((productHomeoOfCompact _ _).symm (x, Spectrum.intervalHomeo t))) (tau_comp_proj B 0)
    exact key.symm.trans (RestrictedEndRoofComparison.rz_comp_apply (tau B 0) _ _).symm

/-- **A special grouplike Γ-space has an `Ω`-spectrum `∇(B)`** (Segal Prop. 1.4, grouplike
case): every realized adjoint structure map `|∇(B)ₙ| → Ω|∇(B)ₙ₊₁|` is a weak homotopy
equivalence. -/
theorem nabla_isOmegaSpectrum_of_grouplike (hB : B.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB B hB)) :
    (nablaFunctor.obj B).IsOmegaSpectrum := by
  intro n
  rcases n with _ | m
  · exact realAdjoint_nabla_zero_weak hB hg
  · exact nabla_isPositiveOmegaSpectrum B hB (m + 1) (Nat.succ_pos m)

/-- **For a special grouplike Γ-space the unit `∇(B) → Q ∇(B)` is a level weak equivalence.** -/
theorem nabla_qUnit_levelWeak_of_grouplike (hB : B.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB B hB)) :
    Spectrum.IsLevelWeakEquivalence (Spectrum.qUnitNat.app (nablaFunctor.obj B)) :=
  TwoSidedGrothendieckInvariance.isLevelWeak_qUnit_of_isOmegaSpectrum (nabla_isOmegaSpectrum_of_grouplike hB hg)

/-- **Zero space**: for a special grouplike Γ-space, `B(𝟏) ≅ ∇(B)₀ → (Q ∇(B))₀` is a weak
equivalence (the Segal group-completion comparison is an equivalence
when `B` is already grouplike). -/
theorem zeroSpace_qUnit_weak_of_grouplike (hB : B.IsSpecial)
    (hg : CoherentGamma.IsGrouplike (spB B hB)) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map B.nablaZeroIso.inv ≫
      PtSSet.toSSet.map ((Spectrum.qUnitNat.app (nablaFunctor.obj B)).f 0)) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp (nabla_qUnit_levelWeak_of_grouplike hB hg 0)

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
