module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open scoped Topology Topology.Homotopy Simplicial unitInterval ContinuousMap

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum

variable {E F : Spectrum.{u}}

lemma bijective_level_of_stableDegree (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) {f : E ⟶ F}
    (q : ℤ) (hf : Function.Bijective (stableHomotopyGroupMap f q)) (k : ℕ) :
    Function.Bijective (lev f (stableN0 q + k) (stableS0 q + k + 2)) := by
  have hsucc : ∀ (G : Spectrum.{u}), G.IsOmegaSpectrum → ∀ k k' (h : k ≤ k'),
      Function.Bijective ((G.stableDiagram q).map (homOfLE h)) := by
    intro G hG
    refine bijective_map_of_succ _ fun k => ?_
    rw [stableDiagram_map_succ]
    exact (Additive.ofMul.bijective.comp
      (bijective_suspMap hG (stableN0 q + k) (stableS0 q + k + 1))).comp
      Additive.toMul.bijective
  have hιE := bijective_colimit_ι _ (hsucc E hE) k
  have hιF := bijective_colimit_ι _ (hsucc F hF) k
  have hst : Function.Bijective (stableHomotopyGroupMap f q) :=
    hf
  have hcomm : ⇑(colimit.ι (F.stableDiagram q) k) ∘ ⇑((stableDiagramMap f q).app k) =
      ⇑(stableHomotopyGroupMap f q) ∘ ⇑(colimit.ι (E.stableDiagram q) k) := by
    funext a
    change (((stableDiagramMap f q).app k) ≫ colimit.ι (F.stableDiagram q) k) a =
      (colimit.ι (E.stableDiagram q) k ≫ stableHomotopyGroupMap f q) a
    exact (ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap f q) k) a).symm
  have h1 : Function.Bijective ((stableDiagramMap f q).app k) := by
    have h2 : Function.Bijective (⇑(colimit.ι (F.stableDiagram q) k) ∘
        ⇑((stableDiagramMap f q).app k)) := by
      rw [hcomm]; exact hst.comp hιE
    exact (Function.Bijective.of_comp_iff' hιF _).1 h2
  have h3 : ⇑((stableDiagramMap f q).app k) =
      Additive.ofMul ∘ lev f (stableN0 q + k) (stableS0 q + k + 2) ∘ Additive.toMul := by
    funext a
    rfl
  rw [h3] at h1
  have h4 := (Function.Bijective.of_comp_iff' Additive.ofMul.bijective _).1 h1
  exact (Function.Bijective.of_comp_iff _ Additive.toMul.bijective).1 h4


open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak in
theorem bijective_pathPost_positive {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) (k : ℕ)
    (h : Function.Bijective (homotopyGroupMap (Fin (k + 2)) g x)) (γ : Path x x) :
    Function.Bijective (homotopyGroupMap (Fin (k + 1)) (pathPost g hg) γ) := by
  -- at `refl · γ`
  have hT := isWeakHomotopyEquivalence_transR (x := x) γ
  have hT' := isWeakHomotopyEquivalence_transR (x := y) (pathPost g hg γ)
  have h0 := bijective_pathPost_refl g hg k h
  have hC2 : Function.Bijective (homotopyGroupMap (Fin (k + 1))
      ((transR (pathPost g hg γ)).comp (pathPost g hg)) (Path.refl x)) := by
    rw [homotopyGroupMap_comp]
    exact (hT'.2 k _).comp h0
  have hC1 := (bijective_homotopyGroupMap_congr (pathPost_comp_transR g hg γ).symm _).1 hC2
  rw [homotopyGroupMap_comp] at hC1
  have hγ : Function.Bijective (homotopyGroupMap (Fin (k + 1)) (pathPost g hg)
      ((Path.refl x).trans γ)) :=
    (Function.Bijective.of_comp_iff _ (hT.2 k (Path.refl x))).1 hC1
  -- move to `γ`
  let F := Path.Homotopy.reflTrans γ
  have hF : Continuous fun s : I => F.eval s :=
    Path.continuous_uncurry_iff.1 (F.continuous.comp continuous_id)
  let p : Path ((Path.refl x).trans γ) γ :=
    { toFun := fun s => F.eval s
      continuous_toFun := hF
      source' := Path.Homotopy.eval_zero F
      target' := Path.Homotopy.eval_one F }
  exact bijective_homotopyGroupMap_of_path (k + 1) (pathPost g hg) p hγ


set_option backward.isDefEq.respectTransparency false in
theorem zeroSpace_piOne_bijective (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) (f : E ⟶ F)
    (hf : Function.Bijective (stableHomotopyGroupMap f 1)) (x : SSet.toTop.obj (toSSet.obj (E.E 0))) :
    Function.Bijective (homotopyGroupMap (Fin 1) (realMap f 0).f x) := by
  have h2 : Function.Bijective (lev f 1 2) := by
    exact bijective_level_of_stableDegree hE hF 1 hf 0
  have hb := (lev_bijective_iff f 1 2).1 h2
  have hl := bijective_pathPost_positive (realMap f 1).f (realMap f 1).map_pt 0 hb (E.realAdjoint 0 x)
  have hsq : (F.realAdjoint 0).comp (realMap f 0).f =
      (pathPost (realMap f 1).f (realMap f 1).map_pt).comp (E.realAdjoint 0) := by
    ext e t
    exact realStruct_naturality f 0 e t
  have hc : Function.Bijective (homotopyGroupMap (Fin 1)
      ((pathPost (realMap f 1).f (realMap f 1).map_pt).comp (E.realAdjoint 0)) x) := by
    rw [homotopyGroupMap_comp]
    exact hl.comp ((hE 0).2 0 x)
  rw [← hsq, homotopyGroupMap_comp] at hc
  exact (Function.Bijective.of_comp_iff' ((hF 0).2 0 ((realMap f 0).f x)) _).1 hc

end StableAdams.EvenPicardSpectrum
