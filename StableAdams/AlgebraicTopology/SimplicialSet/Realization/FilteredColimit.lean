module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped Topology.Homotopy unitInterval

universe u v

namespace StableAdams.MonoidalStableHomotopyCategory

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ SSet.{u})

theorem realized_colimit_w {j k : J} (a : j ⟶ k) (z : |F.obj j|) :
    SSet.toTop.map (colimit.ι F k) (SSet.toTop.map (F.map a) z) =
      SSet.toTop.map (colimit.ι F j) z := by
  have h := congrArg (fun m ↦ SSet.toTop.map m z) (colimit.w F a)
  simpa only [Functor.map_comp, TopCat.comp_app] using h

theorem compact_factor_stage {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, |colimit F|)) :
    ∃ (j : J) (g : C(T, |F.obj j|)),
      ∀ t, SSet.toTop.map (colimit.ι F j) (g t) = f t := by
  obtain ⟨A, hA, g, hg⟩ := CompactFactor.compact_factor f
  obtain ⟨j, a, ha⟩ := KanCx.exists_factor F (A : SSet.{u}) A.ι
  refine ⟨j, (SSet.toTop.map a).hom.comp g, fun t ↦ ?_⟩
  change SSet.toTop.map (colimit.ι F j) (SSet.toTop.map a (g t)) = f t
  rw [← hg t, ← ha, Functor.map_comp]
  rfl

theorem compact_factor_stage_from (j₀ : J)
    {T : Type v} [TopologicalSpace T] [CompactSpace T] (f : C(T, |colimit F|)) :
    ∃ (j : J) (_ : j₀ ⟶ j) (g : C(T, |F.obj j|)),
      ∀ t, SSet.toTop.map (colimit.ι F j) (g t) = f t := by
  obtain ⟨j, g, hg⟩ := compact_factor_stage F f
  obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs j₀ j
  refine ⟨k, a, (SSet.toTop.map (F.map b)).hom.comp g, fun t ↦ ?_⟩
  change SSet.toTop.map (colimit.ι F k) (SSet.toTop.map (F.map b) (g t)) = f t
  have h := congrArg (fun m ↦ SSet.toTop.map m (g t)) (colimit.w F b)
  simpa only [Functor.map_comp, TopCat.comp_app] using h.trans (hg t)

theorem loop_factor_stage (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    (p : Ω^ N (|colimit F|) (SSet.toTop.map (colimit.ι F j₀) x₀)) :
    ∃ (j : J) (a : j₀ ⟶ j)
      (q : Ω^ N (|F.obj j|) (SSet.toTop.map (F.map a) x₀)),
      ∀ t, SSet.toTop.map (colimit.ι F j) (q t) = p t := by
  obtain ⟨j, a, g, hg⟩ := compact_factor_stage_from F j₀ p.1
  have := PuncturedCellRetraction.mono_colimit_ι F hF j
  have hi := (ClosedMono.isClosedEmbedding_toTop_map (colimit.ι F j)).injective
  refine ⟨j, a, ⟨g, fun t ht ↦ ?_⟩, hg⟩
  apply hi
  rw [hg t, p.2 t ht]
  have h := congrArg (fun m ↦ SSet.toTop.map m x₀) (colimit.w F a)
  simpa only [Functor.map_comp, TopCat.comp_app] using h.symm

theorem loop_homotopy_descends
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    {p q : Ω^ N (|F.obj j₀|) x₀}
    (h : GenLoop.Homotopic
      (basedLoopMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl p)
      (basedLoopMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl q)) :
    ∃ (j : J) (a : j₀ ⟶ j), GenLoop.Homotopic
      (basedLoopMap (SSet.toTop.map (F.map a)).hom rfl p)
      (basedLoopMap (SSet.toTop.map (F.map a)).hom rfl q) := by
  obtain ⟨H⟩ := h
  obtain ⟨j, a, g, hg⟩ := compact_factor_stage_from F j₀ H.toContinuousMap
  have := PuncturedCellRetraction.mono_colimit_ι F hF j
  have hi := (ClosedMono.isClosedEmbedding_toTop_map (colimit.ι F j)).injective
  have hw (z : |F.obj j₀|) :
      SSet.toTop.map (colimit.ι F j) (SSet.toTop.map (F.map a) z) =
        SSet.toTop.map (colimit.ι F j₀) z := by
    have h := congrArg (fun m ↦ SSet.toTop.map m z) (colimit.w F a)
    simpa only [Functor.map_comp, TopCat.comp_app] using h
  refine ⟨j, a, ⟨{
    toFun := g
    continuous_toFun := g.continuous
    map_zero_left := fun t ↦ ?_
    map_one_left := fun t ↦ ?_
    prop' := fun s t ht ↦ ?_ }⟩⟩
  · apply hi
    exact (hg (0, t)).trans ((H.map_zero_left t).trans (hw (p t)).symm)
  · apply hi
    exact (hg (1, t)).trans ((H.map_one_left t).trans (hw (q t)).symm)
  · apply hi
    exact (hg (s, t)).trans ((H.prop' s t ht).trans (hw (p t)).symm)

theorem homotopyGroup_factor_stage
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    (p : HomotopyGroup N (|colimit F|) (SSet.toTop.map (colimit.ι F j₀) x₀)) :
    ∃ (j : J) (a : j₀ ⟶ j)
      (q : HomotopyGroup N (|F.obj j|) (SSet.toTop.map (F.map a) x₀)),
      basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j)).hom
        (realized_colimit_w F a x₀) q = p := by
  induction p using Quotient.inductionOn with | h p => ?_
  obtain ⟨j, a, q, hq⟩ := loop_factor_stage F hF j₀ x₀ p
  refine ⟨j, a, Quotient.mk _ q, ?_⟩
  change Quotient.mk _ (basedLoopMap _ _ q) = Quotient.mk _ p
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  exact ContinuousMap.ext hq

theorem homotopyGroup_eq_eventually
    (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (F.map f))
    (j₀ : J) (x₀ : |F.obj j₀|) {N : Type v}
    {p q : HomotopyGroup N (|F.obj j₀|) x₀}
    (h : basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl p =
      basedHomotopyGroupMap (SSet.toTop.map (colimit.ι F j₀)).hom rfl q) :
    ∃ (j : J) (a : j₀ ⟶ j),
      basedHomotopyGroupMap (SSet.toTop.map (F.map a)).hom rfl p =
        basedHomotopyGroupMap (SSet.toTop.map (F.map a)).hom rfl q := by
  induction p using Quotient.inductionOn with | h p => ?_
  induction q using Quotient.inductionOn with | h q => ?_
  obtain ⟨j, a, ha⟩ := loop_homotopy_descends F hF j₀ x₀ (Quotient.exact h)
  exact ⟨j, a, Quotient.sound ha⟩

end StableAdams.MonoidalStableHomotopyCategory
