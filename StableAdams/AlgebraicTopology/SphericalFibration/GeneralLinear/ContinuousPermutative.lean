module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.Permutative
import Mathlib.Tactic.Linter.Style
import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general-linear category as a continuous permutative category

All structure maps are continuous: on each grade component the formulas are the continuous block
smash, block sum, action and constant symmetry, and the components are open
(`continuous_of_openEmbedding_cover`).  Continuity out of the k-ified products and pullbacks
follows because k-ification only refines the topology (`cg_le`).
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix StableAdams.SectionedFibrationClassification Topology

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-- k-ification refines a topology. -/
theorem cg_le (Z : Type) [t : TopologicalSpace Z] : TopologicalSpace.compactlyGenerated.{0} Z ≤ t := by
  simp only [TopologicalSpace.compactlyGenerated, ← continuous_iff_coinduced_le, continuous_sigma_iff, Sigma.forall]
  exact fun S f ↦ f.2

/-- Continuity is local on an open-embedding cover. -/
theorem continuous_of_openEmbedding_cover {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (F : Z → W) (h : ∀ z, ∃ (T : Type) (_ : TopologicalSpace T) (e : T → Z),
      IsOpenEmbedding e ∧ z ∈ Set.range e ∧ Continuous (F ∘ e)) : Continuous F :=
  continuous_iff_continuousAt.2 fun z => by
    obtain ⟨T, _, e, he, ⟨t, rfl⟩, hc⟩ := h z
    exact (he.continuousAt_iff).1 hc.continuousAt

theorem continuous_srcG : Continuous srcG :=
  continuous_sigma_iff.2 fun _ => continuous_sigmaMk.comp continuous_fst

theorem continuous_tgtG : Continuous tgtG :=
  continuous_sigma_iff.2 fun i => continuous_sigmaMk.comp (continuous_actX i)

theorem continuous_identG : Continuous identG :=
  continuous_sigma_iff.2 fun i => by
    show Continuous fun a : SphX i => (⟨i, (a, 1)⟩ : GMor)
    exact continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)

/-- The binary grade cover of `Ob × Ob`. -/
theorem prod_cover {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)] (p : (Σ i, Y i) × (Σ i, Y i)) :
    p ∈ Set.range (Prod.map (Sigma.mk (β := Y) p.1.1) (Sigma.mk (β := Y) p.2.1)) :=
  ⟨(p.1.2, p.2.2), rfl⟩

theorem continuous_tensorObG : Continuous fun p : GOb × GOb => tensorObG p.1 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ⟨_, inferInstance, _,
    IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk, prod_cover p, ?_⟩
  exact continuous_sigmaMk.comp (continuous_tXs _ _)

theorem continuous_tensorMorG : Continuous fun p : GMor × GMor => tensorMorG p.1 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ⟨_, inferInstance, _,
    IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk, prod_cover p, ?_⟩
  show Continuous fun q : (SphX p.1.1 × MatrixUnits p.1.1) × (SphX p.2.1 × MatrixUnits p.2.1) =>
    (⟨p.1.1 + p.2.1, (tXs q.1.1 q.2.1, blockUnits p.1.1 p.2.1 (q.1.2, q.2.2))⟩ : GMor)
  have h1 : Continuous fun q : (SphX p.1.1 × MatrixUnits p.1.1) × (SphX p.2.1 × MatrixUnits p.2.1) =>
      tXs q.1.1 q.2.1 :=
    (continuous_tXs p.1.1 p.2.1).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun q : (SphX p.1.1 × MatrixUnits p.1.1) × (SphX p.2.1 × MatrixUnits p.2.1) =>
      blockUnits p.1.1 p.2.1 (q.1.2, q.2.2) :=
    (continuous_blockUnits p.1.1 p.2.1).comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  exact continuous_sigmaMk.comp (h1.prodMk h2)

theorem continuous_symG : Continuous fun p : GOb × GOb => symG p.1 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ⟨_, inferInstance, _,
    IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk, prod_cover p, ?_⟩
  show Continuous fun q : SphX p.1.1 × SphX p.2.1 =>
    (⟨p.1.1 + p.2.1, (tXs q.1 q.2, sigU p.1.1 p.2.1)⟩ : GMor)
  exact continuous_sigmaMk.comp ((continuous_tXs _ _).prodMk continuous_const)

/-- The pullback of composable arrows. -/
abbrev Composable : Set (GMor × GMor) := {p | tgtG p.1 = srcG p.2}

theorem continuous_compG :
    Continuous fun p : {p : GMor × GMor // tgtG p.1 = srcG p.2} => compG p.1.1 p.1.2 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ?_
  obtain ⟨⟨⟨i, f⟩, ⟨j, g⟩⟩, h⟩ := p
  have e : j = i := gradeEq h
  subst e
  refine ⟨_, inferInstance, Composable.restrictPreimage (Prod.map (Sigma.mk j) (Sigma.mk j)),
    (IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk).restrictPreimage _,
    ⟨⟨(f, g), h⟩, rfl⟩, ?_⟩
  refine (continuous_sigmaMk (σ := fun i => SphX i × MatrixUnits i)).comp ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).mul
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

/-- **The general-linear category as a continuous permutative category.** -/
def glContPermCat : ContPermCat.{0} where
  toPermCat := glPermCat
  topOb := inferInstanceAs (TopologicalSpace GOb)
  topMor := inferInstanceAs (TopologicalSpace GMor)
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} GOb)
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} GMor)
  whOb := isWeakHausdorff_of_t2 _
  whMor := isWeakHausdorff_of_t2 _
  continuous_src := continuous_srcG
  continuous_tgt := continuous_tgtG
  continuous_ident := continuous_identG
  continuous_comp := continuous_le_dom (cg_le _) continuous_compG
  continuous_tensorOb := continuous_le_dom (cg_le _) continuous_tensorObG
  continuous_tensorMor := continuous_le_dom (cg_le _) continuous_tensorMorG
  continuous_sym := continuous_le_dom (cg_le _) continuous_symG

end StableAdams.ConnectiveComplexKTheory.Graded
