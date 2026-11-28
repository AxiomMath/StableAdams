module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.PolygonalCircle
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology unitInterval
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.PolygonCircle

noncomputable def realSigma (s n : ℕ) :
    IsColimit (Cofan.mk _ fun i : Fin s =>
      SSet.toTop.map (Sigma.ι (fun _ : Fin s => (Δ[n] : SSet.{0})) i)) :=
  isColimitOfHasCoproductOfPreservesColimit SSet.toTop _

noncomputable def realSigmaDesc (s n : ℕ) {Y : TopCat.{0}}
    (f : Fin s → (|(Δ[n] : SSet.{0})| ⟶ Y)) :
    |(∐ fun _ : Fin s => (Δ[n] : SSet.{0}))| ⟶ Y :=
  Cofan.IsColimit.desc (realSigma s n) f

lemma realSigmaDesc_ι (s n : ℕ) {Y : TopCat.{0}}
    (f : Fin s → (|(Δ[n] : SSet.{0})| ⟶ Y)) (i : Fin s) :
    SSet.toTop.map (Sigma.ι (fun _ : Fin s => (Δ[n] : SSet.{0})) i) ≫
      realSigmaDesc s n f = f i :=
  Cofan.IsColimit.fac (realSigma s n) f i

lemma realSigma_exists (s n : ℕ)
    (x : |(∐ fun _ : Fin s => (Δ[n] : SSet.{0}))|) :
    ∃ i a, SSet.toTop.map (Sigma.ι (fun _ : Fin s => (Δ[n] : SSet.{0})) i) a = x := by
  let e := PreservesCoproduct.iso SSet.toTop (fun _ : Fin s => (Δ[n] : SSet.{0})) ≪≫
    TopCat.sigmaIsoSigma (fun _ : Fin s => |(Δ[n] : SSet.{0})|)
  generalize he : e.hom x = y
  obtain ⟨i, a⟩ := y
  refine ⟨i, a, ?_⟩
  have h := ConcreteCategory.congr_hom e.hom_inv_id x
  change e.inv (e.hom x) = x at h
  rw [he] at h
  change (sigmaComparison SSet.toTop (fun _ : Fin s => (Δ[n] : SSet.{0})))
    ((TopCat.sigmaIsoSigma (fun _ : Fin s => |(Δ[n] : SSet.{0})|)).inv ⟨i, a⟩) = x at h
  rw [TopCat.sigmaIsoSigma_inv_apply] at h
  change ((Sigma.ι (fun _ : Fin s => |(Δ[n] : SSet.{0})|) i) ≫
    sigmaComparison SSet.toTop (fun _ : Fin s => (Δ[n] : SSet.{0}))) a = x at h
  rw [ι_comp_sigmaComparison] at h
  exact h

noncomputable def realCoeq (s : ℕ) :
    IsColimit (Cofork.ofπ (SSet.toTop.map (coequalizer.π (polyU s) (polyV s)))
      (by rw [← Functor.map_comp, ← Functor.map_comp, coequalizer.condition]) :
        Cofork (SSet.toTop.map (polyU s)) (SSet.toTop.map (polyV s))) :=
  isColimitCoforkMapOfIsColimit SSet.toTop (coequalizer.condition _ _) (coequalizerIsCoequalizer _ _)

lemma edge_surjective (s : ℕ) (x : |polySSet s|) :
    ∃ (i : Fin s) (t : I), edgePath i t = x := by
  have h : Function.Surjective (SSet.toTop.map (coequalizer.π (polyU s) (polyV s))) :=
    by
      rw [← TopCat.epi_iff_surjective]
      infer_instance
  obtain ⟨a, rfl⟩ := h x
  obtain ⟨i, b, rfl⟩ := realSigma_exists s 1 a
  refine ⟨i, intervalHomeo.symm b, ?_⟩
  rw [edgePath_apply, Homeomorph.apply_symm_apply, Functor.map_comp, ConcreteCategory.comp_apply]

noncomputable def edgeCover (s : ℕ) : C((Σ _ : Fin s, I), |polySSet s|) :=
  ⟨fun x => edgePath x.1 x.2, continuous_sigma fun i => (edgePath i).continuous⟩

lemma edgeCover_surjective (s : ℕ) : Function.Surjective (edgeCover s) := by
  intro x
  obtain ⟨i,t,h⟩ := edge_surjective s x
  exact ⟨⟨i,t⟩,h⟩

noncomputable def polyDesc {s : ℕ} {Y : TopCat.{0}} (f : Fin s → C(I,Y))
    (hf : ∀ i, f i 1 = f (finRotate s i) 0) : |polySSet s| ⟶ Y :=
  (Cofork.IsColimit.desc' (realCoeq s)
    (realSigmaDesc s 1 (fun i => TopCat.ofHom ((f i).comp (intervalHomeo.symm : C(_, _)))))
    (by
      apply Cofan.IsColimit.hom_ext (realSigma s 0)
      intro i
      simp only [Cofan.mk_ι_app, Cofan.inj]
      rw [← Category.assoc, ← Functor.map_comp, polyU, Sigma.ι_desc,
        Functor.map_comp, Category.assoc, realSigmaDesc_ι,
        ← Category.assoc, ← Functor.map_comp, polyV, Sigma.ι_desc,
        Functor.map_comp, Category.assoc, realSigmaDesc_ι]
      apply ConcreteCategory.hom_ext
      intro a
      rw [eq_pt0 a]
      change f i (intervalHomeo.symm (SSet.toTop.map (SSet.stdSimplex.δ 0) pt0)) =
        f (finRotate s i) (intervalHomeo.symm (SSet.toTop.map (SSet.stdSimplex.δ 1) pt0))
      rw [← intervalHomeo_one', ← intervalHomeo_zero',
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact hf i)).1

lemma polyDesc_edge {s : ℕ} {Y : TopCat.{0}} (f : Fin s → C(I,Y))
    (hf : ∀ i, f i 1 = f (finRotate s i) 0) (i : Fin s) (t : I) :
    polyDesc f hf (edgePath i t) = f i t := by
  have h := (Cofork.IsColimit.desc' (realCoeq s)
    (realSigmaDesc s 1 (fun i => TopCat.ofHom ((f i).comp (intervalHomeo.symm : C(_, _)))))
    (by
      apply Cofan.IsColimit.hom_ext (realSigma s 0)
      intro j
      simp only [Cofan.mk_ι_app, Cofan.inj]
      rw [← Category.assoc, ← Functor.map_comp, polyU, Sigma.ι_desc,
        Functor.map_comp, Category.assoc, realSigmaDesc_ι,
        ← Category.assoc, ← Functor.map_comp, polyV, Sigma.ι_desc,
        Functor.map_comp, Category.assoc, realSigmaDesc_ι]
      apply ConcreteCategory.hom_ext
      intro a
      rw [eq_pt0 a]
      change f j (intervalHomeo.symm (SSet.toTop.map (SSet.stdSimplex.δ 0) pt0)) =
        f (finRotate s j) (intervalHomeo.symm (SSet.toTop.map (SSet.stdSimplex.δ 1) pt0))
      rw [← intervalHomeo_one', ← intervalHomeo_zero',
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact hf j)).2
  change SSet.toTop.map (coequalizer.π (polyU s) (polyV s)) ≫ polyDesc f hf =
    realSigmaDesc s 1 (fun i => TopCat.ofHom ((f i).comp (intervalHomeo.symm : C(_, _)))) at h
  have h' := congrArg (fun k => SSet.toTop.map
    (Sigma.ι (fun _ : Fin s => (Δ[1] : SSet.{0})) i) ≫ k) h
  rw [← Category.assoc, ← Functor.map_comp, realSigmaDesc_ι] at h'
  have := ConcreteCategory.congr_hom h' (intervalHomeo t)
  change polyDesc f hf (edgePath i t) = f i (intervalHomeo.symm (intervalHomeo t)) at this
  simpa only [Homeomorph.symm_apply_apply] using this

end StableAdams.PolygonCircle
