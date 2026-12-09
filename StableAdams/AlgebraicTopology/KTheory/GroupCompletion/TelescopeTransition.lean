module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.LineStabilization
public import StableAdams.AlgebraicTopology.KTheory.Telescope.SingularColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope transition is adding the trivial line, on integral homology

* `G∞(n)` is compactly generated, so `P ↦ ℂ ⊕ P` (the interleaved direct sum with the trivial line) is
  globally continuous (`addLineC`), and `lineSumC : M → M` is a genuine continuous map;
* **`shiftC_homotopy_lineSum`**: a global homotopy `shiftT ≃ lineSumC` on `M = Σ n, G∞(n)` (not only on
  compact families), assembled rankwise from `id ≃ unitR ≃ gConj E` and `gConj preEmb ∘ sInf = gConj ilEmb ∘ (ℂ ⊕ -)`;
* **`telTransition_eq_line q i`**: the transition `H_q(Sing M) → H_q(Sing M)` of the telescope sequence is
  `H_q(Sing(lineSumC))`.
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.KGeom

instance ginf_ucg (n : ℕ) : UCompactlyGeneratedSpace.{0} (Ginf n) := Union.uCompactlyGenerated_Un _

/-- Adding the trivial line is continuous on all of `G∞(n)`. -/
theorem continuous_addLine (n : ℕ) : Continuous fun P : Ginf n => sumGinf lineG P :=
  continuous_from_uCompactlyGeneratedSpace _ fun S g =>
    continuous_sumGinf_compact (ContinuousMap.const S lineG) g

/-- `P ↦ ℂ ⊕ P`, relabelled to rank `n + 1`. -/
noncomputable def addLineC (n : ℕ) : C(Ginf n, Ginf (n + 1)) :=
  ⟨fun P => reGfun (Nat.add_comm 1 n) (sumGinf lineG P),
    (reG (Nat.add_comm 1 n)).continuous.comp (continuous_addLine n)⟩

/-- **Adding the trivial line** on `M = Σ n, G∞(n)`. -/
noncomputable def lineSumC : C(MSig, MSig) :=
  ⟨fun p => ⟨p.1 + 1, addLineC p.1 p.2⟩,
    continuous_sigma fun n => continuous_sigmaMk.comp (addLineC n).continuous⟩

/-- `sInf` as a continuous map. -/
noncomputable def sInfC' (n : ℕ) : C(Ginf n, Ginf (n + 1)) := ⟨sInf, continuous_sInf⟩

/-- `id ≃ gConj E`. -/
noncomputable def idGConjHomotopy (E : OddEmb) (k : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (Ginf k)) (gConj E k) :=
  (unitRHomotopy k).trans (oddRotHomotopy E k)

/-- **Prepend-unit is globally homotopic to adding a line**, on all of `G∞(n)`. -/
theorem sInfC'_homotopic_addLine (n : ℕ) : (sInfC' n).Homotopic (addLineC n) := by
  have h1 : ((ContinuousMap.id _).comp (sInfC' n)).Homotopic ((gConj preEmb (n + 1)).comp (sInfC' n)) :=
    ContinuousMap.Homotopic.comp ⟨idGConjHomotopy preEmb (n + 1)⟩ (ContinuousMap.Homotopic.refl _)
  have e : (gConj preEmb (n + 1)).comp (sInfC' n) = (gConj ilEmb (n + 1)).comp (addLineC n) :=
    ContinuousMap.ext fun P => gConj_sInf P
  have h2 : ((ContinuousMap.id _).comp (addLineC n)).Homotopic ((gConj ilEmb (n + 1)).comp (addLineC n)) :=
    ContinuousMap.Homotopic.comp ⟨idGConjHomotopy ilEmb (n + 1)⟩ (ContinuousMap.Homotopic.refl _)
  rw [ContinuousMap.id_comp] at h1 h2
  rw [e] at h1
  exact h1.trans h2.symm

/-- Gluing rankwise homotopies on a sigma space. -/
noncomputable def glueSigmaHomotopy {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {Y : Type}
    [TopologicalSpace Y] {f g : C(Σ i, X i, Y)}
    (H : ∀ i, ContinuousMap.Homotopy (f.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)
      (g.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)) : f.Homotopy g where
  toFun x := H x.2.1 (x.1, x.2.2)
  continuous_toFun := by
    have hc : Continuous fun y : Σ i, X i × unitInterval => H y.1 (y.2.2, y.2.1) :=
      continuous_sigma fun i => (H i).continuous.comp (continuous_snd.prodMk continuous_fst)
    refine (hc.comp ((Homeomorph.sigmaProdDistrib).continuous.comp continuous_swap)).congr ?_
    rintro ⟨t, i, x⟩
    rfl
  map_zero_left x := (H x.1).apply_zero x.2
  map_one_left x := (H x.1).apply_one x.2

/-- **The global homotopy `shiftT ≃ (ℂ ⊕ -)` on `M`.** -/
noncomputable def shiftC_homotopy_lineSum : (shItC 1).Homotopy lineSumC :=
  glueSigmaHomotopy fun n =>
    (ContinuousMap.Homotopy.refl (⟨Sigma.mk (n + 1), continuous_sigmaMk⟩ : C(Ginf (n + 1), MSig))).comp
      (sInfC'_homotopic_addLine n).some

/-- **On integral homology, prepend-unit stabilization equals adding the trivial line.** -/
theorem homologyMap_shift_eq_lineSum (q : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (shItC 1))) (ModuleCat.of ℤ ℤ) q =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom lineSumC)) (ModuleCat.of ℤ ℤ) q :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (shItC 1)) (g := TopCat.ofHom lineSumC) shiftC_homotopy_lineSum (ModuleCat.of ℤ ℤ) q

end StableAdams.ConnectiveComplexKTheory.KGeom
