module

public import StableAdams.AlgebraicTopology.RelativeCellComplex.SequentialColimitLifting
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.DerivedMappingSpace
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.FilteredColimit
import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.WeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sequential colimits of stable weak maps of sequential spectra into fibrant targets

On the retained sequential spectra (`StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}`) with the stable model
`SequentialStableModelStructure.stableModelCategory` on `SpQ = QLoc stableData`:

* `PtSSet.toSSet` and every `level n ⋙ toSSet` preserve `ℕ`-indexed colimits (`Pointed` is `Under PUnit`,
  whose forgetful functor preserves connected colimits; `ℕ` is filtered hence connected);
* **`isLevelWeak_colimMap_nat`**: an `ℕ`-indexed colimit of level weak equivalences is a level weak
  equivalence (levelwise, `KQFiltered.isWeakEquivalence_colimMap_filtered`);
* **`stableWeak_colimMap_of_fibrant`**: for sequences `A_i`, `B_i` and a natural family of stable weak
  equivalences `f_i : A_i ⟶ B_i` with every `B_i` a levelwise Kan `Ω`-spectrum (stable fibrant), the actual
  colimit map `colim A ⟶ colim B` is a stable weak equivalence. Proof: the relative replacement sequence
  (stable trivial cofibration followed by stable fibration at each relative stage), `llp_colimMap_of_relLatching` for `colim A ⟶ colim C`, and
  `isStableWeakEquivalence_iff_isLevelWeakEquivalence` for `C_i ⟶ B_i` between `Ω`-spectra.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqFilt

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.RelCell

attribute [local instance] IsFiltered.isConnected

noncomputable def forgetIso : PointedLim.forgetUnder.{0} ≅ PtSSet.forgetPt.{0} :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

instance forgetUnder_preserves : PreservesColimitsOfShape ℕ PointedLim.forgetUnder.{0} := by
  unfold PointedLim.forgetUnder; infer_instance

instance forgetPt_preserves : PreservesColimitsOfShape ℕ PtSSet.forgetPt.{0} :=
  preservesColimitsOfShape_of_natIso forgetIso

instance toSSet_preserves : PreservesColimitsOfShape ℕ PtSSet.toSSet.{0} := by
  unfold PtSSet.toSSet; infer_instance

/-- **`ℕ`-indexed colimits of level weak equivalences of sequential spectra are level weak.** -/
theorem isLevelWeak_colimMap_nat {F G : ℕ ⥤ Spectrum.{0}} (f : F ⟶ G)
    (hf : ∀ i, Spectrum.IsLevelWeakEquivalence (f.app i)) : Spectrum.IsLevelWeakEquivalence (colimMap f) :=
  fun n => by
    have hc := StableAdams.ConnectiveComplexKTheory.KQFiltered.isWeakEquivalence_colimMap_filtered
      (Functor.whiskerRight f (Spectrum.level n ⋙ PtSSet.toSSet)) (fun j => hf j n)
    change SSetW.IsWeakEquivalence ((Spectrum.level n ⋙ PtSSet.toSSet).map (colimMap f))
    rw [map_colimMap_eq]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (hc.comp (SSetW.isWeakEquivalence_of_isIso _))

section Rel

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel stableModelCategory stableSimplicialCategory

/-- A sequential spectrum as an object of the stable model. -/
abbrev toQ (X : Spectrum.{0}) : SpQ.{0} := X

/-- A map of sequential spectra as a map of the stable model. -/
abbrev homQ {X Y : Spectrum.{0}} (g : X ⟶ Y) : toQ X ⟶ toQ Y := g

/-- Stable fibrations, as a class of maps of `Spectrum`. -/
def FibS : MorphismProperty Spectrum.{0} := fun _ _ g => fibrations SpQ.{0} (homQ g)

/-- The chosen (stable trivial cofibration, stable fibration) factorization. -/
noncomputable def fac {X Y : Spectrum.{0}} (g : X ⟶ Y) :
    MapFactorizationData (trivialCofibrations SpQ.{0}) (fibrations SpQ.{0}) (homQ g) :=
  MorphismProperty.factorizationData _ _ _

lemma fac_i_llp {X Y : Spectrum.{0}} (g : X ⟶ Y) : FibS.llp ((fac g).i : X ⟶ (fac g).Z) := by
  have h := (fibrations_llp (C := SpQ.{0})).symm.le _ (fac g).hi
  intro A B p hp
  exact h p hp

lemma fac_fac {W X Y : Spectrum.{0}} (u : W ⟶ X) (g : X ⟶ Y) :
    (u ≫ ((fac g).i : X ⟶ (fac g).Z)) ≫ ((fac g).p : ((fac g).Z : Spectrum.{0}) ⟶ Y) = u ≫ g :=
  (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (fac g).fac)

variable {dA dB : ℕ → Spectrum.{0}} (fA : ∀ i, dA i ⟶ dA (i + 1)) (fB : ∀ i, dB i ⟶ dB (i + 1))
  (f : ∀ i, dA i ⟶ dB i) (hf : ∀ i, fA i ≫ f (i + 1) = f i ≫ fB i)

/-- The relative stages `(C_i, c_i, p_i)` with `c_i ≫ p_i = f_i`. -/
noncomputable def sStage : ∀ i, Σ C : Spectrum.{0}, {cp : (dA i ⟶ C) × (C ⟶ dB i) // cp.1 ≫ cp.2 = f i}
  | 0 => ⟨(fac (f 0)).Z, ⟨((fac (f 0)).i, (fac (f 0)).p), (fac (f 0)).fac⟩⟩
  | i + 1 =>
    let s := sStage i
    let h : pushout s.2.1.1 (fA i) ⟶ dB (i + 1) := pushout.desc (s.2.1.2 ≫ fB i) (f (i + 1)) (by
      rw [← Category.assoc, s.2.2, hf])
    ⟨(fac h).Z, ⟨(pushout.inr _ _ ≫ (fac h).i, (fac h).p), (fac_fac _ h).trans (pushout.inr_desc _ _ _)⟩⟩

noncomputable def sC (i : ℕ) : Spectrum.{0} := (sStage fA fB f hf i).1
noncomputable def sc (i : ℕ) : dA i ⟶ sC fA fB f hf i := (sStage fA fB f hf i).2.1.1
noncomputable def sp (i : ℕ) : sC fA fB f hf i ⟶ dB i := (sStage fA fB f hf i).2.1.2

lemma sc_sp (i : ℕ) : sc fA fB f hf i ≫ sp fA fB f hf i = f i := (sStage fA fB f hf i).2.2

noncomputable def sH (i : ℕ) : pushout (sc fA fB f hf i) (fA i) ⟶ dB (i + 1) :=
  pushout.desc (sp fA fB f hf i ≫ fB i) (f (i + 1)) (by rw [← Category.assoc, sc_sp, hf])

noncomputable def sg (i : ℕ) : sC fA fB f hf i ⟶ sC fA fB f hf (i + 1) :=
  pushout.inl (sc fA fB f hf i) (fA i) ≫ (fac (sH fA fB f hf i)).i

lemma sc_succ (i : ℕ) : sc fA fB f hf (i + 1) = pushout.inr (sc fA fB f hf i) (fA i) ≫ (fac (sH fA fB f hf i)).i :=
  rfl

lemma sp_succ (i : ℕ) : sp fA fB f hf (i + 1) = (fac (sH fA fB f hf i)).p := rfl

theorem s_comm (i : ℕ) : fA i ≫ sc fA fB f hf (i + 1) = sc fA fB f hf i ≫ sg fA fB f hf i :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((fac (sH fA fB f hf i)).i : _ ⟶ _))
    (pushout.condition (f := sc fA fB f hf i) (g := fA i)).symm).trans (Category.assoc _ _ _))

theorem sp_comm (i : ℕ) : sg fA fB f hf i ≫ sp fA fB f hf (i + 1) = sp fA fB f hf i ≫ fB i :=
  (fac_fac _ (sH fA fB f hf i)).trans (pushout.inl_desc _ _ _)

theorem sc_llp : ∀ i, FibS.llp (sc fA fB f hf i)
  | 0 => fac_i_llp _
  | i + 1 => by
      rw [sc_succ]
      refine (FibS.llp).comp_mem _ _ ?_ (fac_i_llp _)
      exact (FibS.llp).of_isPushout (IsPushout.of_hasPushout (sc fA fB f hf i) (fA i)).flip (sc_llp i)

theorem sp_fib : ∀ i, FibS (sp fA fB f hf i)
  | 0 => (fac (f 0)).hp
  | i + 1 => (fac (sH fA fB f hf i)).hp

theorem relLatch_s (i : ℕ) :
    relLatch fA (sg fA fB f hf) (sc fA fB f hf) (s_comm fA fB f hf) i = (fac (sH fA fB f hf i)).i := by
  apply pushout.hom_ext
  · rw [relLatch, pushout.inl_desc]; rfl
  · rw [relLatch, pushout.inr_desc]; rfl

/-- A map in `FibS.llp` is a stable weak equivalence. -/
lemma stableWeak_of_llp {X Y : Spectrum.{0}} {g : X ⟶ Y} (h : FibS.llp g) : Spectrum.IsStableWeakEquivalence g := by
  have h' : trivialCofibrations SpQ.{0} (homQ g) :=
    (fibrations_llp (C := SpQ.{0})).le _ (fun A B p hp => h p hp)
  exact (stable_weak_iff _).1 h'.2

/-- A stable fibration into a levelwise Kan `Ω`-spectrum has a levelwise Kan `Ω` source. -/
lemma kanOmega_of_fib {X Y : Spectrum.{0}} {g : X ⟶ Y} (hg : FibS g) (hY : Y.IsKanOmegaSpectrum) :
    X.IsKanOmegaSpectrum := by
  have hYf : IsFibrant (toQ Y) := (isFibrant_stable_iff _).2 hY
  have : Fibration (homQ g) := (fibration_iff _).2 hg
  have : IsFibrant (toQ X) := isFibrant_of_fibration (homQ g)
  exact (isFibrant_stable_iff _).1 this

/-- **A sequential colimit of stable weak maps into levelwise Kan `Ω`-spectra is stable weak.** -/
theorem stableWeak_colimMap_of_fibrant (hw : ∀ i, Spectrum.IsStableWeakEquivalence (f i))
    (hB : ∀ i, (dB i).IsKanOmegaSpectrum) : Spectrum.IsStableWeakEquivalence (colimMap (seqMap fA fB f hf)) := by
  have h1 : Spectrum.IsStableWeakEquivalence
      (colimMap (seqMap fA (sg fA fB f hf) (sc fA fB f hf) (s_comm fA fB f hf))) :=
    stableWeak_of_llp (llp_colimMap_of_relLatching fA (sg fA fB f hf) (sc fA fB f hf) (s_comm fA fB f hf) FibS
      (sc_llp fA fB f hf 0) fun i => by rw [relLatch_s]; exact fac_i_llp _)
  have hpl : ∀ i, Spectrum.IsLevelWeakEquivalence (sp fA fB f hf i) := fun i => by
    have hC := kanOmega_of_fib (sp_fib fA fB f hf i) (hB i)
    have hs : Spectrum.IsStableWeakEquivalence (sp fA fB f hf i) :=
      Spectrum.IsStableWeakEquivalence.of_comp_right (stableWeak_of_llp (sc_llp fA fB f hf i))
        (by rw [sc_sp]; exact hw i)
    exact (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence hC.1 (hB i).1 _).1 hs
  let P := seqMap (sg fA fB f hf) fB (sp fA fB f hf) (sp_comm fA fB f hf)
  have h2 : Spectrum.IsStableWeakEquivalence (colimMap P) :=
    Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence (isLevelWeak_colimMap_nat P fun i => hpl i)
  have e0 : seqMap fA fB f hf = seqMap fA (sg fA fB f hf) (sc fA fB f hf) (s_comm fA fB f hf) ≫ P :=
    NatTrans.ext (funext fun i => (sc_sp fA fB f hf i).symm)
  have e : colimMap (seqMap fA fB f hf) =
      colimMap (seqMap fA (sg fA fB f hf) (sc fA fB f hf) (s_comm fA fB f hf)) ≫ colimMap P := by
    rw [e0, ← colim_map, Functor.map_comp, colim_map, colim_map]
  rw [e]
  exact h1.comp h2

end Rel

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqFilt
