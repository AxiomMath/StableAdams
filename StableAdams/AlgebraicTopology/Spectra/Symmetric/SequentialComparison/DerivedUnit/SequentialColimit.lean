module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.FibrantReplacementSequence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Truncation.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.KenBrown
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Truncation.SequentialColimit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Truncation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.ForgetPreservesColimits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Invariance
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived unit of `V ⊣ U` passes to sequential colimits of truncations

`DerivedUnit X` says that the derived unit `η_X ≫ U j : X ⟶ U L` of the actual adjunction
`forgetSeqAdj : V ⊣ U` is a stable weak equivalence for some stable fibrant replacement `j : V X ⟶ L`
(`L` is `J`-fibrant, `j ∈ W_Ω`); by `derivedUnit_iff` this does not depend on the replacement.

* **`derivedUnit_of_trunc`**: for every sequential spectrum `X`, if the derived unit holds at every
  truncation `X^[n]` then it holds at `X`. Proof: `V` preserves the colimit `X = colim X^[n]`; the fibrant
  replacement sequence `C_n` of `V X^[n]` has `colim V X^[n] ⟶ colim C_n ∈ W_Ω` with `J`-fibrant colimit; the stagewise units `X^[n] ⟶ U C_n` are stable weak with levelwise Kan `Ω`-spectrum targets, so
  their colimit is stable weak; and `U` preserves the colimit `colim C_n`.
* **`derivedUnit_of_free`**: for `X` with strictly cofibrant `* ⟶ X`, the derived unit at every free
  `F̃_n X_n` gives the derived unit at `X` (`derivedUnit_trunc_iff_free`).
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab.UnitAsm

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.RelCell

section Gen

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (G : 𝒞 ⥤ 𝒟) [PreservesColimitsOfShape ℕ G]
  {d : ℕ → 𝒞} (f : ∀ i, d i ⟶ d (i + 1))

omit [PreservesColimitsOfShape ℕ G] in
lemma seq_ι_succ (c : Cocone (Functor.ofSequence f)) (i : ℕ) : f i ≫ c.ι.app (i + 1) = c.ι.app i := by
  have := c.w (homOfLE (Nat.le_succ i))
  rwa [Functor.ofSequence_map_homOfLE_succ] at this

omit [PreservesColimitsOfShape ℕ G] in
lemma mapSeq_compat (c : Cocone (Functor.ofSequence f)) (i : ℕ) :
    G.map (f i) ≫ G.map (c.ι.app (i + 1)) = G.map (c.ι.app i) :=
  (G.map_comp _ _).symm.trans (congrArg G.map (seq_ι_succ f c i))

/-- The comparison `ofSequence (G ∘ f) ⟶ ofSequence f ⋙ G` (identity components). -/
def seqCompHom : Functor.ofSequence (fun i => G.map (f i)) ⟶ Functor.ofSequence f ⋙ G :=
  NatTrans.ofSequence (fun _ => 𝟙 _) fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [PreservesColimitsOfShape ℕ G] in
instance isIso_seqCompHom : IsIso (seqCompHom G f) := by
  have : ∀ i, IsIso ((seqCompHom G f).app i) := fun i => by
    change IsIso (𝟙 _); infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- A functor preserving `ℕ`-colimits sends a sequential colimit cocone to one over `ofSequence (G ∘ f)`. -/
noncomputable def isColimitMapSeq {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) :
    IsColimit (seqCocone (fun i => G.map (f i)) (fun i => G.map (c.ι.app i)) (mapSeq_compat G f c)) := by
  have h1 : IsColimit ((Cocone.precompose (asIso (seqCompHom G f)).hom).obj (G.mapCocone c)) :=
    (IsColimit.precomposeHomEquiv (asIso (seqCompHom G f)) _).symm (isColimitOfPreserves G hc)
  refine IsColimit.ofIsoColimit h1 (Cocone.ext (Iso.refl _) fun i => ?_)
  change (𝟙 _ ≫ G.map (c.ι.app i)) ≫ 𝟙 _ = G.map (c.ι.app i)
  rw [Category.id_comp, Category.comp_id]

variable [HasColimitsOfShape ℕ 𝒟]

/-- The induced iso of colimit points. -/
noncomputable def mapSeqIso {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) :
    colimit (Functor.ofSequence (fun i => G.map (f i))) ≅ G.obj c.pt :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitMapSeq G f hc)

lemma ι_mapSeqIso_hom {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) (i : ℕ) :
    colimit.ι _ i ≫ (mapSeqIso G f hc).hom = G.map (c.ι.app i) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom _ i

end Gen

/-- Isomorphisms of sequential spectra are stable weak equivalences. -/
lemma stableWeak_iso {A B : Spectrum.{0}} (e : A ≅ B) : Spectrum.IsStableWeakEquivalence e.hom :=
  Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence fun n => by
    have : IsIso (PtSSet.toSSet.map (e.hom.f n)) :=
      (inferInstance : IsIso ((Spectrum.level n ⋙ PtSSet.toSSet).map e.hom))
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **The derived unit of `V ⊣ U` at `X`** (for some stable fibrant replacement of `V X`). -/
def DerivedUnit (X : Spectrum.{0}) : Prop :=
  ∃ (L : SymmetricSpectrum) (j : forgetSeqLeft.obj X ⟶ L), J.rlp (terminal.from L) ∧ WOmega j ∧
    Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X ≫ forgetSeq.map j)

lemma lift_jRep {Y L : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (j : Y ⟶ L) :
    ∃ g : jRep.obj Y ⟶ L, jRepη.app Y ≫ g = j := by
  have := jRepη_llp Y _ hL
  have sq : CommSq j (jRepη.app Y) (terminal.from L) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **The derived unit is independent of the stable fibrant replacement.** -/
theorem derivedUnit_iff (X : Spectrum.{0}) {L : SymmetricSpectrum} (hL : J.rlp (terminal.from L))
    (j : forgetSeqLeft.obj X ⟶ L) (hj : WOmega j) :
    DerivedUnit X ↔ Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) := by
  refine ⟨fun ⟨L0, j0, hL0, hj0, h0⟩ => ?_, fun h => ⟨L, j, hL, hj, h⟩⟩
  have hkW : WOmega (jRepη.app (forgetSeqLeft.obj X)) := llp_rlp_genJ_le_WOmega _ (jRepη_llp _)
  obtain ⟨g0, hg0⟩ := lift_jRep hL0 j0
  obtain ⟨g, hg⟩ := lift_jRep hL j
  exact (derivedUnit_iff_of_replacements X (jRep_rlp _) hL _ j hkW hj g hg).1
    ((derivedUnit_iff_of_replacements X (jRep_rlp _) hL0 _ j0 hkW hj0 g0 hg0).2 h0)

/-- The derived unit is invariant along stable weak maps of strictly cofibrant sequential spectra. -/
theorem derivedUnit_congr {X X' : Spectrum.{0}} (f : X ⟶ X')
    (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hX' : Spectrum.IsStrictCofibration (initial.to X'))
    (hf : Spectrum.IsStableWeakEquivalence f) : DerivedUnit X ↔ DerivedUnit X' := by
  have hkW : ∀ Y : SymmetricSpectrum, WOmega (jRepη.app Y) := fun _ =>
    llp_rlp_genJ_le_WOmega _ (jRepη_llp _)
  rw [derivedUnit_iff X (jRep_rlp _) _ (hkW _), derivedUnit_iff X' (jRep_rlp _) _ (hkW _)]
  exact derivedUnit_iff_of_stable f hX hX' hf (jRep_rlp _) (jRep_rlp _) _ _ (jRepη_llp _) (hkW _) (hkW _)

section Main

variable (X : Spectrum.{0})

/-- The transitions `V X^[i] ⟶ V X^[i+1]`. -/
noncomputable abbrev vD : ∀ i, forgetSeqLeft.obj (Trunc.trunc i X) ⟶ forgetSeqLeft.obj (Trunc.trunc (i + 1) X) :=
  fun i => forgetSeqLeft.map (Trunc.τ i X)

instance V_preserves : PreservesColimitsOfShape ℕ forgetSeqLeft :=
  have : PreservesColimitsOfSize.{0, 0} forgetSeqLeft := forgetSeqAdj.leftAdjoint_preservesColimits
  inferInstance

/-- `V X ≅ colim V X^[n]`. -/
noncomputable def eV : colimit (Functor.ofSequence (vD X)) ≅ forgetSeqLeft.obj X :=
  mapSeqIso forgetSeqLeft (fun i => Trunc.τ i X) (c := Trunc.truncCocone X) (Trunc.truncIsColimit X)

/-- The stable fibrant replacement `V X ⟶ colim C_n`. -/
noncomputable def repl : forgetSeqLeft.obj X ⟶ colimit (Functor.ofSequence (FiltRep.repg (vD X))) :=
  (eV X).inv ≫ colimMap (seqMap (vD X) (FiltRep.repg (vD X)) (FiltRep.repc (vD X)) (FiltRep.rep_comm (vD X)))

theorem repl_WOmega : WOmega (repl X) :=
  WOmega.comp_mem _ _ (WOmega.of_iso (eV X).symm) (FiltRep.repColim_WOmega _)

lemma V_ι_repl (i : ℕ) :
    forgetSeqLeft.map (Trunc.ι i X) ≫ repl X =
      FiltRep.repc (vD X) i ≫ colimit.ι (Functor.ofSequence (FiltRep.repg (vD X))) i := by
  have e : colimit.ι _ i ≫ (eV X).hom = forgetSeqLeft.map (Trunc.ι i X) :=
    ι_mapSeqIso_hom forgetSeqLeft (fun i => Trunc.τ i X) (c := Trunc.truncCocone X) (Trunc.truncIsColimit X) i
  exact (congrArg (· ≫ repl X) e.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (colimit.ι (Functor.ofSequence (vD X)) i ≫ ·) ((eV X).hom_inv_id_assoc _)).trans
      (ι_colimMap _ i)))

/-- The stagewise units `X^[i] ⟶ U C_i`. -/
noncomputable def uS (i : ℕ) : Trunc.trunc i X ⟶ forgetSeq.obj (FiltRep.repC (vD X) i) :=
  forgetSeqAdj.unit.app _ ≫ forgetSeq.map (FiltRep.repc (vD X) i)

lemma uS_comm (i : ℕ) :
    Trunc.τ i X ≫ uS X (i + 1) = uS X i ≫ forgetSeq.map (FiltRep.repg (vD X) i) := by
  have hn := forgetSeqAdj.unit.naturality (Trunc.τ i X)
  have hc : forgetSeqLeft.map (Trunc.τ i X) ≫ FiltRep.repc (vD X) (i + 1) =
      FiltRep.repc (vD X) i ≫ FiltRep.repg (vD X) i := FiltRep.rep_comm (vD X) i
  calc Trunc.τ i X ≫ uS X (i + 1)
      = (Trunc.τ i X ≫ forgetSeqAdj.unit.app _) ≫ forgetSeq.map (FiltRep.repc (vD X) (i + 1)) :=
        (Category.assoc _ _ _).symm
    _ = (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (forgetSeqLeft.map (Trunc.τ i X))) ≫
          forgetSeq.map (FiltRep.repc (vD X) (i + 1)) := congrArg (· ≫ _) hn
    _ = forgetSeqAdj.unit.app _ ≫ forgetSeq.map (forgetSeqLeft.map (Trunc.τ i X) ≫
          FiltRep.repc (vD X) (i + 1)) := by rw [Category.assoc, ← Functor.map_comp]
    _ = uS X i ≫ forgetSeq.map (FiltRep.repg (vD X) i) := by
        rw [hc, Functor.map_comp, ← Category.assoc]; rfl

/-- `colim X^[n] ≅ X`. -/
noncomputable def eX : colimit (Functor.ofSequence (fun i => Trunc.τ i X)) ≅ X :=
  (colimit.isColimit _).coconePointUniqueUpToIso (t := Trunc.truncCocone X) (Trunc.truncIsColimit X)

/-- `colim U C_n ≅ U (colim C_n)`. -/
noncomputable def eU : colimit (Functor.ofSequence (fun i => forgetSeq.map (FiltRep.repg (vD X) i))) ≅
    forgetSeq.obj (colimit (Functor.ofSequence (FiltRep.repg (vD X)))) :=
  mapSeqIso forgetSeq (FiltRep.repg (vD X)) (colimit.isColimit _)

lemma unit_square :
    (eX X).hom ≫ (forgetSeqAdj.unit.app X ≫ forgetSeq.map (repl X)) =
      colimMap (seqMap (fun i => Trunc.τ i X) (fun i => forgetSeq.map (FiltRep.repg (vD X) i)) (uS X)
        (uS_comm X)) ≫ (eU X).hom := by
  apply colimit.hom_ext; intro i
  have e1 : colimit.ι _ i ≫ (eX X).hom = Trunc.ι i X :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom _ i
  have e2 : colimit.ι _ i ≫ (eU X).hom = forgetSeq.map (colimit.ι (Functor.ofSequence (FiltRep.repg (vD X))) i) :=
    ι_mapSeqIso_hom forgetSeq (FiltRep.repg (vD X)) (colimit.isColimit _) i
  have hn := forgetSeqAdj.unit.naturality (Trunc.ι i X)
  have hv := V_ι_repl X i
  have key : Trunc.ι i X ≫ forgetSeqAdj.unit.app X ≫ forgetSeq.map (repl X) =
      uS X i ≫ forgetSeq.map (colimit.ι (Functor.ofSequence (FiltRep.repg (vD X))) i) :=
    calc Trunc.ι i X ≫ forgetSeqAdj.unit.app X ≫ forgetSeq.map (repl X)
        = (Trunc.ι i X ≫ forgetSeqAdj.unit.app X) ≫ forgetSeq.map (repl X) := (Category.assoc _ _ _).symm
      _ = (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (forgetSeqLeft.map (Trunc.ι i X))) ≫
            forgetSeq.map (repl X) := congrArg (· ≫ _) hn
      _ = forgetSeqAdj.unit.app _ ≫ forgetSeq.map (forgetSeqLeft.map (Trunc.ι i X) ≫ repl X) := by
          rw [Category.assoc, ← Functor.map_comp]
      _ = forgetSeqAdj.unit.app _ ≫ forgetSeq.map (FiltRep.repc (vD X) i ≫
            colimit.ι (Functor.ofSequence (FiltRep.repg (vD X))) i) :=
          congrArg (fun g => forgetSeqAdj.unit.app _ ≫ forgetSeq.map g) hv
      _ = uS X i ≫ forgetSeq.map (colimit.ι (Functor.ofSequence (FiltRep.repg (vD X))) i) :=
          (congrArg (forgetSeqAdj.unit.app _ ≫ ·) (forgetSeq.map_comp _ _)).trans (Category.assoc _ _ _).symm
  have lhs := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ forgetSeqAdj.unit.app X ≫ forgetSeq.map (repl X)) e1)
  have rhs := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (eU X).hom)
    (ι_colimMap (seqMap (fun i => Trunc.τ i X) (fun i => forgetSeq.map (FiltRep.repg (vD X) i)) (uS X)
      (uS_comm X)) i)).trans ((Category.assoc _ _ _).trans (congrArg (uS X i ≫ ·) e2)))
  exact lhs.trans (key.trans rhs.symm)

/-- **The derived unit at `X` follows from the derived units at all truncations `X^[n]`.** -/
theorem derivedUnit_of_trunc (h : ∀ n, DerivedUnit (Trunc.trunc n X)) : DerivedUnit X := by
  refine ⟨_, repl X, FiltRep.repColim_fibrant _, repl_WOmega X, ?_⟩
  have hw : ∀ i, Spectrum.IsStableWeakEquivalence (uS X i) := fun i =>
    (derivedUnit_iff (Trunc.trunc i X) (FiltRep.repC_rlp (vD X) i) (FiltRep.repc (vD X) i)
      (llp_rlp_genJ_le_WOmega _ (FiltRep.repc_llp (vD X) i))).1 (h i)
  have hB : ∀ i, (forgetSeq.obj (FiltRep.repC (vD X) i)).IsKanOmegaSpectrum := fun i => by
    have := (rlp_genJ_terminal_iff_omega _).1 (FiltRep.repC_rlp (vD X) i)
    exact isKanOmegaSpectrum_forgetSeq this.1 this.2
  have hc := SeqFilt.stableWeak_colimMap_of_fibrant (fun i => Trunc.τ i X)
    (fun i => forgetSeq.map (FiltRep.repg (vD X) i)) (uS X) (uS_comm X) hw hB
  have e : forgetSeqAdj.unit.app X ≫ forgetSeq.map (repl X) =
      (eX X).inv ≫ colimMap (seqMap (fun i => Trunc.τ i X) (fun i => forgetSeq.map (FiltRep.repg (vD X) i))
        (uS X) (uS_comm X)) ≫ (eU X).hom := by
    rw [← unit_square, Iso.inv_hom_id_assoc]
  rw [e]
  exact (stableWeak_iso (eX X).symm).comp (hc.comp (stableWeak_iso (eU X)))

/-- **For strictly cofibrant `X`, the derived units at all free `F̃_n X_n` give the derived unit at `X`.** -/
theorem derivedUnit_of_free (hX : Spectrum.IsStrictCofibration (Spectrum.fromZero X))
    (h : ∀ n, DerivedUnit ((seqFreeSpectrum n).obj (X.E n))) : DerivedUnit X := by
  refine derivedUnit_of_trunc X fun n => ?_
  have hkW : ∀ Y : SymmetricSpectrum, WOmega (jRepη.app Y) := fun _ =>
    llp_rlp_genJ_le_WOmega _ (jRepη_llp _)
  rw [derivedUnit_iff _ (jRep_rlp _) _ (hkW _)]
  exact (Trunc.derivedUnit_trunc_iff_free hX n (jRep_rlp _) (jRep_rlp _) _ _ (jRepη_llp _) (hkW _)
    (hkW _)).1 ((derivedUnit_iff _ (jRep_rlp _) _ (hkW _)).1 (h n))

end Main

end StableAdams.ConnectiveComplexKTheory.SymStab.UnitAsm
