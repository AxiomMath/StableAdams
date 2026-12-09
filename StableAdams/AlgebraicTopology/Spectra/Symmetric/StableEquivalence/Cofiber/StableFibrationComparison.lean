module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.QuotientStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable cofiber comparison, and `R3`

* `isIso_of_level`: a map of retained sequential spectra which is an isomorphism in every level is an
  isomorphism.
* `forgetSeq_isPushout`: `U = forgetSeq` carries pushout squares of symmetric spectra to pushout squares
  of retained sequential spectra (levelwise pushouts, `forgetSeq_isPushout_level`, and the levels
  of spectra preserve colimits).
* **`cofiberComparisonInput`**: `CofiberComparisonInput` holds — for every `J`-injective `q : E ⟶ B`
  (arbitrary target), the cofiber comparison `E ⊔_{E ×_B *} * ⟶ B` is a stable equivalence. Proof: `U`
  carries the defining pullback/pushout squares to a pullback (right adjoint) and a pushout, `U q` is a
  level fibration, so the root-delivered `StableAdams.FiberQuotientStableEquivalence.sequential_level_fibration_stable_fiber_quotient`
  makes `U` of the comparison a `π^{seq}`-isomorphism, and `WOmega_of_piSeq` concludes.
* **`rlp_genJ_inf_WOmega_eq'`** (`R3`, arbitrary target): `J.rlp ⊓ W_Ω = genI.rlp`;
  **`llp_rlp_genJ_eq'`**: `J.rlp.llp = genI.rlp.llp ⊓ W_Ω`; **`stableModelStructure`**: the stable model
  structure (projective cofibrations, `J`-fibrations, `W_Ω`), now unconditional.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- A levelwise isomorphism of retained sequential spectra is an isomorphism. -/
theorem isIso_of_level {X Y : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (f : X ⟶ Y) (h : ∀ n, IsIso (f.f n)) :
    IsIso f := by
  refine ⟨⟨⟨fun n => inv (f.f n), fun n => ?_⟩, ?_, ?_⟩⟩
  · apply (cancel_mono (f.f (n + 1))).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, f.comm n,
      ← Category.assoc, StableAdams.GammaSpaceHomotopyTheory.Spectrum.smashMap_id_comp, IsIso.inv_hom_id]
    have h1 : StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap (𝟙 StableAdams.GammaSpaceHomotopyTheory.ptCircle) (𝟙 (Y.E n)) = 𝟙 _ :=
      NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl
    rw [h1, Category.id_comp]
  · exact StableAdams.GammaSpaceHomotopyTheory.Spectrum.hom_ext fun n => IsIso.hom_inv_id (f.f n)
  · exact StableAdams.GammaSpaceHomotopyTheory.Spectrum.hom_ext fun n => IsIso.inv_hom_id (f.f n)

/-- **`U` carries pushout squares to pushout squares** of retained sequential spectra. -/
theorem forgetSeq_isPushout {W X Y Z : SymmetricSpectrum} {a : W ⟶ X} {b : W ⟶ Y} {u : X ⟶ Z}
    {v : Y ⟶ Z} (h : IsPushout a b u v) :
    IsPushout (forgetSeq.map a) (forgetSeq.map b) (forgetSeq.map u) (forgetSeq.map v) := by
  have hw : forgetSeq.map a ≫ forgetSeq.map u = forgetSeq.map b ≫ forgetSeq.map v := by
    rw [← Functor.map_comp, h.w, Functor.map_comp]
  let po := IsPushout.of_hasPushout (forgetSeq.map a) (forgetSeq.map b)
  let φ := po.desc (forgetSeq.map u) (forgetSeq.map v) hw
  have hl : pushout.inl (forgetSeq.map a) (forgetSeq.map b) ≫ φ = forgetSeq.map u := po.inl_desc _ _ _
  have hr : pushout.inr (forgetSeq.map a) (forgetSeq.map b) ≫ φ = forgetSeq.map v := po.inr_desc _ _ _
  have hiso : ∀ n, IsIso (φ.f n) := fun n => by
    have h1 := po.map (StableAdams.GammaSpaceHomotopyTheory.Spectrum.level n)
    have h2 := forgetSeq_isPushout_level h n
    have e : φ.f n = (h1.isoIsPushout _ _ h2).hom := by
      apply h1.hom_ext
      · exact (congrArg (fun g => StableAdams.GammaSpaceHomotopyTheory.Spectrum.Hom.f g n) hl).trans
          (IsPushout.inl_isoIsPushout_hom _ _ h1 h2).symm
      · exact (congrArg (fun g => StableAdams.GammaSpaceHomotopyTheory.Spectrum.Hom.f g n) hr).trans
          (IsPushout.inr_isoIsPushout_hom _ _ h1 h2).symm
    rw [e]; exact Iso.isIso_hom _
  have : IsIso φ := isIso_of_level φ hiso
  exact IsPushout.of_iso po (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso φ)
    (by simp) (by simp) (by simpa using hl) (by simpa using hr)

/-- **The stable cofiber comparison.** For every `J`-injective map `q : E ⟶ B` of symmetric spectra
(arbitrary target), `E ⊔_{E ×_B *} * ⟶ B` is a stable equivalence. -/
theorem cofiberComparisonInput : CofiberComparisonInput := by
  intro E B q hq
  apply WOmega_of_piSeq
  have := forgetSeqAdj.rightAdjoint_preservesLimits
  have hT : IsTerminal (forgetSeq.obj (⊤_ SymmetricSpectrum)) :=
    (isZero_forgetSeq_terminal terminalIsTerminal).isTerminal
  have hlev : levelF q := ((rlp_genJ_iff q).1 hq).1
  have hp : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsLevelFibration (forgetSeq.map q) := fun n => hlev n
  have hpb := (IsPullback.of_hasPullback q (spBasePt B)).map forgetSeq
  have hpo := forgetSeq_isPushout (IsPushout.of_hasPushout (pullback.fst q (spBasePt B))
    (pullback.snd q (spBasePt B)))
  have hS := StableAdams.FiberQuotientStableEquivalence.sequential_level_fibration_stable_fiber_quotient _ _ _ _ _ _
    (forgetSeq.map (cofiberComparison q)) hT hp hpb hpo
    (by rw [← Functor.map_comp, cofiberComparison, pushout.inl_desc])
    (by rw [← Functor.map_comp, cofiberComparison, pushout.inr_desc])
  exact fun k => hS k

/-- **`R3`** (arbitrary target): `J`-injective stable equivalences are exactly the level trivial
fibrations. -/
theorem rlp_genJ_inf_WOmega_eq' : J.rlp ⊓ WOmega = genI.rlp :=
  rlp_genJ_inf_WOmega_eq cofiberComparisonInput

/-- Stable trivial cofibrations are exactly the `J`-cofibrations. -/
theorem llp_rlp_genJ_eq' : J.rlp.llp = genI.rlp.llp ⊓ WOmega :=
  llp_rlp_genJ_eq cofiberComparisonInput

/-- **The stable model structure on symmetric spectra** (projective cofibrations, `J`-fibrations,
weak equivalences `W_Ω`). -/
@[instance_reducible]
noncomputable def stableModelStructure : ModelCategory SymmetricSpectrum :=
  stableModel cofiberComparisonInput

/-! ### The Quillen pair `V ⊣ U` -/

/-! ### The central (`J_p`-local) structure -/

/-- **The central cofiber comparison.** -/
theorem cofiberComparisonInputP (p : ℕ) : CofiberComparisonInputP p := fun q hq =>
  WOmega_le_WJp p _ (cofiberComparisonInput q (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hq))

/-- **`R3_p`**: `J_p`-injective `W_{J_p}`-maps are exactly the level trivial fibrations. -/
theorem rlp_genJp_inf_WJp_eq' (p : ℕ) : (Jp p).rlp ⊓ WJp p = genI.rlp :=
  rlp_genJp_inf_WJp_eq p (cofiberComparisonInputP p)

theorem llp_rlp_genJp_eq' (p : ℕ) : (Jp p).rlp.llp = genI.rlp.llp ⊓ WJp p :=
  llp_rlp_genJp_eq p (cofiberComparisonInputP p)

/-- **The central (`p`-local) model structure** (projective cofibrations, `J_p`-fibrations, `W_{J_p}`). -/
@[instance_reducible]
noncomputable def centralModelStructure (p : ℕ) : ModelCategory SymmetricSpectrum :=
  centralModel p (cofiberComparisonInputP p)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
