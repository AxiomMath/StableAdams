module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Truncation.Cofibrant
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.KenBrown
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived unit at a truncation is the derived unit at a free spectrum

* `mono_of_smash_pt`, `mono_free_σ`, **`isStrictCofibration_free`**: the free sequential spectra
  `F̃_n A` (`seqFreeSpectrum`) are strictly cofibrant;
* `isStrictCofibration_initial_of_fromZero`: strict cofibrancy of `0 ⟶ E` gives that of `⊥ ⟶ E`
  (stable model cofibrations contain isomorphisms and are closed under composition);
* `isIso_colimMap_of_eventually`: a map of `ℕ`-diagrams that is an isomorphism from some stage on induces
  an isomorphism of colimits (restriction along the final `k ↦ k + N`);
* **`isStableWeakEquivalence_of_eventually`**: a map of sequential spectra that is a level weak equivalence
  in every level `≥ N` is a stable weak equivalence; in particular `F̃_n X_n ⟶ X^[n]`;
* **`derivedUnit_trunc_iff_free`**: for strictly cofibrant `X`, the derived unit of `V ⊣ U` at the truncation
  `X^[n]` is a stable weak equivalence iff it is at `F̃_n X_n` (`derivedUnit_iff_of_stable`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Trunc

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.SeqFree StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- Every map out of `A ∧ ∗` is a monomorphism (its levels are singletons). -/
lemma mono_of_smash_pt {A X : PtSSet.{0}} (g : PtSSet.smash A PtSSet.pt ⟶ X) : Mono g := by
  rw [PtSSet.mono_iff_injective]
  intro K x y _
  obtain ⟨a, p, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_surjective x
  obtain ⟨b, q, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_surjective y
  obtain rfl : p = (PtSSet.pt.obj K).point := Subsingleton.elim _ _
  obtain rfl : q = (PtSSet.pt.obj K).point := Subsingleton.elim _ _
  rw [StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_right, StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_right]

/-- The structure maps of free sequential spectra are monomorphisms. -/
theorem mono_free_σ : ∀ (n : ℕ) (A : PtSSet.{0}) (m : ℕ), Mono (((seqFreeSpectrum n).obj A).σ m)
  | 0, A, m => mono_seqSuspension_σ A m
  | _ + 1, _, 0 => mono_of_smash_pt _
  | n + 1, A, m + 1 => mono_free_σ n A m

/-- **Free sequential spectra are strictly cofibrant.** -/
theorem isStrictCofibration_free (n : ℕ) (A : PtSSet.{0}) :
    Spectrum.IsStrictCofibration (Spectrum.fromZero ((seqFreeSpectrum n).obj A)) :=
  isStrictCofibration_fromZero_of_mono _ (mono_free_σ n A)

section
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- Strict cofibrancy of `0 ⟶ E` gives strict cofibrancy of `⊥ ⟶ E`. -/
theorem isStrictCofibration_initial_of_fromZero (E : Spectrum.{0})
    (h : Spectrum.IsStrictCofibration (Spectrum.fromZero E)) : Spectrum.IsStrictCofibration (initial.to E) := by
  let e : ⊥_ Spectrum.{0} ≅ Spectrum.zero := initialIsoIsInitial Spectrum.isInitialZero
  have he : initial.to E = e.hom ≫ Spectrum.fromZero E := initial.hom_ext _ _
  have h1 : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (e.hom ≫ Spectrum.fromZero E :
      (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (E : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := by
    refine (cofibrations _).comp_mem _ _ ?_ ((StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.1 _).2 h)
    have hiso : IsIso (C := StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (e.hom : (⊥_ Spectrum.{0} : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶
        (Spectrum.zero : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
    exact (cofibrations _).of_isIso _
  rw [he]
  exact (StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory_clauses.1 _).1 h1

end

/-- A map of `ℕ`-diagrams that is an isomorphism from stage `N` on induces an isomorphism of colimits. -/
theorem isIso_colimMap_of_eventually {D : Type*} [Category D] [HasColimitsOfShape ℕ D] {F G : ℕ ⥤ D}
    (α : F ⟶ G) (N : ℕ) (h : ∀ k, N ≤ k → IsIso (α.app k)) : IsIso (colimMap α) := by
  let s : ℕ ⥤ ℕ := (show Monotone (· + N : ℕ → ℕ) from fun _ _ h => Nat.add_le_add_right h N).functor
  have : s.Final := by
    rw [Monotone.final_functor_iff]
    exact fun j => ⟨j, Nat.le_add_right j N⟩
  have : ∀ k, IsIso ((Functor.whiskerLeft s α).app k) := fun k => h (k + N) (Nat.le_add_left N k)
  have : IsIso (Functor.whiskerLeft s α) := NatIso.isIso_of_isIso_app _
  have e : colimit.pre F s ≫ colimMap α = colimMap (Functor.whiskerLeft s α) ≫ colimit.pre G s := by
    ext k; simp
  have e' : colimMap α = inv (colimit.pre F s) ≫ colimMap (Functor.whiskerLeft s α) ≫ colimit.pre G s := by
    rw [← e, IsIso.inv_hom_id_assoc]
  rw [e']; infer_instance

/-- **A map that is a level weak equivalence in every level `≥ N` is a stable weak equivalence.** -/
theorem isStableWeakEquivalence_of_eventually {E E' : Spectrum.{0}} (f : E ⟶ E') (N : ℕ)
    (hf : ∀ n, N ≤ n → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n))) :
    Spectrum.IsStableWeakEquivalence f := by
  intro q
  refine isIso_colimMap_of_eventually (Spectrum.stableDiagramMap f q) N fun k hk => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb := StableAdams.GammaSpaceHomotopyTheory.bijective_basedHomotopyGroupMap (N := Fin (Spectrum.stableS0 q + k + 2))
    (Spectrum.realMap f (Spectrum.stableN0 q + k)).f (Spectrum.realMap f (Spectrum.stableN0 q + k)).map_pt
    ((hf (Spectrum.stableN0 q + k) (le_trans hk (Nat.le_add_left k _))).2 _ _)
  exact (Additive.ofMul.bijective.comp hb).comp Additive.toMul.bijective

/-- `F̃_n X_n ⟶ X^[n]` is a stable weak equivalence. -/
theorem isStableWeakEquivalence_freeTrunc (n : ℕ) (X : Spectrum.{0}) :
    Spectrum.IsStableWeakEquivalence (freeTrunc n X) :=
  isStableWeakEquivalence_of_eventually _ n fun k hk => by
    have := isIso_freeTrunc_f n X k hk
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **The derived unit at `X^[n]` is a stable weak equivalence iff it is at `F̃_n X_n`.** -/
theorem derivedUnit_trunc_iff_free {X : Spectrum.{0}}
    (hX : Spectrum.IsStrictCofibration (Spectrum.fromZero X)) (n : ℕ)
    {L L' : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (hL' : J.rlp (terminal.from L'))
    (j : forgetSeqLeft.obj ((seqFreeSpectrum n).obj (X.E n)) ⟶ L)
    (j' : forgetSeqLeft.obj (trunc n X) ⟶ L') (hjc : J.rlp.llp j) (hj : WOmega j) (hj' : WOmega j') :
    Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app _ ≫ forgetSeq.map j) ↔
      Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app (trunc n X) ≫ forgetSeq.map j') :=
  derivedUnit_iff_of_stable (freeTrunc n X)
    (isStrictCofibration_initial_of_fromZero _ (isStrictCofibration_free n (X.E n)))
    (isStrictCofibration_initial_of_fromZero _ ((trunc_cofibrant_clause hX).1 n))
    (isStableWeakEquivalence_freeTrunc n X) hL hL' j j' hjc hj hj'

end StableAdams.ConnectiveComplexKTheory.SymStab.Trunc
