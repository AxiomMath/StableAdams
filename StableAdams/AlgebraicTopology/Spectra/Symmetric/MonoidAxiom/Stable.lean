module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyColimit
public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.TrivialCofibrationLifting
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.FreeModuleLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SmashCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable monoid axiom for arbitrary symmetric spectra

For the relative smash product of symmetric spectra, the generating set `J`, the stable
equivalences `W_Ω`, and an ARBITRARY symmetric spectrum `X` (no cofibrancy):

* **`whiskerLeft_lam_WOmega`**: `X ◁ λ_n ∈ W_Ω` (transfer from the cofibrant replacement
  `cofRep X ⟶ X`, `whiskerLeft_free_transfer`);
* `isLevelKan_ihom`, `adjStruct_ihom_weak`, **`rlp_J_ihom`**: for `Z` an injective-fibrant level-Kan
  `Ω`-spectrum, the internal hom `[X, Z]` is `J`-fibrant: its levels are mapping complexes into `Z`
  and its adjoint structure maps are restriction along `X ◁ λ_n` (`mapPre_ihom_iff`);
* `rlp_I_mapPre_whiskerLeft`: for every `J`-cofibration `g`, `Map(X ◁ g, Z)` is a trivial Kan
  fibration for every such `Z`;
* `monoidJ`: the class of all `X ◁ g`, `X` arbitrary; **`monoidJ_llp_le_WOmega`**: its left lifting
  closure lies in `W_Ω`; this closure is stable under cobase change and transfinite composition,
  so **`monoid_axiom_J`**: every transfinite composition of cobase changes of maps `X ◁ g` lies in
  `W_Ω`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty

set_option linter.style.haveILetI false

universe w

namespace StableAdams.SymmetricMonoidalLocalization.StableMonoid

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
  StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

/-! ### Cofibrant replacement and maps between free spectra -/

lemma levelW_of_rlp_genI {E F : SymmetricSpectrum} (q : E ⟶ F) (h : genI.rlp q) : levelW q :=
  fun n => KanQuillen.rlp_I_le_weakEquivalences _ ((rlp_genI_iff q).1 h n)

/-- Free spectra are projectively cofibrant, in the `genI` vocabulary. -/
lemma free_genI_cof (k : ℕ) (K : PointedSSet.{0}) :
    genI.rlp.llp (initial.to ((freeSpectrum k).obj K)) := by
  letI := projLevelModel
  have h := free_isCofibrant k K
  rw [HomotopicalAlgebra.isCofibrant_iff, HomotopicalAlgebra.cofibration_iff] at h
  exact h

/-- **Transfer from the cofibrant replacement** for maps between free spectra: if
`cofRep X ◁ g ∈ W` then `X ◁ g ∈ W`, for every class `W` with two-out-of-three containing the level
weak maps. -/
theorem whiskerLeft_free_transfer (W : MorphismProperty SymmetricSpectrum)
    [W.HasTwoOutOfThreeProperty] (hW : levelW ≤ W) {a b : ℕ} {K L : PointedSSet.{0}}
    (g : (freeSpectrum a).obj K ⟶ (freeSpectrum b).obj L) (X : SymmetricSpectrum)
    (h : W (cofRep.obj X ◁ g)) : W (X ◁ g) := by
  let q : cofRep.obj X ⟶ X := cofRepπ.app X
  have hq : levelW q := levelW_of_rlp_genI q (cofRepπ_rlp X)
  have h1 : W (q ▷ (freeSpectrum a).obj K) := hW _ (whiskerRight_free_levelW q hq a K)
  have h2 : W (q ▷ (freeSpectrum b).obj L) := hW _ (whiskerRight_free_levelW q hq b L)
  have sq : cofRep.obj X ◁ g ≫ q ▷ (freeSpectrum b).obj L = q ▷ (freeSpectrum a).obj K ≫ X ◁ g :=
    whisker_exchange q g
  have h3 : W (q ▷ (freeSpectrum a).obj K ≫ X ◁ g) := by
    rw [← sq]
    exact W.comp_mem _ _ h h2
  exact W.of_precomp _ _ h1 h3

/-- **`X ◁ λ_n` is a stable equivalence for every spectrum `X`.** -/
theorem whiskerLeft_lam_WOmega (X : SymmetricSpectrum) (n : ℕ) : WOmega (X ◁ lam n) := by
  refine whiskerLeft_free_transfer WOmega levelW_le_WOmega (lam n) X ?_
  exact (MorphismProperty.arrow_mk_iso_iff WOmega (CategoryTheory.Arrow.isoMk (β_ _ _) (β_ _ _)
    (BraidedCategory.braiding_naturality_left (lam n) (cofRep.obj X)).symm)).1
    (lamWhiskerCof_WOmega n (cofRep_cofibrant X))

/-! ### The internal hom into a test object -/

/-- `φ : [X, [A, Z]] ⟶ [A ⊗ X, Z]` is invertible (inverse `ψ`). -/
instance phi_isIso (A X Z : SymmetricSpectrum) : IsIso (IhomComp.phi A X Z) :=
  ⟨⟨IhomComp.psi A X Z, IhomComp.phi_psi A X Z, IhomComp.psi_phi A X Z⟩⟩

/-- **`Map(f, [X, Z])` versus `Map(X ◁ f, Z)`** in the `ev₀ (pre -)` vocabulary: the two maps
are conjugate by the isomorphisms `φ` (natural in the source, `IhomComp.phi_pre_right`), so they
share every property respecting isomorphisms. -/
theorem pre_ihom_iff (P : MorphismProperty SSet.{0}) [P.RespectsIso] (X : SymmetricSpectrum)
    {A' A : SymmetricSpectrum} (f : A' ⟶ A) (Z : SymmetricSpectrum) :
    P ((evSpectrum 0).map ((pre f).app ((ihom X).obj Z))).right ↔
      P ((evSpectrum 0).map ((pre (X ◁ f)).app Z)).right := by
  have e := congrArg (fun φ => ((evSpectrum 0).map φ).right) (IhomComp.phi_pre_right f X Z)
  simp only [Functor.map_comp, Under.comp_right] at e
  haveI : IsIso ((evSpectrum 0).map (IhomComp.phi X A Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (IhomComp.phi X A Z))
  haveI : IsIso ((evSpectrum 0).map (IhomComp.phi X A' Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (IhomComp.phi X A' Z))
  refine (P.cancel_right_of_respectsIso _
    ((evSpectrum 0).map (IhomComp.phi X A' Z)).right).symm.trans ?_
  rw [e]
  exact P.cancel_left_of_respectsIso _ _

/-- Transport of a property along an equality of mapping bifunctors (generic). -/
lemma prop_of_bifunctor_eq (P : MorphismProperty SSet.{0}) {C : Type*} [Category C]
    {F G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}} (e : F = G) {A B : C} (g : A ⟶ B) (Z : C)
    (h : P ((F.map g.op).app Z).right) : P ((G.map g.op).app Z).right := by
  subst e; exact h

/-- `Map(g, W)` in the `mapPre` and in the `ev₀ (pre g)` vocabulary. -/
lemma mapPre_iff_pre (P : MorphismProperty SSet.{0}) {A B : SymmetricSpectrum} (g : A ⟶ B)
    (W : SymmetricSpectrum) :
    P (mapPre g W).right ↔ P ((evSpectrum 0).map ((pre g).app W)).right := by
  constructor
  · intro h
    have h' := prop_of_bifunctor_eq P MapG_eq_mapR g W h
    rwa [mapR_map_app] at h'
  · intro h
    rw [← mapR_map_app] at h
    exact prop_of_bifunctor_eq P MapG_eq_mapR.symm g W h

/-- **`Map(f, [X, Z])` has a property respecting isomorphisms iff `Map(X ◁ f, Z)` has it.** -/
theorem mapPre_ihom_iff (P : MorphismProperty SSet.{0}) [P.RespectsIso] (X : SymmetricSpectrum)
    {A' A : SymmetricSpectrum} (f : A' ⟶ A) (Z : SymmetricSpectrum) :
    P (mapPre f ((ihom X).obj Z)).right ↔ P (mapPre (X ◁ f) Z).right := by
  exact (mapPre_iff_pre P f _).trans ((pre_ihom_iff P X f Z).trans (mapPre_iff_pre P (X ◁ f) Z).symm)

/-- Weakness transfers across a square of based maps with invertible sides. -/
lemma weak_of_sq₃ {A B C D E : PointedSSet.{0}} (f : A ⟶ B) (i : B ⟶ C) (j : A ⟶ D) (k : D ⟶ E)
    (g : E ⟶ C) [IsIso i] [IsIso j] [IsIso k] (h : f ≫ i = j ≫ k ≫ g)
    (hf : SSetW.IsWeakEquivalence f.right) : SSetW.IsWeakEquivalence g.right := by
  have hg : g = inv k ≫ inv j ≫ f ≫ i := by
    rw [h]; simp
  rw [hg, Under.comp_right, Under.comp_right, Under.comp_right]
  haveI : IsIso (inv k).right := (CategoryTheory.Under.forget _).map_isIso (inv k)
  haveI : IsIso (inv j).right := (CategoryTheory.Under.forget _).map_isIso (inv j)
  haveI : IsIso i.right := (CategoryTheory.Under.forget _).map_isIso i
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((SSetW.isWeakEquivalence_of_isIso _).comp
    (hf.comp (SSetW.isWeakEquivalence_of_isIso _)))

/-- Weakness transfers across a square of based maps with invertible sides. -/
lemma weak_of_sq₂ {A B C D : PointedSSet.{0}} (f : A ⟶ B) (i : B ⟶ C) (j : A ⟶ D) (g : D ⟶ C)
    [IsIso i] [IsIso j] (h : f ≫ i = j ≫ g) (hf : SSetW.IsWeakEquivalence f.right) :
    SSetW.IsWeakEquivalence g.right :=
  weak_of_sq₃ f i j (𝟙 _) g (by rw [h, Category.id_comp]) hf

/-- The two quiver structures on a category (through `ReflQuiver`, as in `mapPre`, and through
`CategoryStruct`, as in `lam_map`) give the same opposite morphism. Stated for an arbitrary category,
so that the kernel never compares the two instance paths on the concrete category of spectra. -/
lemma op_refl_eq {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    @Quiver.Hom.op C (@ReflQuiver.toQuiver C (@catToReflQuiver C _)) X Y f =
      @Quiver.Hom.op C (@CategoryStruct.toQuiver C Category.toCategoryStruct) X Y f := rfl

/-- Restriction along `λ_n` is weak iff the adjoint structure map is (one direction). -/
theorem adjStruct_weak_of_lamMap (E : SymmetricSpectrum) (n : ℕ)
    (h : SSetW.IsWeakEquivalence (mapPre (lam n) E).right) :
    SSetW.IsWeakEquivalence (adjStruct E n).right := by
  have hl : (MapG.map (lam n).op).app E ≫ (phiC n E).hom = (phiS n E).hom ≫ adjStruct E n := by
    rw [phiC_hom, phiS_hom, Category.assoc]
    exact lam_map E n
  have h' : SSetW.IsWeakEquivalence ((MapG.map (lam n).op).app E).right :=
    (op_refl_eq (lam n)) ▸ h
  exact weak_of_sq₂ _ _ _ _ hl h'

/-- **`[X, Z]` is level Kan** for every `X` and injective-fibrant `Z`. -/
theorem isLevelKan_ihom (X : SymmetricSpectrum) {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z) :
    IsLevelKan ((ihom X).obj Z) := isLevelKan_of_kan fun n => by
  have hK := (Inj.injLevel_mapping_complex_kan (X ⊗ (freeSpectrum n).obj (𝟙_ PointedSSet.{0})) Z hZ).2
  let e : (evSpectrum n).obj ((ihom X).obj Z) ≅
      (MapG.obj (op (X ⊗ (freeSpectrum n).obj (𝟙_ PointedSSet.{0})))).obj Z :=
    (unitHomIso _).symm ≪≫ ((phiG n (𝟙_ PointedSSet.{0})).app _).symm ≪≫
      (evSpectrum 0).mapIso
        { hom := IhomComp.phi X ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})) Z
          inv := IhomComp.psi X ((freeSpectrum n).obj (𝟙_ PointedSSet.{0})) Z
          hom_inv_id := IhomComp.phi_psi _ _ _
          inv_hom_id := IhomComp.psi_phi _ _ _ }
  exact @StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso _ _ ((CategoryTheory.Under.forget _).mapIso e).symm hK

/-- **The adjoint structure maps of `[X, Z]` are weak.** -/
theorem adjStruct_ihom_weak (X : SymmetricSpectrum) {Z : SymmetricSpectrum}
    (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) (n : ℕ) :
    SSetW.IsWeakEquivalence (adjStruct ((ihom X).obj Z) n).right := by
  have h1 : SSetW.IsWeakEquivalence (mapPre (X ◁ lam n) Z).right :=
    whiskerLeft_lam_WOmega X n Z hZ hK hΩ
  have h2 : SSetW.IsWeakEquivalence (mapPre (lam n) ((ihom X).obj Z)).right :=
    (mapPre_ihom_iff SSetW.weakEquivalences X (lam n) Z).2 h1
  exact adjStruct_weak_of_lamMap _ n h2

/-- **`[X, Z]` is `J`-fibrant** for every spectrum `X` and injective-fibrant level-Kan `Ω`-spectrum
`Z`. -/
theorem rlp_J_ihom (X : SymmetricSpectrum) {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z)
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) : J.rlp (terminal.from ((ihom X).obj Z)) :=
  (rlp_genJ_terminal_iff_simplicialOmega _).2 ⟨isLevelKan_ihom X hZ, adjStruct_ihom_weak X hZ hK hΩ⟩

/-! ### The monoid axiom: whiskering cofibrations by an arbitrary spectrum -/

/-- `Map(X ◁ g, Z)` is a trivial Kan fibration for every `J`-cofibration `g`, every spectrum `X` and
every injective-fibrant level-Kan `Ω`-spectrum `Z`. -/
theorem rlp_I_mapPre_whiskerLeft (X : SymmetricSpectrum) {A B : SymmetricSpectrum} (g : A ⟶ B)
    (hg : J.rlp.llp g) (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) : SSet.modelCategoryQuillen.I.rlp (mapPre (X ◁ g) Z).right :=
  (mapPre_ihom_iff SSet.modelCategoryQuillen.I.rlp X g Z).1
    (rlp_I_mapPre_of_llp_rlp_genJ g hg _ (rlp_J_ihom X hZ hK hΩ))

/-! ### Closure under cobase change and transfinite composition -/

/-- The maps isomorphic to `X ◁ g` for an arbitrary spectrum `X` and a `J`-cofibration `g`. -/
def monoidJ : MorphismProperty SymmetricSpectrum := fun _ _ h =>
  ∃ (X A B : SymmetricSpectrum) (g : A ⟶ B), J.rlp.llp g ∧
    Nonempty (CategoryTheory.Arrow.mk h ≅ CategoryTheory.Arrow.mk (X ◁ g))

lemma whiskerLeft_llp_omegaTest (E : SymmetricSpectrum) {A B : SymmetricSpectrum} (g : A ⟶ B)
    (hg : J.rlp.llp g) : omegaTest.llp (E ◁ g) := by
  rintro _ _ t ⟨x⟩
  have hm := rlp_I_mapPre_whiskerLeft E g hg x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
  have hc : SSet.modelCategoryQuillen.I.rlp (cornerMap (E ◁ g) (terminal.from x.1.1)) :=
    rlp_I_corner_of_app MapG (E ◁ g) x.1.1 isTerminal_mapG_terminal hm
  exact (lift_omegaTest_iff (E ◁ g) x).2 (hc _ ⟨x.2⟩)

/-- Every map lifting against the `W_Ω` test maps lies in `W_Ω` (no cofibrancy). -/
theorem llp_omegaTest_le_WOmega : omegaTest.llp ≤ WOmega := fun _ _ f hl Z hZ hK hΩ =>
  KanQuillen.rlp_I_le_weakEquivalences _ (rlp_I_app_of_corner MapG f Z isTerminal_mapG_terminal
    (by
      rintro _ _ _ ⟨m⟩
      exact corner_lift_of_llp_omegaTest hl Z hZ hK hΩ m))

lemma monoidJ_le_llp_omegaTest : monoidJ ≤ omegaTest.llp := by
  rintro _ _ h ⟨X, A, B, g, hg, ⟨e⟩⟩ _ _ t ht
  exact (HasLiftingProperty.iff_of_arrow_iso_left e t).2 (whiskerLeft_llp_omegaTest X g hg t ht)

/-- **The left lifting closure of all `X ◁ g` lies in `W_Ω`.** -/
theorem monoidJ_llp_le_WOmega : monoidJ.rlp.llp ≤ WOmega := fun _ _ f hf =>
  llp_omegaTest_le_WOmega _ fun _ _ t ht => hf t fun _ _ h hh => monoidJ_le_llp_omegaTest _ hh t ht

/-- **Monoid axiom (stable), closed form**: every transfinite composition of cobase changes of maps
`X ◁ g` (`X` arbitrary, `g` a `J`-cofibration) lies in `W_Ω`. -/
theorem monoid_axiom_J :
    (monoidJ.pushouts).transfiniteCompositions.{w} ≤ WOmega := by
  have h1 : monoidJ.pushouts ≤ monoidJ.rlp.llp :=
    (MorphismProperty.pushouts_monotone (MorphismProperty.le_llp_rlp monoidJ)).trans
      MorphismProperty.pushouts_le
  exact ((MorphismProperty.transfiniteCompositions_monotone.{w} h1).trans
    (MorphismProperty.transfiniteCompositions_le _)).trans monoidJ_llp_le_WOmega

end StableAdams.SymmetricMonoidalLocalization.StableMonoid
