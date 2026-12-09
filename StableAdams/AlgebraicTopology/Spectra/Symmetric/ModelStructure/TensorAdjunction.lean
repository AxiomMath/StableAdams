module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial model structure of symmetric spectra: tensors, adjunction and SM7

With the actual enrichment `symSimplicial` (mapping simplicial sets `U(Map(A, B)) = U(F_𝕊(A, B)₀)`):

* `tensU`: the unbased tensor `A ⊗ K := A ∧ F₀(K₊)` (`TK` precomposed with the actual `(-)₊`);
* `adjS : tensU ⊣₂ sHomFunctor`: the tensor/mapping parametrized adjunction, assembled from Mathlib's
  closed adjunction `internalHomAdjunction₂`, `F₀ ⊣ ev₀` and `(-)₊ ⊣ U`, with right adjoint the actual
  enriched hom bifunctor;
* `sm7_of_pp`: **SM7** for any model structure on symmetric spectra satisfying the pushout-product axiom in which
  `F₀(m₊)` is a cofibration for every monomorphism `m` and a trivial one when `m` is a weak equivalence;
* `stable_Gp`, `central_Gp`: in `stableModelStructure` and `centralModelStructure p`, `F₀(m₊)` is a
  cofibration for every monomorphism `m` and a trivial one when `m` is a weak equivalence.

Universe: symmetric spectra are `Mod SymmetricSequence.{0} 𝕊`, so everything here is at universe `0`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra Opposite Simplicial
  MonoidalCategory.Arrow

attribute [-instance] CategoryTheory.catToReflQuiver

/- Instance-path alignment: the countable-colimit instances (pulled in by the stable-model imports) give a second
elaboration of `HasColimitsOfShape`/`HasFiniteColimits` for symmetric sequences, distinct from the one in the
`F₀ ⊣ ev₀` and enrichment modules; the latter is used throughout. -/
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

section GenAdj

/-! ### The transported tensor/mapping adjunction (generic) -/

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] (F : C ⥤ W) [F.LaxMonoidal]
  (e : ∀ v : C, (𝟙_ C ⟶ v) ≃ (𝟙_ W ⟶ F.obj v))
  (h : ∀ (v : C) (f : 𝟙_ C ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f)
  {L : W ⥤ C} (adj : L ⊣ F)

/-- The closed self-enrichment of `C` transported along the lax monoidal `F`. -/
abbrev trEnr : EnrichedOrdinaryCategory W C :=
  TransportEnrichment.enrichedOrdinaryCategory (F := F) (C := C) e h

/-- The hom bifunctor of the transported enrichment. -/
abbrev trHom : Cᵒᵖ ⥤ C ⥤ W := @eHomFunctor W _ _ C _ (trEnr F e h)

lemma trHom_obj_map (A : C) {B B' : C} (g : B ⟶ B') :
    ((trHom F e h).obj (op A)).map g = F.map ((ihom A).map g) :=
  (transport_eHomWhiskerLeft (F := F) (C := C) e h A g).trans
    (congrArg F.map (enrichedOrdinaryCategorySelf_eHomWhiskerLeft (C := C) A g))

lemma trHom_map_app {A A' : C} (f : A ⟶ A') (B : C) :
    ((trHom F e h).map f.op).app B = F.map ((pre f).app B) :=
  (transport_eHomWhiskerRight (F := F) (C := C) e h f B).trans
    (congrArg F.map (enrichedOrdinaryCategorySelf_eHomWhiskerRight (C := C) f B))

/-- `(A, K) ↦ A ⊗ L K`. -/
abbrev trTens (L : W ⥤ C) : C ⥤ W ⥤ C := curriedTensor C ⋙ (Functor.whiskeringLeft _ _ _).obj L

/-- The closed parametrized adjunction composed with `L ⊣ F` (right adjoint `F ∘ [-, -]`). -/
def trAdjI : trTens L ⊣₂ (internalHom ⋙ (Functor.whiskeringRight _ _ _).obj F) :=
  Inj.compAdj₂ internalHomAdjunction₂ adj

omit [MonoidalCategory W] [F.LaxMonoidal] in
lemma trAdjI_obj_map (A : C) {B B' : C} (g : B ⟶ B') :
    ((internalHom ⋙ (Functor.whiskeringRight C C W).obj F).obj (op A)).map g = F.map ((ihom A).map g) := rfl

omit [MonoidalCategory W] [F.LaxMonoidal] in
lemma trAdjI_map_app {A A' : C} (f : A ⟶ A') (B : C) :
    ((internalHom ⋙ (Functor.whiskeringRight C C W).obj F).map f.op).app B = F.map ((pre f).app B) := rfl

/-- The tensor adjunction at `A` with right adjoint the transported hom functor. -/
def trAdjA (A : C) : (trTens L).obj A ⊣ (trHom F e h).obj (op A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K B => (trAdjI F adj).homEquiv (X₁ := A) (X₂ := K) (X₃ := B)
      homEquiv_naturality_left_symm := fun {K K' B} k g =>
        (trAdjI F adj).homEquiv_symm_naturality_two (X₁ := A) k g
      homEquiv_naturality_right := fun {K B B'} g b => by
        rw [trHom_obj_map, ← trAdjI_obj_map]
        exact (trAdjI F adj).homEquiv_naturality_three (X₁ := A) b g }

/-- **The tensor/mapping parametrized adjunction of the transported enrichment.** -/
def trAdj₂ : trTens L ⊣₂ trHom F e h :=
  ParametrizedAdjunction.mk' (trAdjA F e h adj) (fun {A A'} f {K B} g => by
    simp only [trAdjA, Adjunction.mkOfHomEquiv_homEquiv]
    rw [trHom_map_app, ← trAdjI_map_app]
    exact (trAdjI F adj).homEquiv_naturality_one f g)

lemma trAdj₂_homEquiv {A B : C} {K : W} (g : ((trTens L).obj A).obj K ⟶ B) :
    (trAdj₂ F e h adj).homEquiv g = (trAdjI F adj).homEquiv g := by
  simp only [trAdj₂, ParametrizedAdjunction.homEquiv, ParametrizedAdjunction.mk', trAdjA,
    Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end GenAdj

attribute [local instance] symSimplicial

/-- `K ↦ F₀(K₊)`. -/
abbrev Gp : SSet.{0} ⥤ SymmetricSpectrum := plus ⋙ freeSpectrum 0

/-- **The unbased simplicial tensor** `(A, K) ↦ A ∧ F₀(K₊)`. -/
abbrev tensU : SymmetricSpectrum ⥤ SSet.{0} ⥤ SymmetricSpectrum := trTens Gp

/-- `F₀((-)₊) ⊣ U ev₀`. -/
def adjGp : Gp ⊣ ev0U := Inj.plusAdj.comp adj0

/-- **The tensor/mapping parametrized adjunction** `Hom(A ∧ F₀K₊, B) ≃ Hom(K, Map(A, B))`, with right adjoint the
actual enriched hom bifunctor of `symSimplicial`. -/
def adjS : tensU ⊣₂ SimplicialCategory.sHomFunctor SymmetricSpectrum :=
  trAdj₂ ev0U unitEquiv unitEquiv_eq adjGp

/-! ### The pushout-product square of the tensor -/

section PO

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [HasPushouts C] {W : Type u₂}
  [Category.{v₂} W] (L : W ⥤ C)

/-- The Leibniz square of `trTens L` at `(i, m)`: the smash pushout product of `i` and `L m`. -/
def trPO {A A' : C} (i : A ⟶ A') {K K' : W} (m : K ⟶ K') : (trTens L).PushoutObjObj i m where
  pt := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).pt
  inl := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).inl
  inr := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).inr
  isPushout := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).isPushout
  ι := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).ι
  inl_ι := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).inl_ι
  inr_ι := (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) i (L.map m)).inr_ι

lemma trPO_ι {A A' : C} (i : A ⟶ A') {K K' : W} (m : K ⟶ K') :
    (trPO L i m).ι = ((pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk (L.map m))).hom := rfl

end PO

/-! ### Lifting in a model category -/

section Lift

universe v u

variable {X : Type u} [Category.{v} X] [ModelCategory X]

lemma lift_of_trivCof_fib {a b c d : X} (i : a ⟶ b) (p : c ⟶ d) (hi : trivialCofibrations X i)
    [Fibration p] : HasLiftingProperty i p := by
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff i).1 hi
  infer_instance

lemma lift_of_cof_trivFib {a b c d : X} (i : a ⟶ b) (p : c ⟶ d) (hi : cofibrations X i)
    [Fibration p] [WeakEquivalence p] : HasLiftingProperty i p := by
  haveI : Cofibration i := (HomotopicalAlgebra.cofibration_iff i).2 hi
  infer_instance

end Lift

/-! ### SM7 -/

section SM7

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **SM7 from the pushout-product axiom.** For any model structure on symmetric spectra satisfying the smash
pushout-product axiom, in which `F₀(m₊)` is a cofibration for every monomorphism `m` of simplicial sets and a
trivial cofibration if `m` is also a weak equivalence: for a cofibration `i` and a fibration `p`, the corner map
`Map(A', B) ⟶ Map(A, B) ×_{Map(A, B')} Map(A', B')` of the actual mapping simplicial sets is a Kan fibration, and
a weak equivalence if `i` or `p` is. -/
theorem sm7_of_pp [ModelCategory SymmetricSpectrum]
    (hpp : ∀ {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L),
      cofibrations SymmetricSpectrum f → cofibrations SymmetricSpectrum g →
        cofibrations SymmetricSpectrum ((pushoutProduct.obj (Arrow.mk f)).obj (Arrow.mk g)).hom ∧
        (trivialCofibrations SymmetricSpectrum f ∨ trivialCofibrations SymmetricSpectrum g →
          trivialCofibrations SymmetricSpectrum ((pushoutProduct.obj (Arrow.mk f)).obj (Arrow.mk g)).hom))
    (hG : ∀ {K L : SSet.{0}} (m : K ⟶ L), Mono m → cofibrations SymmetricSpectrum (Gp.map m) ∧
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m → trivialCofibrations SymmetricSpectrum (Gp.map m)))
    {A A' B B' : SymmetricSpectrum} (i : A ⟶ A') (p : B ⟶ B') [Cofibration i] [Fibration p]
    (sq : (SimplicialCategory.sHomFunctor SymmetricSpectrum).PullbackObjObj i p) :
    StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.IsKanFibration sq.π ∧
      (WeakEquivalence i ∨ WeakEquivalence p → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence sq.π) := by
  have lift : ∀ {K L : SSet.{0}} (m : K ⟶ L), HasLiftingProperty m sq.π ↔
      HasLiftingProperty ((pushoutProduct.obj (Arrow.mk i)).obj (Arrow.mk (Gp.map m))).hom p :=
    fun m => (adjS.hasLiftingProperty_iff (trPO Gp i m) sq).symm
  have hi : cofibrations SymmetricSpectrum i := Cofibration.mem
  constructor
  · have : fibrations SSet.{0} sq.π := by
      rw [← rlp_eq_of_wfs (trivialCofibrations SSet.{0}) (fibrations SSet.{0})]
      intro K L m hm
      obtain ⟨hm1, hm2⟩ := (mem_trivialCofibrations_iff m).1 hm
      have hmono : Mono m := (SSet.modelCategoryQuillen.cofibration_iff m).1 hm1
      rw [lift]
      have hGm := hG m hmono
      have hw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m := (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff m).1 hm2
      exact lift_of_trivCof_fib _ p ((hpp i _ hi hGm.1).2 (Or.inr (hGm.2 hw)))
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 ((HomotopicalAlgebra.fibration_iff _).2 this)
  · intro hw
    have : trivialFibrations SSet.{0} sq.π := by
      rw [← rlp_eq_of_wfs (cofibrations SSet.{0}) (trivialFibrations SSet.{0})]
      intro K L m hm
      have hmono : Mono m :=
        (SSet.modelCategoryQuillen.cofibration_iff m).1 ((HomotopicalAlgebra.cofibration_iff m).2 hm)
      rw [lift]
      have hGm := hG m hmono
      rcases hw with hw | hw
      · exact lift_of_trivCof_fib _ p ((hpp i _ hi hGm.1).2 (Or.inl (mem_trivialCofibrations i)))
      · exact lift_of_cof_trivFib _ p (hpp i _ hi hGm.1).1
    obtain ⟨-, h⟩ := (mem_trivialFibrations_iff _).1 this
    exact (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff _).1 h

/-- `F₀(m₊)` lifts against `q` iff `m` lifts against the level-zero map of `q`. -/
lemma Gp_lift_iff {K L : SSet.{0}} (m : K ⟶ L) {E E' : SymmetricSpectrum} (q : E ⟶ E') :
    HasLiftingProperty (Gp.map m) q ↔ HasLiftingProperty m (ProjLevel.lev 0 q) :=
  ProjLevel.free_plus_lift_iff 0 m q

/-- `F₀(m₊)` is a projective cofibration for every monomorphism `m`. -/
lemma Gp_cof {K L : SSet.{0}} (m : K ⟶ L) (hm : Mono m) : genI.rlp.llp (Gp.map m) := by
  intro E E' q hq
  rw [Gp_lift_iff]
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (ProjLevel.lev 0 q) := by
    rw [SSet.rlp_monomorphisms]
    exact (ProjLevel.rlp_genI_iff q).1 hq 0
  exact h m hm

/-- `F₀(m₊)` lifts against every `J`-injective map for every weak monomorphism `m`. -/
lemma Gp_llp_genJ {K L : SSet.{0}} (m : K ⟶ L) (hm : Mono m) (hw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m) :
    StableAdams.SectionedFibrationClassification.SymStab.J.rlp.llp (Gp.map m) := by
  intro E E' q hq
  rw [Gp_lift_iff]
  have hf : SSet.modelCategoryQuillen.J.rlp (ProjLevel.lev 0 q) :=
    ((StableAdams.SectionedFibrationClassification.SymStab.rlp_genJ_iff q).1 hq).1 0
  haveI : Fibration (ProjLevel.lev 0 q) := (SSet.modelCategoryQuillen.fibration_iff _).2 hf
  haveI : Cofibration m := (SSet.modelCategoryQuillen.cofibration_iff m).2 hm
  haveI : WeakEquivalence m := (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff m).2 hw
  infer_instance

end SM7

open StableAdams.ConnectiveComplexKTheory.SymStab in
/-- `F₀(m₊)` is a stable (trivial) cofibration. -/
lemma stable_Gp :
    letI := stableModelStructure
    ∀ {K L : SSet.{0}} (m : K ⟶ L), Mono m → cofibrations SymmetricSpectrum (Gp.map m) ∧
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m → trivialCofibrations SymmetricSpectrum (Gp.map m)) := by
  letI := stableModelStructure
  intro K L m hm
  have hTC : trivialCofibrations SymmetricSpectrum = StableAdams.SectionedFibrationClassification.SymStab.J.rlp.llp := llp_rlp_genJ_eq'.symm
  exact ⟨Gp_cof m hm, fun hw => hTC ▸ Gp_llp_genJ m hm hw⟩

open StableAdams.ConnectiveComplexKTheory.SymStab in
/-- `F₀(m₊)` is a central (trivial) cofibration. -/
lemma central_Gp (p : ℕ) :
    letI := centralModelStructure p
    ∀ {K L : SSet.{0}} (m : K ⟶ L), Mono m → cofibrations SymmetricSpectrum (Gp.map m) ∧
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m → trivialCofibrations SymmetricSpectrum (Gp.map m)) := by
  letI := centralModelStructure p
  intro K L m hm
  have hTC : trivialCofibrations SymmetricSpectrum = (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp.llp :=
    (llp_rlp_genJp_eq' p).symm
  refine ⟨Gp_cof m hm, fun hw => hTC ▸ ?_⟩
  intro E E' q hq
  exact Gp_llp_genJ m hm hw _ (MorphismProperty.antitone_rlp (StableAdams.SectionedFibrationClassification.SymStab.J_le_Jp' p) _ hq)

end StableAdams.SmashingLocalization
