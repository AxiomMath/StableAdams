module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.EnrichedAdjunctionNaturality
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict model of sequential spectra is simplicial

For the strict model `StrictSequentialSpectrumModel.StrictModel.strictModel`
with its specified enrichment `Spectrum.mapSSet`, tensor `Spectrum.tensor` (`(E ⊗ K)ₙ = Eₙ ∧ K₊`) and
cotensor `Spectrum.cotensor` (`(F^K)ₙ = M(K₊, Fₙ)`):

* `tensorBif`, `cotensorBif`: the tensor and cotensor as bifunctors; `mapSSetBifunctor` is the
  enrichment;
* `tensorMapAdj : tensorBif ⊣₂ mapSSetBifunctor` (from `Spectrum.homEquiv`) and
  `tensorCotensorAdj : tensorBif.flip ⊣₂ cotensorBif` (from `Spectrum.cotensorTensorEquiv`);
* `cotensorPow_level`: the cotensor pullback-power of a monomorphism `j` and a level fibration
  `p` is, in each level, the pointed pullback-power `PointedSimplicialSetModel.PointedModel.ppow j₊ pₙ`; hence it is
  a level fibration, a level trivial fibration if `j` or `p` is weak;
* `pushoutProduct`: for a strict cofibration `i` and a monomorphism `j`, `i □ j` is a strict
  cofibration, strict and level weak if `i` or `j` is weak.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial

open PtSSet Spectrum PointedSimplicialSetModel.PointedModel RelativeCategoryHammocks.SpEnr

/-! ### Bifunctors -/

lemma tensorMapLeft_tensorMapRight {E E' : Spectrum.{u}} (f : E ⟶ E') {K K' : SSet.{u}}
    (g : K ⟶ K') :
    tensorMapRight E g ≫ tensorMapLeft f K' = tensorMapLeft f K ≫ tensorMapRight E' g :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

/-- The tensor `E ⊗ K` as a bifunctor `Spectrum ⥤ SSet ⥤ Spectrum`. -/
@[simps]
def tensorBif : Spectrum.{u} ⥤ SSet.{u} ⥤ Spectrum.{u} where
  obj E := tensorRight E
  map f :=
    { app := fun K => tensorMapLeft f K
      naturality := fun _ _ g => tensorMapLeft_tensorMapRight f g }
  map_id E := NatTrans.ext <| funext fun K => (tensorLeft K).map_id E
  map_comp f g := NatTrans.ext <| funext fun K => (tensorLeft K).map_comp f g

lemma cotensorMapRight_cotensorMap {F F' : Spectrum.{u}} (h : F ⟶ F') {K K' : SSet.{u}}
    (k : K' ⟶ K) :
    cotensorMapRight h K ≫ cotensorMap F' k = cotensorMap F k ≫ cotensorMapRight h K' := by
  apply cotensorTensorEquiv.injective
  have e1 : cotensorTensorEquiv (cotensorMapRight h K) =
      cotensorTensorEquiv (𝟙 (cotensor F K)) ≫ h := by
    rw [cotensorMapRight, Equiv.apply_symm_apply]
  have e2 : cotensorTensorEquiv (cotensorMap F k) =
      tensorMapRight _ k ≫ cotensorTensorEquiv (𝟙 (cotensor F K)) := by
    rw [← cotensorTensorEquiv_naturality, Category.id_comp]
  rw [cotensorTensorEquiv_naturality, cotensorTensorEquiv_naturality_right, e1, e2,
    Category.assoc]

/-- The cotensor `F^K` as a bifunctor `SSetᵒᵖ ⥤ Spectrum ⥤ Spectrum`. -/
@[simps]
def cotensorBif : SSet.{u}ᵒᵖ ⥤ Spectrum.{u} ⥤ Spectrum.{u} where
  obj K :=
    { obj := fun F => cotensor F K.unop
      map := fun h => cotensorMapRight h K.unop
      map_id := fun _ => cotensorMapRight_id _
      map_comp := fun h h' => cotensorMapRight_comp h h' _ }
  map k :=
    { app := fun F => cotensorMap F k.unop
      naturality := fun _ _ h => cotensorMapRight_cotensorMap h k.unop }
  map_id K := NatTrans.ext <| funext fun F => cotensorMap_id F K.unop
  map_comp k k' := NatTrans.ext <| funext fun F => cotensorMap_comp F k.unop k'.unop

/-! ### The two parametrized adjunctions -/

lemma cotensorTensorEquiv_symm_comp {E F F' : Spectrum.{u}} {K : SSet.{u}}
    (f : tensor E K ⟶ F) (h : F ⟶ F') :
    cotensorTensorEquiv.symm (f ≫ h) = cotensorTensorEquiv.symm f ≫ cotensorMapRight h K := by
  rw [Equiv.symm_apply_eq, cotensorTensorEquiv_naturality_right, Equiv.apply_symm_apply]

lemma cotensorTensorEquiv_symm_tensorMapRight {E F : Spectrum.{u}} {K K' : SSet.{u}}
    (k : K ⟶ K') (g : tensor E K' ⟶ F) :
    cotensorTensorEquiv.symm (tensorMapRight E k ≫ g) =
      cotensorTensorEquiv.symm g ≫ cotensorMap F k := by
  rw [Equiv.symm_apply_eq, cotensorTensorEquiv_naturality, Equiv.apply_symm_apply]

/-- `E ⊗ - ⊣ Map(E, -)`. -/
noncomputable def tensorMapAdj₁ (E : Spectrum.{u}) : tensorRight E ⊣ mapSSetFunctorRight E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => homEquiv
      homEquiv_naturality_left_symm := fun {K' K F} h g => by
        exact homEquiv_symm_naturality h g
      homEquiv_naturality_right := fun f h => homEquiv_naturality_right f h }

/-- **The tensor/enrichment parametrized adjunction** `Hom(E ⊗ K, F) ≃ Hom(K, Map(E, F))`. -/
noncomputable def tensorMapAdj : tensorBif.{u} ⊣₂ mapSSetBifunctor.{u} :=
  ParametrizedAdjunction.mk' tensorMapAdj₁ (fun {_ _} e {_ _} g => homEquiv_naturality_spectrum e g)

/-- `- ⊗ K ⊣ (-)^K`. -/
noncomputable def tensorCotensorAdj₁ (K : SSet.{u}) :
    tensorBif.flip.obj K ⊣ cotensorBif.obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => cotensorTensorEquiv.symm
      homEquiv_naturality_left_symm := fun {_ _ _} e g =>
        cotensorTensorEquiv_naturality_left (K := K) e g
      homEquiv_naturality_right := fun {_ _ _} f h => cotensorTensorEquiv_symm_comp f h }

/-- **The tensor/cotensor parametrized adjunction** `Hom(E ⊗ K, F) ≃ Hom(E, F^K)`. -/
noncomputable def tensorCotensorAdj : tensorBif.{u}.flip ⊣₂ cotensorBif.{u} :=
  ParametrizedAdjunction.mk' tensorCotensorAdj₁ (fun {_ _} k {_ _} g => by
    simp only [tensorCotensorAdj₁, Adjunction.mkOfHomEquiv_homEquiv]
    exact cotensorTensorEquiv_symm_tensorMapRight k g)

/-! ### The cotensor pullback-power, levelwise -/

lemma cotensorMapRight_f {F F' : Spectrum.{u}} (h : F ⟶ F') (K : SSet.{u}) (n : ℕ) :
    (cotensorMapRight h K).f n = mapObjMap (A := plus.obj K) (h.f n) := by
  have e : ∀ {A B X X' : PtSSet.{u}} (f : smash A B ⟶ X) (g : X ⟶ X'),
      curryEquivLeft (f ≫ g) = curryEquivLeft f ≫ mapObjMap g := fun f g => by
    change curryEquiv ((braidHom _ _ ≫ f) ≫ g) = curryEquiv (braidHom _ _ ≫ f) ≫ mapObjMap g
    rw [Category.assoc]; rfl
  change curryEquivLeft (curryEquivLeft.symm (𝟙 _) ≫ h.f n) = _
  rw [e, Equiv.apply_symm_apply, Category.id_comp]

lemma cotensorMap_f (F : Spectrum.{u}) {K K' : SSet.{u}} (k : K' ⟶ K) (n : ℕ) :
    (cotensorMap F k).f n = mapPre (plus.map k) (F.E n) := rfl

/-- **Levelwise, the cotensor pullback-power is the pointed pullback-power** `ppow j₊ pₙ`:
level `n` of the pullback object is identified with `M(K₊, Xₙ) ×_{M(K₊, Yₙ)} M(L₊, Yₙ)` so that
level `n` of `π` becomes `ppow (plus.map j) (p.f n)`. -/
theorem cotensorPow_level {K L : SSet.{u}} (j : K ⟶ L) {X Y : Spectrum.{u}} (p : X ⟶ Y)
    (sq : cotensorBif.PullbackObjObj j p) (n : ℕ) :
    ∃ e : sq.pt.E n ≅ ppowTgt (plus.map j) (p.f n),
      sq.π.f n ≫ e.hom = ppow (plus.map j) (p.f n) := by
  have h : IsPullback (sq.fst.f n) (sq.snd.f n) ((cotensorMapRight p K).f n)
      ((cotensorMap Y j).f n) := sq.isPullback.map (level n)
  rw [cotensorMapRight_f] at h
  refine ⟨h.isoPullback, ?_⟩
  apply pullback.hom_ext
  · erw [Category.assoc, IsPullback.isoPullback_hom_fst, ppow_fst, ← comp_f, sq.π_fst]
    rfl
  · erw [Category.assoc, IsPullback.isoPullback_hom_snd, ppow_snd, ← comp_f, sq.π_snd]
    exact cotensorMapRight_f p L n

attribute [local instance] KanQuillen.modelCategory

lemma rlp_comp_iso {S : MorphismProperty SSet.{u}} {A B C : SSet.{u}} (f : A ⟶ B) (e : B ⟶ C)
    [IsIso e] (hf : S.rlp f) : S.rlp (f ≫ e) :=
  have := rlp_respectsIso S
  RespectsIso.postcomp _ e f hf

/-- **The cotensor pullback-power of a monomorphism `j` and a level fibration `p` is a level
fibration, and in each level a trivial fibration if `j` or `p` is weak.** -/
theorem cotensorPow {K L : SSet.{u}} (j : K ⟶ L) [Mono j] {X Y : Spectrum.{u}} (p : X ⟶ Y)
    (hp : IsLevelFibration p) (sq : cotensorBif.PullbackObjObj j p) :
    IsLevelFibration sq.π ∧
      (SSetW.IsWeakEquivalence j ∨ IsLevelWeakEquivalence p →
        ∀ n, SSet.modelCategoryQuillen.I.rlp (toSSet.map (sq.π.f n))) := by
  have key : ∀ n (S : MorphismProperty SSet.{u}),
      S.rlp (toSSet.map (ppow (plus.map j) (p.f n))) → S.rlp (toSSet.map (sq.π.f n)) :=
    fun n S hS => by
      obtain ⟨e, he⟩ := cotensorPow_level j p sq n
      have h1 : S.rlp (toSSet.map (sq.π.f n ≫ e.hom)) := by rw [he]; exact hS
      have h2 : toSSet.map (sq.π.f n) = toSSet.map (sq.π.f n ≫ e.hom) ≫ toSSet.map e.inv := by
        rw [← toSSet.map_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
      rw [h2]
      exact rlp_comp_iso _ _ h1
  refine ⟨fun n => key n _ (ppow_rlp _ _ (mono_plus_map j) (hp n)).1, fun hw n => ?_⟩
  refine key n _ ((ppow_rlp _ _ (mono_plus_map j) (hp n)).2 ?_)
  rcases hw with hw | hw
  · exact Or.inl (weak_plus_map j hw)
  · exact Or.inr (hw n)

/-! ### The simplicial model axioms -/

section Model

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations

lemma levelTrivFib_of_rlp_I {X Y : Spectrum.{u}} (f : X ⟶ Y)
    (h : ∀ n, SSet.modelCategoryQuillen.I.rlp (toSSet.map (f.f n))) :
    IsLevelFibration f ∧ IsLevelWeakEquivalence f := by
  have h' := fun n => KanQuillen.rlp_I_le_trivialFibrations _ (h n)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨h1, -⟩ := (mem_trivialFibrations_iff _).1 (h' n)
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 h1
  · obtain ⟨-, h2⟩ := (mem_trivialFibrations_iff _).1 (h' n)
    exact (KanQuillen.weakEquivalence_iff _).1 h2

/-- **The pushout-product axiom for the strict model.** For a strict cofibration `i : E ⟶ F` and
a monomorphism `j : K ⟶ L` of simplicial sets, the pushout product
`i □ j : (F ⊗ K) ⊔_{E ⊗ K} (E ⊗ L) ⟶ F ⊗ L` (for any choice `sq` of the pushout) is a strict
cofibration, and it is moreover level weak if `i` is level weak or `j` is weak. -/
theorem pushoutProduct {E F : Spectrum.{u}} (i : E ⟶ F) (hi : IsStrictCofibration i)
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (sq : tensorBif.PushoutObjObj i j) :
    IsStrictCofibration sq.ι ∧
      (IsLevelWeakEquivalence i ∨ SSetW.IsWeakEquivalence j → IsLevelWeakEquivalence sq.ι) := by
  have lift : ∀ {X Y : Spectrum.{u}} (p : X ⟶ Y), HasLiftingProperty sq.ι p ↔
      HasLiftingProperty i (Functor.PullbackObjObj.ofHasPullback cotensorBif j p).π :=
    fun p => by
      rw [← Functor.PushoutObjObj.flip_ι sq]
      exact tensorCotensorAdj.hasLiftingProperty_iff sq.flip _
  constructor
  · have : cofibrations Spectrum.{u} sq.ι := by
      rw [← llp_eq_of_wfs (cofibrations Spectrum.{u}) (trivialFibrations Spectrum.{u})]
      intro X Y p hp
      rw [lift]
      obtain ⟨-, h2⟩ := cotensorPow j p hp.1 (Functor.PullbackObjObj.ofHasPullback cotensorBif j p)
      exact StrictSequentialSpectrumModel.StrictModel.lift_cof_trivFib i _ hi (levelTrivFib_of_rlp_I _ (h2 (Or.inr hp.2)))
    exact this
  · intro hw
    have : trivialCofibrations Spectrum.{u} sq.ι := by
      rw [← llp_eq_of_wfs (trivialCofibrations Spectrum.{u}) (fibrations Spectrum.{u})]
      intro X Y p hp
      rw [lift]
      obtain ⟨h1, h2⟩ := cotensorPow j p hp (Functor.PullbackObjObj.ofHasPullback cotensorBif j p)
      rcases hw with hw | hw
      · exact StrictSequentialSpectrumModel.StrictModel.lift_trivCof_fib i _ ⟨hi, hw⟩ h1
      · exact StrictSequentialSpectrumModel.StrictModel.lift_cof_trivFib i _ hi (levelTrivFib_of_rlp_I _ (h2 (Or.inl hw)))
    exact this.2

end Model

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial
