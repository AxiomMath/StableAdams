module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.SM7Bifunctor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping-space invariance for the injective level model

The underlying simplicial mapping objects `MapU(A, X) = U(Map(A, X))` (`MapG` followed by the
forgetful functor from based simplicial sets) are the right adjoint part of the parametrized
adjunction `(A, K) ↦ A ∧_𝕊 F_0 K₊ ⊣₂ MapU` (`plus ⊣ U` composed with `F_0 ⊣ ev_0`).  They satisfy
SM7 for the injective model (`mapU_sm7`), so the generic
`MapInv.isWeakEquivalence_map_left` applies; since every object is injectively cofibrant:

* `injLevel_map_invariance`: for injective-fibrant `Z`, `Map(-, Z)` sends every level weak
  equivalence to a Kan–Quillen weak equivalence.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp.Inj

noncomputable section

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp ProjLevel

/-- **`(-)₊ ⊣ U`.** -/
def plusAdj : plus ⊣ Under.forget (Δ[0] : SSet.{0}) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K X =>
        { toFun := fun f => coprod.inr ≫ f.right
          invFun := fun g => Under.homMk (coprod.desc X.hom g) (coprod.inl_desc _ _)
          left_inv := fun f => by
            apply Under.UnderMorphism.ext
            apply coprod.hom_ext
            · exact (coprod.inl_desc _ _).trans (Under.w f).symm
            · exact coprod.inr_desc _ _
          right_inv := fun g => coprod.inr_desc _ _ }
      homEquiv_naturality_left_symm := fun {K K' X} f g => by
        apply Under.UnderMorphism.ext
        change coprod.desc X.hom (f ≫ g) = coprod.map (𝟙 _) f ≫ coprod.desc X.hom g
        apply coprod.hom_ext
        · exact (coprod.inl_desc _ _).trans
            ((coprod.inl_map_assoc _ _ _).trans
              ((Category.id_comp _).trans (coprod.inl_desc _ _))).symm
        · exact (coprod.inr_desc _ _).trans
            ((coprod.inr_map_assoc _ _ _).trans
              (congrArg (f ≫ ·) (coprod.inr_desc _ _))).symm
      homEquiv_naturality_right := fun {K X X'} f g => by
        change coprod.inr ≫ (f ≫ g).right = (coprod.inr ≫ f.right) ≫ g.right
        exact (Category.assoc _ _ _).symm }

section compAdj

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} {D : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃] [Category.{v₄} D]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂} {L : D ⥤ C₂} {R : C₂ ⥤ D}

/-- Composing a parametrized adjunction with an ordinary adjunction in the middle variable
(generic support). -/
def compAdj₂ (adj₂ : F ⊣₂ G) (adj : L ⊣ R) :
    (F ⋙ (Functor.whiskeringLeft D C₂ C₃).obj L) ⊣₂
      (G ⋙ (Functor.whiskeringRight C₃ C₂ D).obj R) :=
  ParametrizedAdjunction.mk' (fun X₁ => adj.comp (adj₂.adj X₁))
    (fun {X₁ Y₁} f {X₂ X₃} g => by
      simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
      have h := adj₂.homEquiv_naturality_one f (X₂ := L.obj X₂) g
      rw [ParametrizedAdjunction.homEquiv_eq, ParametrizedAdjunction.homEquiv_eq] at h
      erw [h, Adjunction.homEquiv_naturality_right]
      rfl)

end compAdj

/-- The underlying simplicial mapping bifunctor `(A, X) ↦ U(Map(A, X))`. -/
abbrev MapU : SymmetricSpectrumᵒᵖ ⥤ SymmetricSpectrum ⥤ SSet.{0} :=
  MapG ⋙ (Functor.whiskeringRight _ _ _).obj (Under.forget _)

/-- The unbased simplicial tensor `(A, K) ↦ A ∧_𝕊 F_0 K₊`. -/
abbrev TU : SymmetricSpectrum ⥤ SSet.{0} ⥤ SymmetricSpectrum :=
  TK ⋙ (Functor.whiskeringLeft _ _ _).obj plus

/-- **`TU ⊣₂ MapU`.** -/
def mapUAdj₂ : TU ⊣₂ MapU := compAdj₂ mapAdj₂ plusAdj

lemma MapU_obj_obj (A X : SymmetricSpectrum) :
    (MapU.obj (op A)).obj X = ((MapG.obj (op A)).obj X).right := rfl

lemma MapU_map_app {E E' : SymmetricSpectrum} (w : E ⟶ E') (Z : SymmetricSpectrum) :
    (MapU.map w.op).app Z = ((MapG.map w.op).app Z).right := rfl

/-- The pushout-product square of `TU` read off from `ppSq i j₊`. -/
def ppU {A A' : SymmetricSpectrum} (i : A ⟶ A') {K L : SSet.{0}} (j : K ⟶ L) :
    TU.PushoutObjObj i j where
  pt := (ppSq i (plus.map j)).pt
  inl := (ppSq i (plus.map j)).inl
  inr := (ppSq i (plus.map j)).inr
  isPushout := (ppSq i (plus.map j)).isPushout
  ι := (ppSq i (plus.map j)).ι
  inl_ι := (ppSq i (plus.map j)).inl_ι
  inr_ι := (ppSq i (plus.map j)).inr_ι

lemma lift_mapU_iff {A A' X Y : SymmetricSpectrum} (i : A ⟶ A') {K L : SSet.{0}} (j : K ⟶ L)
    (p : X ⟶ Y) (sq : MapU.PullbackObjObj i p) :
    HasLiftingProperty (ppSq i (plus.map j)).ι p ↔ HasLiftingProperty j sq.π :=
  mapUAdj₂.hasLiftingProperty_iff (ppU i j) sq

/-- **SM7 for `MapU` in the injective model.** -/
theorem mapU_sm7 :
    letI := injLevelModel
    MapInv.SM7 MapU := by
  letI := injLevelModel
  intro A A' X Y i _ p _ sq
  have hi : levelMono i := (HomotopicalAlgebra.cofibration_iff i).1 ‹_›
  have hp : injFib p := (HomotopicalAlgebra.fibration_iff p).1 ‹_›
  refine ⟨fun _ _ h hh => ?_, fun hwi _ _ h hh => ?_, fun hwp _ _ h hh => ?_⟩
  · simp only [J, iSup_iff] at hh
    obtain ⟨m, ⟨a⟩⟩ := hh
    rw [← lift_mapU_iff i _ p sq]
    have hm := plus_right_mono_weak (SSet.horn.{0} (m + 1) a).ι
    have H := level_pp_mono_weak i hi _ hm.1
    exact hp _ ⟨fun n => (H n).1, fun n => (H n).2 (Or.inr (hm.2 (horn_mono_weak m a)))⟩
  · obtain ⟨m⟩ := hh
    rw [← lift_mapU_iff i _ p sq]
    have hm := plus_right_mono_weak (∂Δ[m]).ι
    have H := level_pp_mono_weak i hi _ hm.1
    have hwi' : levelW i := (weakEquivalence_iff i).1 hwi
    exact hp _ ⟨fun n => (H n).1, fun n => (H n).2 (Or.inl (hwi' n))⟩
  · obtain ⟨m⟩ := hh
    rw [← lift_mapU_iff i _ p sq]
    have hm := plus_right_mono_weak (∂Δ[m]).ι
    have H := level_pp_mono_weak i hi _ hm.1
    have hwp' : levelW p := (weakEquivalence_iff p).1 hwp
    exact (injTrivFib_iff p).1 ⟨hp, hwp'⟩ _ (fun n => (H n).1)

instance (A : SymmetricSpectrumᵒᵖ) : PreservesLimitsOfShape (Discrete PEmpty.{1}) (MapU.obj A) :=
  MapInv.preservesTerminal_obj_of_adj₂ mapUAdj₂ A

/-- **Mapping-space invariance**: for an injective-fibrant `Z` (`Z ⟶ *` lifts against all level
trivial monomorphisms), `Map(-, Z)` sends every level weak equivalence `w : E ⟶ E'` (arbitrary
sources) to a Kan–Quillen weak equivalence of underlying simplicial sets. -/
theorem injLevel_map_invariance (Z : SymmetricSpectrum) (hZ : injFib (terminal.from Z))
    {E E' : SymmetricSpectrum} (w : E ⟶ E') (hw : levelW w) :
    SSetW.IsWeakEquivalence ((MapG.map w.op).app Z).right := by
  letI := injLevelModel
  haveI : IsFibrant Z := by
    rw [isFibrant_iff, HomotopicalAlgebra.fibration_iff]
    exact hZ
  haveI := inj_isCofibrant E
  haveI := inj_isCofibrant E'
  haveI : WeakEquivalence w := (weakEquivalence_iff w).2 hw
  have := MapInv.isWeakEquivalence_map_left (Map := MapU) mapU_sm7 Z w
  rw [MapU_map_app] at this
  exact this

end

end StableAdams.SectionedFibrationClassification.SymSp.Inj
