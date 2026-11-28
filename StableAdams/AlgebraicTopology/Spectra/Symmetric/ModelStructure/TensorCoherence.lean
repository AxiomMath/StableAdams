module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialModel
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.Monoidal
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.DoctrinalAdjunction

@[expose] public section

/-!
# Coherence of the simplicial tensor of symmetric spectra

The tensor associativity and unit comparisons of `symSMD` are the ones induced by the tensor adjunction
(`StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.SimplicialModelData'`):

* generic (`trUnit_compat`, `trAssoc_compat`): for a monoidal closed `C`, the self-enrichment transported along a
  lax monoidal `F : C ⥤ W`, and a strong monoidal `L ⊣ F` whose unit and tensorator are compatible with those of
  `F` (the doctrinal-adjunction identities `hε`, `hμ`), the comparisons `A ⊗ L(𝟙) ≅ A` and
  `A ⊗ L(K ⊗ K') ≅ (A ⊗ L K) ⊗ L K'` correspond under the adjunction to the vertex of a map and to enriched
  composition with the coevaluation;
* concrete: these identities for `F₀((-)₊) ⊣ U ev₀` (`Gp_hε`, `Gp_hμ`), from `F₀ ⊣ ev₀`
  (`adj0_homEquiv_Φ_inv`, `adj0_homEquiv_freeZeroUnitIso`) and an elementwise computation for `(-)₊ ⊣ U`;
* `symUnit_compat`, `symAssoc_compat`: the unit and associativity laws for the actual tensor
  adjunction `adjS`, in the shape of the `SimplicialModelData'` fields.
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

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet StableAdams.SectionedFibrationClassification.SymSp

section GenClosed

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Currying a map out of `(A ⊗ X) ⊗ Y` is composition of the coevaluation with the curried map. -/
lemma curry_assoc_comp {A X Y B : C} (g : (A ⊗ X) ⊗ Y ⟶ B) :
    curry ((α_ A X Y).inv ≫ g) = (curry (𝟙 (A ⊗ X)) ⊗ₘ curry g) ≫ comp A (A ⊗ X) B := by
  rw [curry_eq_iff, uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    ← uncurry_eq, uncurry_curry, id_whiskerRight, Category.id_comp]
  dsimp only [Functor.id_obj]
  rw [← uncurry_eq, uncurry_curry]

end GenClosed

section GenCoh

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] (F : C ⥤ W) [F.LaxMonoidal]
  (e : ∀ v : C, (𝟙_ C ⟶ v) ≃ (𝟙_ W ⟶ F.obj v))
  (h : ∀ (v : C) (f : 𝟙_ C ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f)
  {L : W ⥤ C} [L.Monoidal] (adj : L ⊣ F)

lemma trAdjI_homEquiv_eq {A B : C} {K : W} (g : ((trTens L).obj A).obj K ⟶ B) :
    (trAdjI F adj).homEquiv g = adj.homEquiv _ _ (curry g) := by
  change ((adj.comp (internalHomAdjunction₂.adj A)).homEquiv K B) g = _
  rw [Adjunction.comp_homEquiv]
  rfl

/-- `A ⊗ L(𝟙) ≅ A`. -/
abbrev tensUnitG (A : C) : A ⊗ L.obj (𝟙_ W) ≅ A :=
  whiskerLeftIso A (Functor.Monoidal.εIso L).symm ≪≫ ρ_ A

/-- `A ⊗ L(K ⊗ K') ≅ (A ⊗ L K) ⊗ L K'`. -/
abbrev tensAssocG (A : C) (K K' : W) : A ⊗ L.obj (K ⊗ K') ≅ (A ⊗ L.obj K) ⊗ L.obj K' :=
  whiskerLeftIso A (Functor.Monoidal.μIso L K K').symm ≪≫ (α_ A (L.obj K) (L.obj K')).symm

open MonoidalClosed in
/-- **Generic unit law.** -/
theorem trUnit_compat
    (hε : ∀ (v : C) (x : 𝟙_ C ⟶ v), e v x = adj.homEquiv _ _ (Functor.OplaxMonoidal.η L ≫ x))
    (A B : C) (f : A ⟶ B) :
    (trAdj₂ F e h adj).homEquiv (X₂ := 𝟙_ W) ((tensUnitG (L := L) A).hom ≫ f) =
      @eHomEquiv W _ _ C _ (trEnr F e h) A B f := by
  refine ((trAdj₂_homEquiv F e h adj _).trans (trAdjI_homEquiv_eq F adj _)).trans
    (Eq.trans ?_ (transport_eHomEquiv (F := F) (C := C) e h f).symm)
  rw [hε]
  congr 1
  change curry ((A ◁ Functor.OplaxMonoidal.η L ≫ (ρ_ A).hom) ≫ f) = Functor.OplaxMonoidal.η L ≫ curry ((ρ_ A).hom ≫ f)
  rw [Category.assoc, curry_natural_left]

open MonoidalClosed in
/-- **Generic associativity law.** -/
theorem trAssoc_compat
    (hP : ∀ K K' : W, adj.homEquiv _ _ (Functor.OplaxMonoidal.δ L K K') =
      (adj.unit.app K ⊗ₘ adj.unit.app K') ≫ Functor.LaxMonoidal.μ F _ _)
    (A B : C) (K K' : W) (g : ((trTens L).obj (((trTens L).obj A).obj K)).obj K' ⟶ B) :
    (trAdj₂ F e h adj).homEquiv (X₂ := K ⊗ K') ((tensAssocG (L := L) A K K').hom ≫ g) =
      (K ◁ (trAdj₂ F e h adj).homEquiv (X₁ := ((trTens L).obj A).obj K) (X₂ := K') g) ≫
        ((trAdj₂ F e h adj).homEquiv (X₁ := A) (X₂ := K) (𝟙 (((trTens L).obj A).obj K)) ▷ _) ≫
          @eComp W _ _ C (trEnr F e h).toEnrichedCategory A (((trTens L).obj A).obj K) B := by
  have hμ : ∀ {K K' : W} {X Y : C} (x : L.obj K ⟶ X) (y : L.obj K' ⟶ Y),
      (adj.homEquiv _ _ x ⊗ₘ adj.homEquiv _ _ y) ≫ Functor.LaxMonoidal.μ F X Y =
        adj.homEquiv _ _ (Functor.OplaxMonoidal.δ L K K' ≫ (x ⊗ₘ y)) := fun x y => doctrinal_hμ adj hP x y
  have key : adj.homEquiv _ _ (curry ((A ◁ Functor.OplaxMonoidal.δ L K K' ≫ (α_ A (L.obj K) (L.obj K')).inv) ≫ g)) =
      (adj.homEquiv _ _ (curry (𝟙 (A ⊗ L.obj K))) ⊗ₘ adj.homEquiv _ _ (curry g)) ≫
        Functor.LaxMonoidal.μ F _ _ ≫ F.map (comp A (A ⊗ L.obj K) B) := by
    rw [reassoc_of% hμ, ← Adjunction.homEquiv_naturality_right, Category.assoc]
    congr 1
    rw [Category.assoc, curry_natural_left, curry_assoc_comp]
  rw [trAdj₂_homEquiv, trAdj₂_homEquiv, trAdj₂_homEquiv, trAdjI_homEquiv_eq, trAdjI_homEquiv_eq,
    trAdjI_homEquiv_eq]
  refine key.trans ?_
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  rfl

end GenCoh

/-! ### The doctrinal identities for `F₀((-)₊) ⊣ U ev₀` -/

lemma plusAdj_homEquiv {K : SSet.{0}} {P : PointedSSet.{0}} (u : plus.obj K ⟶ P) :
    Inj.plusAdj.homEquiv _ _ u = inrP K ≫ u.right := by
  simp [Inj.plusAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

lemma forget_μ (P Q : PointedSSet.{0}) :
    Functor.LaxMonoidal.μ (Under.forget (Δ[0] : SSet.{0})) P Q = smashProj P Q := rfl

@[reassoc]
lemma plusIso_inr (K : SSet.{0}) :
    inrP K ≫ (plusIso.hom.app K).right = (optSome K : K ⟶ (plusO.obj K).right) :=
  coprod.inr_desc _ _

lemma plus_η_right : inrP (𝟙_ SSet.{0}) ≫ (Functor.OplaxMonoidal.η plus).right = ptEps := by
  rw [Functor.Monoidal.transport_η, Iso.symm_inv, Under.comp_right, plusIso_inr_assoc]
  ext n z
  rfl

lemma plus_hε : Inj.plusAdj.homEquiv _ _ (Functor.OplaxMonoidal.η plus) = Functor.LaxMonoidal.ε (Under.forget _) :=
  (plusAdj_homEquiv _).trans plus_η_right

lemma Gp_hε₀ : adjGp.homEquiv _ _ (Functor.OplaxMonoidal.η Gp) = Functor.LaxMonoidal.ε ev0U :=
  doctrinal_hε_comp Inj.plusAdj adj0 plus_hε F0_hε

lemma Gp_hε (v : SymmetricSpectrum) (x : 𝟙_ SymmetricSpectrum ⟶ v) :
    unitEquiv v x = adjGp.homEquiv _ _ (Functor.OplaxMonoidal.η Gp ≫ x) := by
  rw [unitEquiv_eq, ← Gp_hε₀, Adjunction.homEquiv_naturality_right]

lemma plus_hμ {K K' : SSet.{0}} {P Q : PointedSSet.{0}} (u : plus.obj K ⟶ P) (v : plus.obj K' ⟶ Q) :
    (Inj.plusAdj.homEquiv _ _ u ⊗ₘ Inj.plusAdj.homEquiv _ _ v) ≫ Functor.LaxMonoidal.μ (Under.forget _) P Q =
      Inj.plusAdj.homEquiv _ _ (Functor.OplaxMonoidal.δ plus K K' ≫ (u ⊗ₘ v)) := by
  rw [plusAdj_homEquiv, plusAdj_homEquiv, plusAdj_homEquiv, Functor.Monoidal.transport_δ, forget_μ,
    Iso.symm_inv, Iso.symm_hom]
  simp only [Under.comp_right, Category.assoc]
  rw [plusIso_inr_assoc]
  ext n ⟨k, k'⟩
  exact rfl

lemma Gp_hμ {K K' : SSet.{0}} {X Y : SymmetricSpectrum} (x : (plus ⋙ freeSpectrum 0).obj K ⟶ X)
    (y : (plus ⋙ freeSpectrum 0).obj K' ⟶ Y) :
    ((Inj.plusAdj.comp adj0).homEquiv _ _ x ⊗ₘ (Inj.plusAdj.comp adj0).homEquiv _ _ y) ≫
        Functor.LaxMonoidal.μ ev0U X Y =
      (Inj.plusAdj.comp adj0).homEquiv _ _ (Functor.OplaxMonoidal.δ (plus ⋙ freeSpectrum 0) K K' ≫ (x ⊗ₘ y)) :=
  doctrinal_hμ_comp Inj.plusAdj adj0 plus_hμ F0_hμ x y

lemma Gp_hP (K K' : SSet.{0}) : adjGp.homEquiv _ _ (Functor.OplaxMonoidal.δ Gp K K') =
    (adjGp.unit.app K ⊗ₘ adjGp.unit.app K') ≫ Functor.LaxMonoidal.μ ev0U _ _ := by
  have h := Gp_hμ (𝟙 ((plus ⋙ freeSpectrum 0).obj K)) (𝟙 ((plus ⋙ freeSpectrum 0).obj K'))
  simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id,
    MonoidalCategory.id_tensorHom_id] at h
  exact h.symm

/-! ### The unit and associativity laws for `adjS` -/

attribute [local instance] symSimplicial

lemma tensUnit_eq (A : SymmetricSpectrum) : tensUnit A = tensUnitG (L := Gp) A := rfl

lemma tensAssoc_eq (A : SymmetricSpectrum) (K L : SSet.{0}) : tensAssoc A K L = tensAssocG (L := Gp) A K L := rfl

lemma eHomEquiv_sym {A B : SymmetricSpectrum} (f : A ⟶ B) :
    eHomEquiv SSet.{0} f = @eHomEquiv SSet _ _ SymmetricSpectrum _ (trEnr ev0U unitEquiv unitEquiv_eq) A B f := by
  with_reducible_and_instances rfl

lemma eComp_sym (A B C : SymmetricSpectrum) :
    eComp SSet.{0} A B C = @eComp SSet _ _ SymmetricSpectrum (trEnr ev0U unitEquiv unitEquiv_eq).toEnrichedCategory A B C :=
  rfl

lemma symUnit_compat₀ (A B : SymmetricSpectrum) (f : A ⟶ B) :
    (trAdj₂ ev0U unitEquiv unitEquiv_eq adjGp).homEquiv (X₂ := 𝟙_ SSet.{0}) ((tensUnitG (L := Gp) A).hom ≫ f) =
      @eHomEquiv SSet _ _ SymmetricSpectrum _ (trEnr ev0U unitEquiv unitEquiv_eq) A B f :=
  trUnit_compat ev0U unitEquiv unitEquiv_eq adjGp Gp_hε A B f

/-- **Unit law for the actual tensor adjunction.** -/
lemma symUnit_compat (A B : SymmetricSpectrum) (f : A ⟶ B) :
    adjS.homEquiv (X₂ := 𝟙_ SSet.{0}) ((tensUnit A).hom ≫ f) = eHomEquiv SSet.{0} f := by
  rw [eHomEquiv_sym, tensUnit_eq]
  exact symUnit_compat₀ A B f

lemma adjS_eq : adjS = trAdj₂ ev0U unitEquiv unitEquiv_eq adjGp := rfl

/-- **Associativity law for the actual tensor adjunction**, in the shape of the `SimplicialModelData'` field. -/
lemma symAssoc_compat (A B : SymmetricSpectrum) (K L : SSet.{0})
    (g : (tensU.obj ((tensU.obj A).obj K)).obj L ⟶ B) :
    adjS.homEquiv (X₂ := K ⊗ L) ((tensAssoc A K L).hom ≫ g) =
      (K ◁ adjS.homEquiv (X₁ := (tensU.obj A).obj K) (X₂ := L) g) ≫
        (adjS.homEquiv (X₁ := A) (X₂ := K) (𝟙 ((tensU.obj A).obj K)) ▷ _) ≫
          eComp SSet.{0} A ((tensU.obj A).obj K) B := by
  rw [eComp_sym, tensAssoc_eq, adjS_eq]
  have h := trAssoc_compat ev0U unitEquiv unitEquiv_eq adjGp Gp_hP A B K L g
  rw [h]

end StableAdams.SmashingLocalization
