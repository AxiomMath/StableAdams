module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.TensorAdjunction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.Monoidal
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial model data for symmetric spectra

For the actual enrichment `symSimplicial` and a model structure on symmetric spectra satisfying the smash
pushout-product axiom, with `F₀(m₊)` a (trivial) cofibration for (weak) monomorphisms `m`:

* `symSMD`: `StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.SimplicialModelData SymmetricSpectrum` with tensor `A ⊗ K = A ∧ F₀(K₊)` (`tensU`),
  cotensor `B^K = F_𝕊(F₀(K₊), B)`, the tensor adjunction `adjS`, the cotensor adjunction (closed adjunction and
  braiding), associativity `A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L` and unit `A ⊗ Δ[0] ≅ A` from the strong monoidal structure
  of `F₀ ∘ (-)₊`, and SM7 (`sm7_of_pp`);
* `stableSMD`, `centralSMD p`: the instances for `stableModelStructure` and `centralModelStructure p`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra Opposite Simplicial
  MonoidalCategory.Arrow BraidedCategory

attribute [-instance] CategoryTheory.catToReflQuiver

/- Instance-path alignment: the countable-colimit instances (pulled in by the stable-model imports) give a second
elaboration of `HasColimitsOfShape`/`HasFiniteColimits` for symmetric sequences, distinct from the one in the
`F₀ ⊣ ev₀` and enrichment modules; the latter is used throughout. -/
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

section GenCot

/-! ### The transported cotensor adjunction (generic) -/

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] (F : C ⥤ W) [F.LaxMonoidal]
  (e : ∀ v : C, (𝟙_ C ⟶ v) ≃ (𝟙_ W ⟶ F.obj v))
  (h : ∀ (v : C) (f : 𝟙_ C ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f)
  {L : W ⥤ C} (adj : L ⊣ F)

/-- `(K, B) ↦ [L K, B]`. -/
abbrev trCot (L : W ⥤ C) : Wᵒᵖ ⥤ C ⥤ C := L.op ⋙ internalHom

/-- `(A ⟶ [X, B]) ≃ (X ⊗ A ⟶ B)`. -/
def uncurryEquiv (X A B : C) : (A ⟶ (ihom X).obj B) ≃ (X ⊗ A ⟶ B) where
  toFun := uncurry
  invFun := curry
  left_inv := curry_uncurry
  right_inv := uncurry_curry

/-- Precomposition with the braiding. -/
def braidEquiv (X A B : C) : (X ⊗ A ⟶ B) ≃ (A ⊗ X ⟶ B) where
  toFun g := (β_ A X).hom ≫ g
  invFun g := (β_ A X).inv ≫ g
  left_inv g := by simp
  right_inv g := by simp

/-- **The transported cotensor adjunction** `(A ⟶ [L K, B]) ≃ (K ⟶ Map(A, B))`. -/
def trCotEquiv (A B : C) (K : W) :
    (A ⟶ ((trCot L).obj (op K)).obj B) ≃ (K ⟶ ((trHom F e h).obj (op A)).obj B) :=
  ((uncurryEquiv (L.obj K) A B).trans (braidEquiv (L.obj K) A B)).trans
    ((trAdj₂ F e h adj).homEquiv (X₁ := A) (X₂ := K) (X₃ := B))

lemma trCotEquiv_apply (A B : C) (K : W) (f : A ⟶ (ihom (L.obj K)).obj B) :
    trCotEquiv F e h adj A B K f = (trAdj₂ F e h adj).homEquiv ((β_ A (L.obj K)).hom ≫ uncurry f) := rfl

lemma trCotEquiv_naturality_K (A B : C) {K K' : W} (k : K' ⟶ K) (f : A ⟶ (ihom (L.obj K)).obj B) :
    trCotEquiv F e h adj A B K' (f ≫ ((trCot L).map k.op).app B) = k ≫ trCotEquiv F e h adj A B K f := by
  change (trAdj₂ F e h adj).homEquiv ((β_ A (L.obj K')).hom ≫ uncurry (f ≫ (pre (L.map k)).app B)) =
    k ≫ (trAdj₂ F e h adj).homEquiv ((β_ A (L.obj K)).hom ≫ uncurry f)
  rw [uncurry_pre_app, ← Category.assoc, ← braiding_naturality_right, Category.assoc]
  exact (trAdj₂ F e h adj).homEquiv_naturality_two (X₁ := A) k _

lemma trCotEquiv_naturality_B (A : C) {B B' : C} (K : W) (g : B ⟶ B') (f : A ⟶ (ihom (L.obj K)).obj B) :
    trCotEquiv F e h adj A B' K (f ≫ ((trCot L).obj (op K)).map g) =
      trCotEquiv F e h adj A B K f ≫ ((trHom F e h).obj (op A)).map g := by
  change (trAdj₂ F e h adj).homEquiv ((β_ A (L.obj K)).hom ≫ uncurry (f ≫ (ihom (L.obj K)).map g)) =
    (trAdj₂ F e h adj).homEquiv ((β_ A (L.obj K)).hom ≫ uncurry f) ≫ ((trHom F e h).obj (op A)).map g
  rw [uncurry_natural_right, ← Category.assoc]
  exact (trAdj₂ F e h adj).homEquiv_naturality_three (X₁ := A) g _

lemma trCotEquiv_naturality_A {A A' : C} (B : C) (K : W) (a : A' ⟶ A) (f : A ⟶ (ihom (L.obj K)).obj B) :
    trCotEquiv F e h adj A' B K (a ≫ f) =
      trCotEquiv F e h adj A B K f ≫ ((trHom F e h).map a.op).app B := by
  change (trAdj₂ F e h adj).homEquiv ((β_ A' (L.obj K)).hom ≫ uncurry (a ≫ f)) =
    (trAdj₂ F e h adj).homEquiv ((β_ A (L.obj K)).hom ≫ uncurry f) ≫ ((trHom F e h).map a.op).app B
  rw [uncurry_natural_left, ← Category.assoc, ← braiding_naturality_left, Category.assoc]
  exact (trAdj₂ F e h adj).homEquiv_naturality_one (X₂ := K) (X₃ := B) a _

lemma trCotEquiv_naturality_K' (A B : C) {K K' : W} (k : K' ⟶ K) (f : A ⟶ ((trCot L).obj (op K)).obj B) :
    trCotEquiv F e h adj A B K' (f ≫ ((trCot L).map k.op).app B) = k ≫ trCotEquiv F e h adj A B K f :=
  trCotEquiv_naturality_K F e h adj A B k f

lemma trCotEquiv_naturality_B' (A : C) {B B' : C} (K : W) (g : B ⟶ B') (f : A ⟶ ((trCot L).obj (op K)).obj B) :
    trCotEquiv F e h adj A B' K (f ≫ ((trCot L).obj (op K)).map g) =
      trCotEquiv F e h adj A B K f ≫ ((trHom F e h).obj (op A)).map g :=
  trCotEquiv_naturality_B F e h adj A K g f

lemma trCotEquiv_naturality_A' {A A' : C} (B : C) (K : W) (a : A' ⟶ A) (f : A ⟶ ((trCot L).obj (op K)).obj B) :
    trCotEquiv F e h adj A' B K (a ≫ f) =
      trCotEquiv F e h adj A B K f ≫ ((trHom F e h).map a.op).app B :=
  trCotEquiv_naturality_A F e h adj B K a f

end GenCot

attribute [local instance] symSimplicial

/-- **The cotensor** `(K, B) ↦ F_𝕊(F₀(K₊), B)`. -/
abbrev cotU : SSet.{0}ᵒᵖ ⥤ SymmetricSpectrum ⥤ SymmetricSpectrum := trCot Gp

/-- **The cotensor adjunction** `(A ⟶ B^K) ≃ (K ⟶ Map(A, B))`. -/
def cotEquiv (A B : SymmetricSpectrum) (K : SSet.{0}) :
    (A ⟶ (cotU.obj (op K)).obj B) ≃ (K ⟶ SimplicialCategory.sHom A B) :=
  trCotEquiv ev0U unitEquiv unitEquiv_eq adjGp A B K

/-- **Tensor associativity** `A ∧ F₀(K × L)₊ ≅ (A ∧ F₀K₊) ∧ F₀L₊`. -/
def tensAssoc (A : SymmetricSpectrum) (K L : SSet.{0}) :
    (tensU.obj A).obj (K ⊗ L) ≅ (tensU.obj ((tensU.obj A).obj K)).obj L :=
  whiskerLeftIso A (Functor.Monoidal.μIso Gp K L).symm ≪≫ (α_ A (Gp.obj K) (Gp.obj L)).symm

/-- **Tensor unit** `A ∧ F₀(Δ[0]₊) ≅ A`. -/
def tensUnit (A : SymmetricSpectrum) : (tensU.obj A).obj (𝟙_ SSet.{0}) ≅ A :=
  whiskerLeftIso A (Functor.Monoidal.εIso Gp).symm ≪≫ ρ_ A

lemma tensAssoc_naturality {A A' : SymmetricSpectrum} (a : A ⟶ A') (K L : SSet.{0}) :
    (tensU.map a).app (K ⊗ L) ≫ (tensAssoc A' K L).hom =
      (tensAssoc A K L).hom ≫ (tensU.map ((tensU.map a).app K)).app L := by
  change a ▷ _ ≫ (A' ◁ _ ≫ (α_ A' _ _).inv) = (A ◁ _ ≫ (α_ A _ _).inv) ≫ (a ▷ _) ▷ _
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, Category.assoc, associator_inv_naturality_left]

lemma tensUnit_naturality {A A' : SymmetricSpectrum} (a : A ⟶ A') :
    (tensU.map a).app (𝟙_ SSet.{0}) ≫ (tensUnit A').hom = (tensUnit A).hom ≫ a := by
  change a ▷ _ ≫ (A' ◁ _ ≫ (ρ_ A').hom) = (A ◁ _ ≫ (ρ_ A).hom) ≫ a
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, Category.assoc, rightUnitor_naturality]

/-- **Simplicial model data for symmetric spectra** with the actual enrichment, for any model structure satisfying
the smash pushout-product axiom in which `F₀(m₊)` is a (trivial) cofibration for (weak) monomorphisms `m`. -/
def symSMD [ModelCategory SymmetricSpectrum]
    (fC : FunctorialFactorizationData (cofibrations SymmetricSpectrum) (trivialFibrations SymmetricSpectrum))
    (fT : FunctorialFactorizationData (trivialCofibrations SymmetricSpectrum) (fibrations SymmetricSpectrum))
    (hpp : ∀ {A B K L : SymmetricSpectrum} (f : A ⟶ B) (g : K ⟶ L),
      cofibrations SymmetricSpectrum f → cofibrations SymmetricSpectrum g →
        cofibrations SymmetricSpectrum ((pushoutProduct.obj (Arrow.mk f)).obj (Arrow.mk g)).hom ∧
        (trivialCofibrations SymmetricSpectrum f ∨ trivialCofibrations SymmetricSpectrum g →
          trivialCofibrations SymmetricSpectrum ((pushoutProduct.obj (Arrow.mk f)).obj (Arrow.mk g)).hom))
    (hG : ∀ {K L : SSet.{0}} (m : K ⟶ L), Mono m → cofibrations SymmetricSpectrum (Gp.map m) ∧
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence m → trivialCofibrations SymmetricSpectrum (Gp.map m))) :
    StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.SimplicialModelData SymmetricSpectrum where
  factCof := fC
  factTrivCof := fT
  tensor := tensU
  cotensor := cotU
  tensorEquiv A B K := adjS.homEquiv (X₁ := A) (X₂ := K) (X₃ := B)
  tensorEquiv_naturality_K A B {K K'} k f := adjS.homEquiv_naturality_two (X₁ := A) k f
  tensorEquiv_naturality_B A {B B'} K g f := adjS.homEquiv_naturality_three (X₁ := A) g f
  tensorEquiv_naturality_A {A A'} B K a f := adjS.homEquiv_naturality_one (X₂ := K) (X₃ := B) a f
  cotensorEquiv := cotEquiv
  cotensorEquiv_naturality_K A B {K K'} k f := trCotEquiv_naturality_K' ev0U unitEquiv unitEquiv_eq adjGp A B k f
  cotensorEquiv_naturality_B A {B B'} K g f := trCotEquiv_naturality_B' ev0U unitEquiv unitEquiv_eq adjGp A K g f
  cotensorEquiv_naturality_A {A A'} B K a f := trCotEquiv_naturality_A' ev0U unitEquiv unitEquiv_eq adjGp B K a f
  tensorAssoc := tensAssoc
  tensorUnit := tensUnit
  tensorAssoc_naturality := tensAssoc_naturality
  tensorUnit_naturality := tensUnit_naturality
  sm7 i p _ _ sq := sm7_of_pp hpp hG i p sq

open StableAdams.ConnectiveComplexKTheory.SymStab in
/-- **The stable simplicial model data.** -/
def stableSMD : @StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.SimplicialModelData SymmetricSpectrum _ stableModelStructure _ :=
  @symSMD stableModelStructure
    ((functorialFactorizationData genI.rlp.llp genI.rlp).ofLE le_rfl rlp_genI_le_rlp_genJ_inf_WOmega)
    ((functorialFactorizationData StableAdams.SectionedFibrationClassification.SymStab.J.rlp.llp StableAdams.SectionedFibrationClassification.SymStab.J.rlp).ofLE
      llp_rlp_genJ_le_cof_inf_WOmega le_rfl)
    stable_pushoutProduct_axiom.1 stable_Gp

open StableAdams.ConnectiveComplexKTheory.SymStab in
/-- **The central (`p`-local) simplicial model data.** -/
def centralSMD (p : ℕ) : @StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.SimplicialModelData SymmetricSpectrum _ (centralModelStructure p) _ :=
  @symSMD (centralModelStructure p)
    ((functorialFactorizationData genI.rlp.llp genI.rlp).ofLE le_rfl (rlp_genI_le_rlp_genJp_inf_WJp p))
    ((functorialFactorizationData (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp.llp (StableAdams.SectionedFibrationClassification.SymStab.Jp p).rlp).ofLE
      (llp_rlp_genJp_le_cof_inf_WJp p) le_rfl)
    (central_pushoutProduct_axiom p).1 (central_Gp p)

end StableAdams.SmashingLocalization
