module

public import StableAdams.AlgebraicTopology.SingularHomology.ULift
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe bridge for rational homology

For a map `f : K ⟶ L` of universe-zero simplicial sets, `ULift f` is an isomorphism on homology with
coefficients `ULift ℚ` (in `ModuleCat.{1} (ULift ℚ)`, the coefficients of a rational homology
equivalence in universe one) in degree `n` iff `f` is one with coefficients `ℚ` (`isIso_ulift_ratHom_iff`).
Both chain complexes are compared, naturally, after forgetting to `AddCommGrpCat.{1}`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- Universe-one rational coefficients `ULift ℚ`. -/
abbrev ratCoeff1 : ModuleCat.{1} (ULift.{1} ℚ) := ModuleCat.of (ULift.{1} ℚ) (ULift.{1} ℚ)

/-- `ModuleCat.{0} ℚ ⥤ AddCommGrpCat.{1}`. -/
abbrev Ψ0 : ModuleCat.{0} ℚ ⥤ AddCommGrpCat.{1} := forget₂ _ _ ⋙ AddCommGrpCat.uliftFunctor.{1, 0}

/-- `ModuleCat.{1} (ULift ℚ) ⥤ AddCommGrpCat.{1}`. -/
abbrev Ψ1 : ModuleCat.{1} (ULift.{1} ℚ) ⥤ AddCommGrpCat.{1} := forget₂ _ _

instance preservesHomology_Ψ0 : Ψ0.PreservesHomology := by
  have : (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).PreservesHomology := inferInstance
  have h1 := ((Functor.exact_tfae (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0})).out 3 4 (a := _)
    (b := PreservesFiniteLimits (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) ∧
      PreservesFiniteColimits (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}))).1 this
  have h2 : PreservesFiniteLimits AddCommGrpCat.uliftFunctor.{1, 0} ∧
      PreservesFiniteColimits AddCommGrpCat.uliftFunctor.{1, 0} := ⟨inferInstance, inferInstance⟩
  have := h1.1; have := h1.2; have := h2.1; have := h2.2
  exact ((Functor.exact_tfae Ψ0).out 3 4 (a := _)
    (b := PreservesFiniteLimits Ψ0 ∧ PreservesFiniteColimits Ψ0)).2 ⟨inferInstance, inferInstance⟩

instance reflectsIsomorphisms_Ψ0 : Ψ0.ReflectsIsomorphisms := by
  have : AddCommGrpCat.uliftFunctor.{1, 0}.ReflectsIsomorphisms := inferInstance
  infer_instance

/-- **The chain complex of `ULift K` is that of `K`, naturally in `K`.** -/
def chainUliftNat (C : Type*) [Category C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{1} C] (M : C) :
    SSet.uliftFunctor.{1, 0} ⋙ (SSet.chainComplexFunctor.{1} C).obj M ≅ (SSet.chainComplexFunctor.{0} C).obj M :=
  NatIso.ofComponents (fun K => chainUliftIso C M K) fun {K L} f => by
    change (AlgebraicTopology.alternatingFaceMapComplex C).map _ ≫ (AlgebraicTopology.alternatingFaceMapComplex C).map _ =
      (AlgebraicTopology.alternatingFaceMapComplex C).map _ ≫ (AlgebraicTopology.alternatingFaceMapComplex C).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext m : 2
    exact (sigmaUliftIso C M).hom.naturality (f.app m)

/-- `Ψ1 (ULift ℚ) ≅ Ψ0 ℚ`. -/
def ratCoeffIso01 : Ψ1.obj ratCoeff1 ≅ Ψ0.obj ratCoeff :=
  (AddEquiv.refl (ULift.{1} ℚ)).toAddCommGrpIso

/-- The comparison of the two forgotten chain-complex functors. -/
def ratChainIso : (SSet.uliftFunctor.{1, 0} ⋙ (SSet.chainComplexFunctor.{1} _).obj ratCoeff1) ⋙
      Ψ1.mapHomologicalComplex (ComplexShape.down ℕ) ≅
    (SSet.chainComplexFunctor.{0} _).obj ratCoeff ⋙ Ψ0.mapHomologicalComplex (ComplexShape.down ℕ) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (SSet.chainComplexFunctorObjCompMapIso Ψ1 ratCoeff1) ≪≫
    chainUliftNat AddCommGrpCat.{1} (Ψ1.obj ratCoeff1) ≪≫
    ((SSet.chainComplexFunctor.{0} AddCommGrpCat.{1}).mapIso ratCoeffIso01) ≪≫
    (SSet.chainComplexFunctorObjCompMapIso Ψ0 ratCoeff).symm

/-- **The rational universe bridge.** -/
theorem isIso_ulift_ratHom_iff {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) :
    IsIso (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map f) ratCoeff1 n) ↔
      IsIso (SSet.homologyMap f ratCoeff n) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap, ← quasiIsoAt_iff_isIso_homologyMap,
    ← HomologicalComplex.quasiIsoAt_map_iff_of_preservesHomology _ Ψ1,
    ← HomologicalComplex.quasiIsoAt_map_iff_of_preservesHomology _ Ψ0]
  rw [quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff_isIso_homologyMap]
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((HomologicalComplex.homologyFunctor _ _ n).mapArrow.mapIso (Arrow.isoOfNatIso ratChainIso (Arrow.mk f)))

private abbrev homologyPreservation (C D : Type*) [Category C] [Category D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (X : ChainComplex C ℕ) (n : ℕ) :
    F.obj (X.homology n) ≅ ((F.mapHomologicalComplex _).obj X).homology n :=
  (X.sc n).mapHomologyIso F |>.symm

private theorem homologyPreservation_natural (C D : Type*) [Category C] [Category D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {X Y : ChainComplex C ℕ} (f : X ⟶ Y) (n : ℕ) :
    F.map (HomologicalComplex.homologyMap f n) ≫ (homologyPreservation C D F Y n).hom =
      (homologyPreservation C D F X n).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map f) n :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor C _ n).map f) F

/-- The rational universe comparison on homology, through the actual chain-complex comparison. -/
def ratHomUliftIso (K : SSet.{0}) (n : ℕ) :
    Ψ1.obj ((SSet.uliftFunctor.{1, 0}.obj K).homology ratCoeff1 n) ≅
      Ψ0.obj (K.homology ratCoeff n) :=
  homologyPreservation _ _ Ψ1 _ n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (ratChainIso.app K) ≪≫
      (homologyPreservation _ _ Ψ0 _ n).symm

theorem ratHomUliftIso_natural {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) :
    Ψ1.map (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map f) ratCoeff1 n) ≫
      (ratHomUliftIso L n).hom =
    (ratHomUliftIso K n).hom ≫ Ψ0.map (SSet.homologyMap f ratCoeff n) := by
  let F := HomologicalComplex.homologyFunctor AddCommGrpCat.{1} (ComplexShape.down ℕ) n
  let f₀ := SSet.chainComplexMap f ratCoeff
  let f₁ := SSet.chainComplexMap (SSet.uliftFunctor.{1, 0}.map f) ratCoeff1
  let e₀ (X : SSet.{0}) := homologyPreservation _ _ Ψ0 (X.chainComplex ratCoeff) n
  let e₁ (X : SSet.{0}) := homologyPreservation _ _ Ψ1
    ((SSet.uliftFunctor.{1, 0}.obj X).chainComplex ratCoeff1) n
  let low := F.map ((Ψ0.mapHomologicalComplex _).map f₀)
  let high := F.map ((Ψ1.mapHomologicalComplex _).map f₁)
  let j (X : SSet.{0}) := F.map (ratChainIso.hom.app X)
  have middle : high ≫ j L = j K ≫ low := by
    have eq := ratChainIso.hom.naturality f
    change (Ψ1.mapHomologicalComplex _).map f₁ ≫ ratChainIso.hom.app L =
      ratChainIso.hom.app K ≫ (Ψ0.mapHomologicalComplex _).map f₀ at eq
    exact (F.map_comp _ _).symm.trans ((congrArg F.map eq).trans (F.map_comp _ _))
  have upper : Ψ1.map (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map f) ratCoeff1 n) ≫
      (e₁ L).hom = (e₁ K).hom ≫ high :=
    homologyPreservation_natural _ _ Ψ1 f₁ n
  have lower : Ψ0.map (SSet.homologyMap f ratCoeff n) ≫ (e₀ L).hom =
      (e₀ K).hom ≫ low :=
    homologyPreservation_natural _ _ Ψ0 f₀ n
  have lowerInv :
      low ≫ (e₀ L).inv = (e₀ K).inv ≫ Ψ0.map (SSet.homologyMap f ratCoeff n) := by
    apply (cancel_epi (e₀ K).hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← lower, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  change Ψ1.map (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map f) ratCoeff1 n) ≫
    ((e₁ L).hom ≫ j L) ≫ (e₀ L).inv =
      (((e₁ K).hom ≫ j K) ≫ (e₀ K).inv) ≫ Ψ0.map (SSet.homologyMap f ratCoeff n)
  simp only [Category.assoc]
  rw [← Category.assoc _ ((e₁ L).hom), upper, Category.assoc,
    ← Category.assoc high, middle, Category.assoc, lowerInv]

/-- The actual universe lift preserves integer scalar endomorphisms on rational homology. -/
theorem homologyMap_ulift_ratHom_nsmul {K : SSet.{0}} (f : K ⟶ K) (n c : ℕ)
    (hf : SSet.homologyMap f ratCoeff n = c • 𝟙 _) :
    SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map f) ratCoeff1 n = c • 𝟙 _ := by
  apply Ψ1.map_injective
  apply (cancel_mono (ratHomUliftIso K n).hom).1
  rw [ratHomUliftIso_natural, hf]
  simp only [Functor.map_nsmul,
    Ψ0.map_id, Ψ1.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.comp_id, Category.id_comp]

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
