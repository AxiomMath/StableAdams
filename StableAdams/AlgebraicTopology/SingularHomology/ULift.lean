module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe bridge for integral homology

* `chainUliftIso`: for `K : SSet.{0}` and coefficients in any category with coproducts of both
  sizes, the chain complex of `ULift K` is that of `K` (reindexing coproducts along `ULift`);
* `homologyMapIsoF`: an additive, homology-preserving functor commuting with coproducts carries
  `H_n(K; A)` to `H_n(K; Φ A)`;
* **`fgm_ulift_iff`**: `H_n(ULift K; ULift.{1} ℤ)` (in `ModuleCat.{1} (ULift ℤ)`) is finitely
  generated iff `H_n(K; ℤ)` is (compared in `AddCommGrpCat.{1}`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

section Reindex

variable (C : Type*) [Category C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{1} C] (M : C)

/-- `∐_{ULift X} M ⟶ ∐_X M`. -/
def sigmaUliftHom (X : Type) : (sigmaConst.{1}.obj M).obj (ULift.{1} X) ⟶ (sigmaConst.{0}.obj M).obj X :=
  Sigma.desc fun j : ULift.{1} X => Sigma.ι (fun _ : X => M) j.down

/-- `∐_X M ⟶ ∐_{ULift X} M`. -/
def sigmaUliftInv (X : Type) : (sigmaConst.{0}.obj M).obj X ⟶ (sigmaConst.{1}.obj M).obj (ULift.{1} X) :=
  Sigma.desc fun x : X => Sigma.ι (fun _ : ULift.{1} X => M) (ULift.up x)

/-- `∐_{ULift X} M ≅ ∐_X M`, naturally in `X`. -/
def sigmaUliftIso : (CategoryTheory.uliftFunctor.{1, 0} ⋙ sigmaConst.{1}.obj M) ≅ sigmaConst.{0}.obj M :=
  NatIso.ofComponents (fun X =>
    { hom := sigmaUliftHom C M X
      inv := sigmaUliftInv C M X
      hom_inv_id := Sigma.hom_ext _ _ fun j => by
        simp only [sigmaUliftHom, sigmaUliftInv]
        erw [Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
        rfl
      inv_hom_id := Sigma.hom_ext _ _ fun j => by
        simp only [sigmaUliftHom, sigmaUliftInv]
        erw [Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id] })
    (fun {X Y} f => Sigma.hom_ext _ _ fun j => by
      simp only [sigmaUliftHom, sigmaConst, Functor.comp_map]
      erw [Sigma.ι_comp_map'_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.id_comp]
      erw [Sigma.ι_comp_map', Category.id_comp]
      rfl)

/-- **The chain complex of `ULift K` is that of `K`.** -/
def chainUliftIso (K : SSet.{0}) :
    ((SSet.chainComplexFunctor.{1} C).obj M).obj (SSet.uliftFunctor.{1, 0}.obj K) ≅
      ((SSet.chainComplexFunctor.{0} C).obj M).obj K :=
  (AlgebraicTopology.alternatingFaceMapComplex C).mapIso (Functor.isoWhiskerLeft K (sigmaUliftIso C M))

end Reindex

section MapHomology

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (Φ : C ⥤ D) [Φ.Additive] [Φ.PreservesHomology]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) Φ]

/-- **`Φ (H_n(K; A)) ≅ H_n(K; Φ A)`.** -/
def homologyMapIsoF (K : SSet.{w}) (A : C) (n : ℕ) : Φ.obj (K.homology A n) ≅ K.homology (Φ.obj A) n :=
  (((K.chainComplex A).sc n).mapHomologyIso Φ).symm ≪≫
    (show (((K.chainComplex A).sc n).map Φ).homology ≅
      ((Φ.mapHomologicalComplex _).obj (K.chainComplex A)).homology n from Iso.refl _) ≪≫
    (HomologicalComplex.homologyFunctor D _ n).mapIso ((SSet.chainComplexFunctorObjCompMapIso Φ A).app K)

end MapHomology

/-! ### Comparing in `AddCommGrpCat.{1}` -/

/-- Universe-one integral coefficients. -/
abbrev intCoeff1 : ModuleCat.{1} (ULift.{1} ℤ) := ModuleCat.of (ULift.{1} ℤ) (ULift.{1} ℤ)

/-- `ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{1}`. -/
abbrev Φ0 : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{1} := forget₂ _ _ ⋙ AddCommGrpCat.uliftFunctor.{1, 0}

/-- `ModuleCat.{1} (ULift ℤ) ⥤ AddCommGrpCat.{1}`. -/
abbrev Φ1 : ModuleCat.{1} (ULift.{1} ℤ) ⥤ AddCommGrpCat.{1} := forget₂ _ _

instance : AddCommGrpCat.uliftFunctor.{1, 0}.PreservesHomology := by
  have : PreservesFiniteColimits AddCommGrpCat.uliftFunctor.{1, 0} := inferInstance
  have : PreservesFiniteLimits AddCommGrpCat.uliftFunctor.{1, 0} := inferInstance
  exact ((Functor.exact_tfae AddCommGrpCat.uliftFunctor.{1, 0}).out 3 4 (a := _)
    (b := PreservesFiniteLimits AddCommGrpCat.uliftFunctor.{1, 0} ∧
      PreservesFiniteColimits AddCommGrpCat.uliftFunctor.{1, 0})).2 ⟨inferInstance, inferInstance⟩

instance : Φ0.PreservesHomology := by
  have : (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).PreservesHomology := inferInstance
  have h1 := ((Functor.exact_tfae (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).out 3 4 (a := _)
    (b := PreservesFiniteLimits (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ∧
      PreservesFiniteColimits (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}))).1 this
  have h2 : PreservesFiniteLimits AddCommGrpCat.uliftFunctor.{1, 0} ∧
      PreservesFiniteColimits AddCommGrpCat.uliftFunctor.{1, 0} := ⟨inferInstance, inferInstance⟩
  have := h1.1; have := h1.2; have := h2.1; have := h2.2
  exact ((Functor.exact_tfae Φ0).out 3 4 (a := _)
    (b := PreservesFiniteLimits Φ0 ∧ PreservesFiniteColimits Φ0)).2 ⟨inferInstance, inferInstance⟩

/-- `Φ1 (ULift ℤ) ≅ Φ0 ℤ`. -/
def coeffIso01 : Φ1.obj intCoeff1 ≅ Φ0.obj intCoeff :=
  (AddEquiv.refl (ULift.{1} ℤ)).toAddCommGrpIso

theorem fg_iff_of_ab_iso {A B : AddCommGrpCat.{1}} (e : A ≅ B) : AddGroup.FG A ↔ AddGroup.FG B :=
  fg_iff_of_addEquiv e.addCommGroupIsoToAddEquiv

theorem fgm_iff_Φ1 (M : ModuleCat.{1} (ULift.{1} ℤ)) : FGM M ↔ AddGroup.FG (Φ1.obj M) := Iff.rfl

theorem fgm_iff_Φ0 (M : ModuleCat.{0} ℤ) : FGM M ↔ AddGroup.FG (Φ0.obj M) :=
  fg_iff_of_addEquiv AddEquiv.ulift.symm

/-- **The universe bridge**: `H_n(ULift K; ULift ℤ)` is finitely generated iff `H_n(K; ℤ)` is. -/
theorem fgm_ulift_iff (K : SSet.{0}) (n : ℕ) :
    FGM ((SSet.uliftFunctor.{1, 0}.obj K).homology intCoeff1 n) ↔ FGM (K.homology intCoeff n) := by
  rw [fgm_iff_Φ1, fgm_iff_Φ0]
  refine fg_iff_of_ab_iso (homologyMapIsoF Φ1 _ intCoeff1 n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (chainUliftIso AddCommGrpCat.{1} _ K) ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (((SSet.chainComplexFunctor AddCommGrpCat.{1}).mapIso coeffIso01).app K) ≪≫
      (homologyMapIsoF Φ0 K intCoeff n).symm)

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
