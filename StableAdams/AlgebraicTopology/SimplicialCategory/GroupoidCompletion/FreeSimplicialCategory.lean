module

public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanFree
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.SubcomplexInvertibility
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ClassifyingSpaceTransfer
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GroupoidCompletion
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.Concatenation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Missing input (i): total group completion of a free simplicial category

Dwyer–Kan, *Simplicial localizations of categories*, §9.3/9.5: for a degreewise free simplicial
category `C` (a Dwyer–Kan free map `DKFree U` whose marking `U` is all of `C`) whose `π₀` is a
groupoid, the total degreewise localization `ℓ : C ⥤ S(C, U) = C[C⁻¹]` is homwise weak.

* `iotaS`, `iotaS'`: `S(C, U)_q` is (isomorphic to) the localization `C_q[U_q⁻¹]`, and
  `ℓ_q ⋙ iotaS = Q` (`degFun_lFun_iotaS`);
* `nerve_degFun_lFun_weak`: every `N(ℓ_q) : N(C_q) → N(C_q[C_q⁻¹])` is weak
  (`FreeCategoryGroupoidCompletion.nerve_loc_weak_of_free`);
* `pi0Gpd_SCatM`: `π₀ S(C, U)` is a groupoid when `U` is everything (strict inverses in
  `C_0[C_0⁻¹]`);
* **`lFun_weak_of_free_all`**: `ℓ` is homwise weak (`FreeCategoryGroupoidCompletion.weak_of_nerve_levelwise`, the
  group-completion transfer);
* `lFun_weak_of_free_all'`: the same, with the `π₀` hypothesis in the form `ImPi0Inv U`.

No fixed-degree comparison is used: each `N(ℓ_q)` is the nerve of a localization functor, which
is weak although `C_q(x, y) → C_q[C_q⁻¹](x, y)` is not a bijection; the passage to hom spaces is
the total group-completion argument of `FreeCategoryGroupoidCompletion.weak_of_nerve_levelwise`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (U : DegMarking C)

/-- `S(C, U)_q ⥤ C_q[U_q⁻¹]`. -/
def iotaS (q : ℕ) : Deg (SCatM U) q ⥤ (U.U q).Localization where
  obj X := (U.U q).Q.obj (toDeg q (show C from X))
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `C_q[U_q⁻¹] ⥤ S(C, U)_q`. -/
def iotaS' (q : ℕ) : (U.U q).Localization ⥤ Deg (SCatM U) q where
  obj Z := (show C from (Localization.Construction.objEquiv (U.U q)).symm Z)
  map g := g
  map_id _ := rfl
  map_comp _ _ := rfl

lemma iotaS_iotaS' (q : ℕ) : iotaS U q ⋙ iotaS' U q = 𝟭 _ := rfl

lemma iotaS'_iotaS (q : ℕ) : iotaS' U q ⋙ iotaS U q = 𝟭 _ := rfl

lemma degFun_lFun_iotaS (q : ℕ) : degFun (lFun U) q ⋙ iotaS U q = (U.U q).Q := rfl

variable {U}

/-- **`N(ℓ_q) : N(C_q) → N(C_q[C_q⁻¹])` is weak** for a free map marking everything. -/
theorem nerve_degFun_lFun_weak (F : DKFree U) (hU : ∀ q ⦃X Y : Deg C q⦄ (f : X ⟶ Y), U.U q f)
    (q : ℕ) : SSetW.IsWeakEquivalence (nerveMap (degFun (lFun U) q)) := by
  have hQ := nerve_loc_weak_of_free (F.Φ q) (F.Ψ q) (U.U q) (F.ΦΨ q) (F.ΨΦ q) (hU q)
  have hι : IsIso (nerveMap (iotaS U q)) :=
    DegreewiseHammockInvariance.HamInv.isIso_nerveMap_of_inv _ (iotaS' U q) (iotaS'_iotaS U q) (iotaS_iotaS' U q)
  have e : nerveMap (degFun (lFun U) q) ≫ nerveMap (iotaS U q) = nerveMap (U.U q).Q :=
    congrArg nerveMap (degFun_lFun_iotaS U q)
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) (e ▸ hQ)

/-- Every arrow of a localization at all arrows is an isomorphism. -/
lemma isIso_loc_of_all {A : Type u} [Category.{u} A] (W : MorphismProperty A)
    (hW : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), W f) {X Y : W.Localization} (f : X ⟶ Y) : IsIso f := by
  have h := Localization.Construction.morphismProperty_eq_top' (MorphismProperty.isomorphisms _)
    (fun _ _ g => (MorphismProperty.isomorphisms.iff _).2
      (MorphismProperty.Q_inverts W _ (hW g)))
    (fun _ _ e _ => (MorphismProperty.isomorphisms.iff _).2 inferInstance)
  have hf : MorphismProperty.isomorphisms _ f := by rw [h]; trivial
  exact (MorphismProperty.isomorphisms.iff _).1 hf

/-- **`π₀ S(C, U)` is a groupoid** when `U` is everything. -/
theorem pi0Gpd_SCatM (hU : ∀ q ⦃X Y : Deg C q⦄ (f : X ⟶ Y), U.U q f) : Pi0Gpd (SCatM U) := by
  intro a b f
  have hf : IsIso (f : (U.U 0).Q.obj (toDeg 0 (show C from a)) ⟶
      (U.U 0).Q.obj (toDeg 0 (show C from b))) := isIso_loc_of_all (U.U 0) (hU 0) _
  refine ⟨mk0 (inv (f : (U.U 0).Q.obj (toDeg 0 (show C from a)) ⟶
      (U.U 0).Q.obj (toDeg 0 (show C from b)))), ?_, ?_⟩
  · exact congrArg SSet.π₀.mk (IsIso.hom_inv_id (f : (U.U 0).Q.obj (toDeg 0 (show C from a)) ⟶
      (U.U 0).Q.obj (toDeg 0 (show C from b))))
  · exact congrArg SSet.π₀.mk (IsIso.inv_hom_id (f : (U.U 0).Q.obj (toDeg 0 (show C from a)) ⟶
      (U.U 0).Q.obj (toDeg 0 (show C from b))))

/-- **Missing input (i)** (Dwyer–Kan §9.3/9.5): for a free map `U` marking every arrow of a
simplicial category `C` whose `π₀` is a groupoid, the total localization `ℓ : C ⥤ S(C, U)` is
homwise weak. -/
theorem lFun_weak_of_free_all (F : DKFree U) (hU : ∀ q ⦃X Y : Deg C q⦄ (f : X ⟶ Y), U.U q f)
    (hC : Pi0Gpd C) (x y : C) : SSetW.IsWeakEquivalence ((lFun U).map x y) :=
  weak_of_nerve_levelwise (lFun U) hC (pi0Gpd_SCatM hU) (nerve_degFun_lFun_weak F hU) x y

/-- The same, with the `π₀` hypothesis in the form `ImPi0Inv U`. -/
theorem lFun_weak_of_free_all' (F : DKFree U) (hU : ∀ q ⦃X Y : Deg C q⦄ (f : X ⟶ Y), U.U q f)
    (hπ : ImPi0Inv U) (x y : C) : SSetW.IsWeakEquivalence ((lFun U).map x y) :=
  lFun_weak_of_free_all F hU (fun a b f => hπ a b f (hU 0 f)) x y

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
