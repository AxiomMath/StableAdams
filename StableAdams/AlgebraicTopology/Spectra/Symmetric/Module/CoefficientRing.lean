module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.HomotopyGroupAction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.FreeActionPairing
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.HomotopyGroupActionAdditive
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coefficient ring `π₀ K` and the `π₀ K`-module structure on true `π₀` of modules

For an arbitrary monoid `K` (no commutativity, cofibrancy or flatness):

* **`Coef K`**: the true group `π₀ K` with the ring structure `a * a' = act 0 a a'`
  (`= π₀(realize a')(a)`), unit `unitClass K`; associativity is naturality of the action along `realize`
  (`act_assoc`), both unit laws are `act_unit` / `act_regular_unit`, distributivity is biadditivity;
* **`coef_mul_strict`**: on strict representatives `g f : 𝟙 ⟶ K` the product is the actual spectral product
  `[g] * [f] = [(ρ_𝟙)⁻¹ ≫ (g ⊗ f) ≫ μ]`, in this order (no commutation);
* **`coefModule`**: `Module (Coef K) (Pi 0 M)` with `a • b = act 0 a b` for every module `M`
  (`coef_smul_def`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj
open scoped StableAdams.IntervalObjectMappingCone ZeroObject

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.MonoidalStableHomotopyCategory

attribute [local instance] stableModelStructure modModel

variable {K : SymmetricSpectrum} [MonObj K]

theorem act_eq_tmap (q : ℤ) {M : ModK K} (a : Pi q (Mod.regular K)) (b : Pi 0 M) :
    act q a b = tmap q (realize b) a := rfl

/-- **Associativity of the action**: `act 0 (act 0 a a') b = act 0 a (act 0 a' b)`. -/
theorem act_assoc (q : ℤ) {M : ModK K} (a : Pi q (Mod.regular K)) (a' : Pi 0 (Mod.regular K)) (b : Pi 0 M) :
    act q (act q a a') b = act q a (act 0 a' b) := by
  rw [act_eq_tmap 0 a' b, act_natural, ← act_eq_tmap]

variable (K) in
/-- **The coefficient ring** `π₀ K`. -/
abbrev Coef : Type := Pi 0 (Mod.regular K)

instance coefRing : Ring (Coef K) :=
  { (inferInstance : AddCommGroup (Coef K)) with
    mul := fun a a' => act 0 (M := Mod.regular K) a a'
    one := unitClass K
    mul_assoc := fun a a' a'' => act_assoc 0 (M := Mod.regular K) a a' a''
    one_mul := fun a => act_unit (M := Mod.regular K) a
    mul_one := fun a => act_regular_unit 0 a
    left_distrib := fun a b c => act_add_right 0 (M := Mod.regular K) a b c
    right_distrib := fun a b c => act_add_left 0 (M := Mod.regular K) a b c
    zero_mul := fun a => act_zero_left 0 (M := Mod.regular K) a
    mul_zero := fun a => act_zero_right 0 (M := Mod.regular K) a }

theorem coef_mul_def (a a' : Coef K) : a * a' = act 0 (M := Mod.regular K) a a' := rfl

theorem coef_one_def : (1 : Coef K) = unitClass K := rfl

/-- **The `π₀ K`-module structure** on the true `π₀` of a module. -/
instance coefModule (M : ModK K) : Module (Coef K) (Pi 0 M) where
  smul a b := act 0 (M := M) a b
  one_smul b := act_unit b
  mul_smul a a' b := act_assoc 0 a a' b
  smul_zero a := act_zero_right 0 a
  smul_add a b b' := act_add_right 0 a b b'
  add_smul a a' b := act_add_left 0 a a' b
  zero_smul b := act_zero_left 0 b

theorem coef_smul_def {M : ModK K} (a : Coef K) (b : Pi 0 M) : a • b = act 0 (M := M) a b := rfl

/-- The right multiplication `K ⟶ K` by `f : 𝟙 ⟶ K`, as a `K`-linear map. -/
def rmulHom (f : 𝟙_ SymmetricSpectrum ⟶ K) : Mod.regular K ⟶ Mod.regular K :=
  actionGeneratorHom (f ≫ (ρ_ K).inv) ≫ (regularFreeIso K).hom

theorem actionGenerator_rho (f : 𝟙_ SymmetricSpectrum ⟶ K) :
    actionGenerator (f ≫ (ρ_ K).inv) ≫ (ρ_ K).hom = (ρ_ K).inv ≫ K ◁ f ≫ μ[K] := by
  have h1 : (α_ K K (𝟙_ SymmetricSpectrum)).inv ≫ μ[K] ▷ 𝟙_ SymmetricSpectrum ≫ (ρ_ K).hom =
      K ◁ (ρ_ K).hom ≫ μ[K] := by
    rw [rightUnitor_naturality, ← Category.assoc, ← whiskerLeft_rightUnitor]
  unfold actionGenerator freeLeftAction
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [h1]
  simp

theorem rmulHom_hom (f : 𝟙_ SymmetricSpectrum ⟶ K) :
    (rmulHom f).hom = (ρ_ K).inv ≫ K ◁ f ≫ μ[K] := by
  have : (rmulHom f).hom = actionGenerator (f ≫ (ρ_ K).inv) ≫ (ρ_ K).hom := by
    change (actionGeneratorHom (f ≫ (ρ_ K).inv)).hom ≫ (regularFreeIso K).hom.hom = _
    rw [actionGeneratorHom_hom, regularFreeIso_hom_hom]
    rfl
  exact this.trans (actionGenerator_rho f)

theorem unit_rmul (f : 𝟙_ SymmetricSpectrum ⟶ K) : η[K] ≫ (ρ_ K).inv ≫ K ◁ f ≫ μ[K] = f := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← unitors_inv_equal,
    ← leftUnitor_inv_naturality_assoc, MonObj.one_mul, Iso.inv_hom_id, Category.comp_id]

/-- The true class in `π₀ K` of a strict map `f : 𝟙 ⟶ K`. -/
def cls (f : 𝟙_ SymmetricSpectrum ⟶ K) : Coef K := sphereHomEquivTrue0 K (LS.map f)

/-- The rank-one class of the right multiplication by `f` is `[f]`. -/
theorem rmulHom_class (f : 𝟙_ SymmetricSpectrum ⟶ K) :
    regularHomEquivTrue0 (Mod.regular K) ((LK K).map (rmulHom f)) = cls f := by
  have h1 : regularHomEquivTrue0 (Mod.regular K) ((LK K).map (rmulHom f)) =
      sphereHomEquivTrue0 K (derivedRegularHomEquivAll _ ((LK K).map (rmulHom f))) := rfl
  have h2 : (derivedRegularHomEquivAll (Mod.regular K) ((LK K).map (rmulHom f)) :
      LS.obj (𝟙_ SymmetricSpectrum) ⟶ LS.obj ((fgK K).obj (Mod.regular K))) = LS.map f := by
    rw [derivedRegularHomEquivAll_eq, HoU_map_Q]
    exact (LS.map_comp η[K] ((fgK K).map (rmulHom f))).symm.trans
      (congrArg LS.map ((congrArg (η[K] ≫ ·) (rmulHom_hom f)).trans (unit_rmul f)))
  exact h1.trans (congrArg _ h2)

theorem realize_cls (f : 𝟙_ SymmetricSpectrum ⟶ K) :
    realize (M := Mod.regular K) (cls f) = (LK K).map (rmulHom f) :=
  ((regularHomEquivTrue0 (Mod.regular K)).symm_apply_eq).2 (rmulHom_class f).symm

theorem cls_comp_map {E : SymmetricSpectrum} (g : 𝟙_ SymmetricSpectrum ⟶ K) (h : K ⟶ E) :
    (trueGroups 0).map h (cls g) = sphereHomEquivTrue0 E (LS.map (g ≫ h)) := by
  rw [Functor.map_comp]
  exact (sphereHomEquivTrue0_comp_map h (LS.map g)).symm

theorem strict_product (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
    g ≫ (ρ_ K).inv ≫ K ◁ f ≫ μ[K] = (ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ μ[K] := by
  rw [rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def, Category.assoc]

/-- **The coefficient product is the actual spectral product**, in the given order. -/
theorem coef_mul_strict (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
    cls g * cls f = cls ((ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ μ[K]) := by
  have e1 : cls g * cls f = tmap 0 ((LK K).map (rmulHom f)) (cls g) := by
    rw [coef_mul_def, act_eq_tmap, realize_cls]
  rw [e1, tmap_Q]
  refine (cls_comp_map g ((fgK K).map (rmulHom f))).trans ?_
  exact congrArg (fun φ => sphereHomEquivTrue0 K (LS.map φ))
    ((congrArg (g ≫ ·) (rmulHom_hom f)).trans (strict_product g f))

end StableAdams.ConnectiveComplexKTheory.ModStab
