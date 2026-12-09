module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.SphereHomEquivNaturality
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.StableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.MonoidAxiom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded true-group action of `π_* K` on the true `π₀` of a module

For an arbitrary monoid `K` with `modModel K` and `K`-modules `M`, writing `Pi q M = π_q (U M)` (true groups):

* `HoU K`: the forgetful functor on localized categories; `modTrueGroupsLoc_map_eq`;
* **`derivedFreeHomEquivFib_eq`**, **`derivedRegularHomEquivAll_eq`**: the derived free adjunction is
  restriction along the literal unit, and rank one is `φ ↦ LS η ≫ HoU φ`;
* **`unitClass K`** `∈ π₀ K` (the true class of `η`); **`regularHomEquivTrue0_eq`**: the rank-one class of `φ` is
  `π₀(φ)(unitClass K)`;
* `realize b`: the derived rank-one map realizing `b ∈ π₀ (U M)`;
* **`act q a b`** (`q : ℤ`, `a ∈ π_q K`, `b ∈ π₀ (U M)`): `π_q` of `realize b` applied to `a`, additive in `a`
  (`actHom`, `act_add_left`); **`act_unit`**, **`act_regular_unit`**, **`act_natural`**,
  `act_natural_map`.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge

attribute [local instance] stableModelStructure modModel

variable {K : SymmetricSpectrum} [MonObj K]

variable (K) in
theorem HoU_inverts : (weakEquivalences (ModK K)).IsInvertedBy (fgK K ⋙ LS) := fun _ _ f hf =>
  Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ ((forget_weak_iff K f).1 hf)

variable (K) in
/-- The forgetful functor on localized categories. -/
def HoU : (weakEquivalences (ModK K)).Localization ⥤ (weakEquivalences SymmetricSpectrum).Localization :=
  Localization.Construction.lift (fgK K ⋙ LS) (HoU_inverts K)

theorem HoU_map_Q {M N : ModK K} (f : M ⟶ N) : (HoU K).map ((LK K).map f) = LS.map ((fgK K).map f) := by
  change 𝟙 _ ≫ LS.map ((fgK K).map f) = _
  exact Category.id_comp _

theorem modTrueGroupsLoc_map_eq (q : ℤ) {X Y : (weakEquivalences (ModK K)).Localization} (φ : X ⟶ Y) :
    (modTrueGroupsLoc K q).map φ = (trueGroupsLoc q).map ((HoU K).map φ) := by
  let P : MorphismProperty (weakEquivalences (ModK K)).Localization := fun _ _ φ =>
    (modTrueGroupsLoc K q).map φ = (trueGroupsLoc q).map ((HoU K).map φ)
  have : P.IsStableUnderComposition := ⟨fun f g hf hg => by
    change (modTrueGroupsLoc K q).map (f ≫ g) = (trueGroupsLoc q).map ((HoU K).map (f ≫ g))
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hf, hg]
    rfl⟩
  have hP := Localization.Construction.morphismProperty_eq_top' P
    (fun _ _ f => by
      change (modTrueGroupsLoc K q).map ((LK K).map f) = (trueGroupsLoc q).map ((HoU K).map ((LK K).map f))
      rw [modTrueGroupsLoc_map_Q, HoU_map_Q]
      exact (trueGroupsLoc_map_Q q _).symm)
    (fun _ _ e he => congrArg Iso.inv
      (Iso.ext he : (modTrueGroupsLoc K q).mapIso e = (trueGroupsLoc q).mapIso ((HoU K).mapIso e)))
  have : P φ := by rw [hP]; trivial
  exact this

/-- The true groups of the underlying spectrum of a module. -/
abbrev Pi (q : ℤ) (M : ModK K) : Type := ((trueGroups q).obj ((fgK K).obj M) : Type)

/-- The true groups map of a derived module map. -/
def tmap (q : ℤ) {M N : ModK K} (φ : (LK K).obj M ⟶ (LK K).obj N) : Pi q M →+ Pi q N :=
  ((modTrueGroupsLoc K q).map φ).hom

theorem tmap_comp (q : ℤ) {M N P : ModK K} (φ : (LK K).obj M ⟶ (LK K).obj N) (ψ : (LK K).obj N ⟶ (LK K).obj P)
    (x : Pi q M) : tmap q (φ ≫ ψ) x = tmap q ψ (tmap q φ x) := by
  unfold tmap
  rw [Functor.map_comp]
  rfl

theorem tmap_id (q : ℤ) (M : ModK K) (x : Pi q M) : tmap q (𝟙 ((LK K).obj M)) x = x := by
  unfold tmap
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem tmap_Q (q : ℤ) {M N : ModK K} (f : M ⟶ N) (x : Pi q M) :
    tmap q ((LK K).map f) x = (trueGroups q).map ((fgK K).map f) x := by
  unfold tmap
  rw [modTrueGroupsLoc_map_Q]
  rfl

theorem tmap_eq (q : ℤ) {M N : ModK K} (φ : (LK K).obj M ⟶ (LK K).obj N) (x : Pi q M) :
    tmap q φ x = (trueGroupsLoc q).map ((HoU K).map φ) x := by
  unfold tmap
  rw [modTrueGroupsLoc_map_eq]
  rfl

theorem derivedFreeHomEquivFib_apply {X : SymmetricSpectrum} [IsCofibrant X] {M : ModK K}
    (ψ : (LK K).obj ((frK K).obj X) ⟶ (LK K).obj M) :
    derivedFreeHomEquivFib M ψ =
      derivedFreeHomEquiv (ψ ≫ (LK K).map (fibRepι M)) ≫ inv (LS.map ((fgK K).map (fibRepι M))) := by
  simp [derivedFreeHomEquivFib, Iso.homCongr_apply]

theorem derivedFreeHomEquiv_map' {X : SymmetricSpectrum} [IsCofibrant X] {M : ModK K} [IsFibrant M]
    (f : (frK K).obj X ⟶ M) :
    derivedFreeHomEquiv ((LK K).map f) = LS.map ((adjK K).unit.app X ≫ (fgK K).map f) :=
  (derivedFreeHomEquiv_map f).trans (congrArg LS.map ((adjoint_eq_unit f).symm.trans ((adjK K).homEquiv_unit X M f)))

/-- **The derived free adjunction is restriction along the literal unit.** -/
theorem derivedFreeHomEquivFib_eq {X : SymmetricSpectrum} [IsCofibrant X] {M : ModK K}
    (ψ : (LK K).obj ((frK K).obj X) ⟶ (LK K).obj M) :
    derivedFreeHomEquivFib M ψ = LS.map ((adjK K).unit.app X) ≫ (HoU K).map ψ := by
  have : IsCofibrant ((frK K).obj X) := free_isCofibrant X
  have : IsIso (LS.map ((fgK K).map (fibRepι M))) := isIso_LS_forget_fibRepι M
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (LK K) ((frK K).obj X) (fibRep M)
    (ψ ≫ (LK K).map (fibRepι M))
  have hfun : derivedFreeHomEquivFib M ψ =
      derivedFreeHomEquiv ((LK K).map f) ≫ inv (LS.map ((fgK K).map (fibRepι M))) := by
    rw [derivedFreeHomEquivFib_apply, ← hf]
  have h3 : (HoU K).map ψ ≫ LS.map ((fgK K).map (fibRepι M)) = LS.map ((fgK K).map f) := by
    have := congrArg (HoU K).map hf
    rw [HoU_map_Q, (HoU K).map_comp, HoU_map_Q] at this
    exact this.symm
  have h4 : (HoU K).map ψ = LS.map ((fgK K).map f) ≫ inv (LS.map ((fgK K).map (fibRepι M))) :=
    (IsIso.eq_comp_inv (LS.map ((fgK K).map (fibRepι M)))).2 h3
  have h5 : (LS.map ((adjK K).unit.app X ≫ (fgK K).map f) ≫ inv (LS.map ((fgK K).map (fibRepι M))) :
      LS.obj X ⟶ LS.obj ((fgK K).obj M)) =
      LS.map ((adjK K).unit.app X) ≫ (LS.map ((fgK K).map f) ≫ inv (LS.map ((fgK K).map (fibRepι M)))) := by
    rw [Functor.map_comp, Category.assoc]
  rw [hfun, derivedFreeHomEquiv_map', h5, h4]
  rfl

theorem unit_regularFree : (adjK K).unit.app (𝟙_ SymmetricSpectrum) ≫ (fgK K).map (regularFreeIso K).hom = η[K] := by
  rw [freeModuleAdjunction_unit_app]
  change ((λ_ (𝟙_ SymmetricSpectrum)).inv ≫ η[K] ▷ 𝟙_ SymmetricSpectrum) ≫ (ρ_ K).hom = η[K]
  rw [Category.assoc, rightUnitor_naturality, ← Category.assoc, unitors_inv_equal, Iso.inv_hom_id,
    Category.id_comp]

/-- **Rank one is restriction along the unit `η : 𝟙 ⟶ K`.** -/
theorem derivedRegularHomEquivAll_eq {M : ModK K} (φ : (LK K).obj (Mod.regular K) ⟶ (LK K).obj M) :
    derivedRegularHomEquivAll M φ = LS.map η[K] ≫ (HoU K).map φ := by
  have : IsCofibrant (𝟙_ SymmetricSpectrum) := stable_monoidal_model.{0}.1.2
  have e : (((LK K).mapIso (regularFreeIso K)).homCongr (Iso.refl ((LK K).obj M))).symm φ =
      (LK K).map (regularFreeIso K).hom ≫ φ := by
    simp [Iso.homCongr_symm, Iso.homCongr_apply]
  have h := derivedFreeHomEquivFib_eq (X := 𝟙_ SymmetricSpectrum) ((LK K).map (regularFreeIso K).hom ≫ φ)
  have h2 : (HoU K).map ((LK K).map (regularFreeIso K).hom ≫ φ) =
      LS.map ((fgK K).map (regularFreeIso K).hom) ≫ (HoU K).map φ := by
    rw [(HoU K).map_comp, HoU_map_Q]
    rfl
  have h3 : (LS.map ((adjK K).unit.app (𝟙_ SymmetricSpectrum)) ≫
      (LS.map ((fgK K).map (regularFreeIso K).hom) ≫ (HoU K).map φ) :
        LS.obj (𝟙_ SymmetricSpectrum) ⟶ (HoU K).obj ((LK K).obj M)) = LS.map η[K] ≫ (HoU K).map φ := by
    have hu := congrArg LS.map (unit_regularFree (K := K))
    rw [Functor.map_comp] at hu
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun x => x ≫ (HoU K).map φ) hu)
  unfold derivedRegularHomEquivAll
  rw [Equiv.trans_apply, e, h, h2]
  exact h3

variable (K) in
/-- **The unit class** `1 ∈ π₀ K`: the true class of the unit `η : 𝟙 ⟶ K`. -/
def unitClass : Pi 0 (Mod.regular K) := sphereHomEquivTrue0 K (LS.map η[K])

/-- **The rank-one class of a derived map is the image of the unit class.** -/
theorem regularHomEquivTrue0_eq {M : ModK K} (φ : (LK K).obj (Mod.regular K) ⟶ (LK K).obj M) :
    regularHomEquivTrue0 M φ = tmap 0 φ (unitClass K) := by
  have h1 : regularHomEquivTrue0 M φ = sphereHomEquivTrue0 ((fgK K).obj M) (derivedRegularHomEquivAll M φ) := rfl
  have h2 := sphereHomEquivTrue0_comp (E := K) (E' := (fgK K).obj M) (LS.map η[K]) ((HoU K).map φ)
  rw [h1, derivedRegularHomEquivAll_eq, tmap_eq]
  exact h2

/-- The derived rank-one map realizing a class `b ∈ π₀ (U M)`. -/
def realize {M : ModK K} (b : Pi 0 M) : (LK K).obj (Mod.regular K) ⟶ (LK K).obj M :=
  (regularHomEquivTrue0 M).symm b

theorem regularHomEquivTrue0_realize {M : ModK K} (b : Pi 0 M) : regularHomEquivTrue0 M (realize b) = b :=
  Equiv.apply_symm_apply _ _

/-- **The action** `π_q K × π₀ (U M) → π_q (U M)`, additive in the first variable. -/
def actHom (q : ℤ) {M : ModK K} (b : Pi 0 M) : Pi q (Mod.regular K) →+ Pi q M := tmap q (realize b)

/-- **The action** `a • b`. -/
def act (q : ℤ) {M : ModK K} (a : Pi q (Mod.regular K)) (b : Pi 0 M) : Pi q M := actHom q b a

theorem act_add_left (q : ℤ) {M : ModK K} (a a' : Pi q (Mod.regular K)) (b : Pi 0 M) :
    act q (a + a') b = act q a b + act q a' b := map_add _ _ _

theorem act_zero_left (q : ℤ) {M : ModK K} (b : Pi 0 M) : act q (0 : Pi q (Mod.regular K)) b = 0 :=
  map_zero _

/-- **The unit acts trivially.** -/
theorem act_unit {M : ModK K} (b : Pi 0 M) : act 0 (unitClass K) b = b := by
  unfold act actHom
  rw [← regularHomEquivTrue0_eq, regularHomEquivTrue0_realize]

/-- Realization is natural. -/
theorem realize_natural {M N : ModK K} (ψ : (LK K).obj M ⟶ (LK K).obj N) (b : Pi 0 M) :
    realize (tmap 0 ψ b) = realize b ≫ ψ := by
  apply (regularHomEquivTrue0 N).injective
  rw [regularHomEquivTrue0_realize, regularHomEquivTrue0_eq, tmap_comp, ← regularHomEquivTrue0_eq,
    regularHomEquivTrue0_realize]

/-- **Naturality of the action** for every derived map of modules. -/
theorem act_natural (q : ℤ) {M N : ModK K} (ψ : (LK K).obj M ⟶ (LK K).obj N) (a : Pi q (Mod.regular K))
    (b : Pi 0 M) : act q a (tmap 0 ψ b) = tmap q ψ (act q a b) := by
  unfold act actHom
  rw [realize_natural, tmap_comp]

/-- **Naturality of the action** for module maps. -/
theorem act_natural_map (q : ℤ) {M N : ModK K} (g : M ⟶ N) (a : Pi q (Mod.regular K)) (b : Pi 0 M) :
    act q a ((trueGroups 0).map ((fgK K).map g) b) = (trueGroups q).map ((fgK K).map g) (act q a b) := by
  rw [← tmap_Q, ← tmap_Q]
  exact act_natural q ((LK K).map g) a b

/-- **The unit class is a right unit** in the regular module: `a • 1 = a`. -/
theorem act_regular_unit (q : ℤ) (a : Pi q (Mod.regular K)) : act q a (M := Mod.regular K) (unitClass K) = a := by
  have h : realize (M := Mod.regular K) (unitClass K) = 𝟙 _ := by
    apply (regularHomEquivTrue0 (Mod.regular K)).injective
    rw [regularHomEquivTrue0_realize, regularHomEquivTrue0_eq, tmap_id]
  unfold act actHom
  rw [h, tmap_id]

end StableAdams.ConnectiveComplexKTheory.ModStab
