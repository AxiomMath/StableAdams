module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Biadditive
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.CoefficientRing
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.DerivedSmash
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.MonoidAxiom
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal CategoryTheory.eHomEquiv

/-!
# Homology with coefficients in a commutative ring spectrum: definition and the coefficient action

Generic over a
commutative monoid `K` of symmetric spectra.

* **`hom K i E = π_i^{true} (K ⊗ QE)`**, the true groups of the underlying derived free module
  `derivedFreeUnderlying K E` (= derived smash `QK ⊗ QE`, `smashCompare_WOmega`); `sc`;
* the coefficient action `smul` of `Coef K = π₀ K`, defined through the external product `ext`
  and the actual multiplication `μ`: `π₀ QK ⊗ π_i (QK ⊗ QE) → π_i (QK ⊗ (QK ⊗ QE)) → π_i (K ⊗ QE)`;
* `liftQ`: strict lifts along the trivial fibration `q_K : QK ⟶ K`;
* **`toH0_cls`**, **`smul_cls`**: a strict class `[g]`, `g : 𝟙 ⟶ K`, acts by the point-set left multiplication
  `λ⁻¹ ≫ g ▷ K ≫ μ` on `K ⊗ QE`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance] stableModelStructure

variable (K : SymmetricSpectrum) [MonObj K]

/-- **Homology** `H_i(E; K) = π_i^{true} (K ⊗ QE)`. -/
abbrev hom (i : ℤ) (E : SymmetricSpectrum) : Type := ((trueGroups i).obj (K ⊗ cofRep.obj E) : Type)

theorem tg_comp (i : ℤ) {A B C : SymmetricSpectrum} (f : A ⟶ B) (g : B ⟶ C) (y : ((trueGroups i).obj A : Type)) :
    (trueGroups i).map g ((trueGroups i).map f y) = (trueGroups i).map (f ≫ g) y := by
  rw [Functor.map_comp]; rfl

omit [MonObj K] in
/-- The cofibrant replacement as a cofibrant spectrum. -/
abbrev Kq (X : SymmetricSpectrum) : CofSp := ⟨cofRep.obj X, cofRep_cofibrant X⟩

/-- The cofibrant spectrum `QK ⊗ QE` (`derivedSmashCof`). -/
abbrev CE (E : SymmetricSpectrum) : CofSp := Kq K ⊗ Kq E

theorem trueGroups_bij {A B : SymmetricSpectrum} (f : A ⟶ B) (hf : WOmega f) (i : ℤ) :
    Function.Bijective ((trueGroups i).map f) := by
  have : IsIso ((trueGroups i).map f) := (WOmega_iff_piSeq_omegaRep f).1 hf i
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- `π_i (QK ⊗ QE) ≃+ H_i(E; K)` along the comparison `q_K ▷ QE`. -/
def sc (i : ℤ) (E : SymmetricSpectrum) : ((trueGroups i).obj (CE K E).obj : Type) ≃+ hom K i E :=
  AddEquiv.ofBijective ((trueGroups i).map (cofRepπ.app K ▷ cofRep.obj E)).hom
    (trueGroups_bij _ (smashCompare_WOmega K E) i)

/-- `π₀ QK ≃+ π₀ K`. -/
def cK : ((trueGroups 0).obj (Kq K).obj : Type) ≃+ Coef K :=
  AddEquiv.ofBijective ((trueGroups 0).map (cofRepπ.app K)).hom (trueGroups_bij _ (q_WOmega K) 0)

/-- Homology classes in the monoidal stable homotopy category. -/
def toH (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) : piH i (ob (CE K E)) := (Φ0 i _).symm ((sc K i E).symm x)

/-- Coefficients in the monoidal stable homotopy category. -/
def toH0 (a : Coef K) : piH 0 (ob (Kq K)) := (Φ0 0 _).symm ((cK K).symm a)

/-- The actual multiplication `QK ⊗ (QK ⊗ QE) ⟶ K ⊗ QE`. -/
def actMap (E : SymmetricSpectrum) : cofRep.obj K ⊗ (cofRep.obj K ⊗ cofRep.obj E) ⟶ K ⊗ cofRep.obj E :=
  (α_ _ _ _).inv ≫ ((cofRepπ.app K ⊗ₘ cofRepπ.app K) ≫ μ[K]) ▷ cofRep.obj E

/-- **The coefficient action**, through the external product and the actual multiplication. -/
def smul (i : ℤ) {E : SymmetricSpectrum} (a : Coef K) (x : hom K i E) : hom K i E :=
  (trueGroups i).map (actMap K E)
    (Φ0 i (Kq K ⊗ CE K E) (pmap i (μI _ _).hom (ext 0 i i (by omega) (toH0 K a) (toH K i x))))

/-- The point-set left multiplication by `g : 𝟙 ⟶ K` on `K ⊗ QE`. -/
def lmul (E : SymmetricSpectrum) (g : 𝟙_ SymmetricSpectrum ⟶ K) : K ⊗ cofRep.obj E ⟶ K ⊗ cofRep.obj E :=
  ((λ_ K).inv ≫ g ▷ K ≫ μ[K]) ▷ cofRep.obj E

omit [MonObj K] in
/-- **Strict lifts along `q_K`.** -/
theorem liftQ (g : 𝟙_ SymmetricSpectrum ⟶ K) : ∃ g' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj K, g' ≫ cofRepπ.app K = g := by
  have hc : genI.rlp.llp (initial.to (𝟙_ SymmetricSpectrum)) :=
    StableAdams.SectionedFibrationClassification.CWedge.Model.isCof_of_isCofibrant stable_monoidal_model.{0}.1.2
  have := hc _ (cofRepπ_rlp K)
  have sq : CommSq (initial.to (cofRep.obj K)) (initial.to (𝟙_ SymmetricSpectrum)) (cofRepπ.app K) g :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- `Φ0` is the image of the comparison. -/
theorem Φ0_apply (q : ℤ) (A : CofSp) (z : piH q (ob A)) :
    Φ0 q A z = (trueGroupsLoc q).map (facIso A).hom z := rfl

/-- **A strict coefficient class in `H`.** -/
theorem toH0_cls (g : 𝟙_ SymmetricSpectrum ⟶ K) (g' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj K)
    (hg : g' ≫ cofRepπ.app K = g) :
    toH0 K (cls g) = repM 0 (ob (Kq K))
      ((Functor.Monoidal.εIso cofibrantToMonoidalHo).hom ≫
        cofibrantToMonoidalHo.map (cofHom (X := 𝟙_ CofSp) (Y := Kq K) g')) := by
  unfold toH0
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, repM0_eq, Iso.inv_hom_id_assoc, facIso_inv_natural,
    Φ0_apply]
  have e1 := sphereHomEquivTrue0_comp (E := (G.obj (ob (Kq K))).as.obj) (E' := cofRep.obj K)
    (LS.map g' ≫ (facIso (Kq K)).inv) (facIso (Kq K)).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e1
  refine Eq.trans ?_ (congrArg (cK K) e1)
  change cls g = ((trueGroups 0).map (cofRepπ.app K)) (sphereHomEquivTrue0 (cofRep.obj K) (LS.map g'))
  rw [← sphereHomEquivTrue0_comp_map, ← Functor.map_comp, hg]
  rfl

omit [MonObj K] in
/-- The unit identity in `H`: the product with a strict degree-zero class is the image of a point-set map. -/
theorem hH_unit {A Y0 : CofSp} (g' : 𝟙_ CofSp ⟶ A) :
    (λ_ (ob Y0)).inv ≫ (((Functor.Monoidal.εIso cofibrantToMonoidalHo).hom ≫ cofibrantToMonoidalHo.map g') ⊗ₘ
      𝟙 (ob Y0)) ≫ (μI A Y0).hom = cofibrantToMonoidalHo.map ((λ_ Y0).inv ≫ g' ▷ Y0) := by
  rw [tensorHom_id, comp_whiskerRight]
  simp only [Category.assoc]
  rw [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural_left, Functor.map_comp, ← Category.assoc,
    ← Category.assoc, Functor.Monoidal.εIso_hom]
  congr 1
  exact (Category.assoc _ _ _).trans (Functor.LaxMonoidal.left_unitality_inv _ _)

set_option backward.isDefEq.respectTransparency true in
/-- The point-set identity behind the strict action. -/
theorem point_identity (E : SymmetricSpectrum) (g : 𝟙_ SymmetricSpectrum ⟶ K)
    (g' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj K) (hg : g' ≫ cofRepπ.app K = g) :
    ((λ_ (cofRep.obj K ⊗ cofRep.obj E)).inv ≫ g' ▷ (cofRep.obj K ⊗ cofRep.obj E)) ≫ actMap K E =
      cofRepπ.app K ▷ cofRep.obj E ≫ lmul K E g := by
  have inner : (λ_ (cofRep.obj K)).inv ≫ g' ▷ cofRep.obj K ≫ (cofRepπ.app K ⊗ₘ cofRepπ.app K) =
      cofRepπ.app K ≫ (λ_ K).inv ≫ g ▷ K := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, hg, ← whisker_exchange,
      ← leftUnitor_inv_naturality_assoc]
    rfl
  unfold actMap lmul
  rw [Category.assoc, associator_inv_naturality_left_assoc, ← Category.assoc, leftUnitor_tensor_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← comp_whiskerRight]
  exact congrArg (fun t => t ▷ cofRep.obj E) ((reassoc_of% inner) μ[K])

omit [MonObj K] in
/-- A strict map `𝟙 ⟶ A` in `H`. -/
def strictH {A : CofSp} (g' : 𝟙_ SymmetricSpectrum ⟶ A.obj) : 𝟙_ H ⟶ ob A :=
  (Functor.Monoidal.εIso cofibrantToMonoidalHo).hom ≫ cofibrantToMonoidalHo.map (cofHom (X := 𝟙_ CofSp) (Y := A) g')

omit [MonObj K] in
theorem strictH_eq {A : CofSp} (g' : 𝟙_ SymmetricSpectrum ⟶ A.obj) :
    (Functor.Monoidal.εIso cofibrantToMonoidalHo).hom ≫
      cofibrantToMonoidalHo.map (cofHom (X := 𝟙_ CofSp) (Y := A) g') = strictH g' := rfl

omit [MonObj K] in
theorem repM_strict {A : CofSp} (g' : 𝟙_ SymmetricSpectrum ⟶ A.obj) :
    repM 0 (ob A) (strictH g') = pmap 0 (strictH g') oneH := by
  unfold oneH
  rw [← repM_comp']
  congr 1

omit [MonObj K] in
theorem ext_strict (i : ℤ) {A Y0 : CofSp} (g' : 𝟙_ SymmetricSpectrum ⟶ A.obj) (z : piH i (ob Y0)) :
    pmap i (μI A Y0).hom (ext 0 i i (by omega) (pmap 0 (strictH g') oneH) z) =
      pmap i (cofibrantToMonoidalHo.map ((λ_ Y0).inv ≫ cofHom (X := 𝟙_ CofSp) (Y := A) g' ▷ Y0)) z := by
  have e1 := ext_natural 0 i i (by omega) (strictH g') (𝟙 _) oneH z
  rw [pmap_id] at e1
  rw [e1, ext_unit_left, ← hH_unit, pmap_comp, pmap_comp]
  rfl

set_option backward.isDefEq.respectTransparency true in
omit [MonObj K] in
theorem hom_eq (E : SymmetricSpectrum) (g' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj K) :
    ((λ_ (CE K E)).inv ≫ cofHom (X := 𝟙_ CofSp) (Y := Kq K) g' ▷ CE K E).hom =
      (λ_ (cofRep.obj K ⊗ cofRep.obj E)).inv ≫ g' ▷ (cofRep.obj K ⊗ cofRep.obj E) := by
  have h3 : (cofHom (X := 𝟙_ CofSp) (Y := Kq K) g').hom = g' :=
    (ObjectProperty.fullyFaithfulι IsCof).map_preimage (X := 𝟙_ CofSp) (Y := Kq K) g'
  simp [h3]

theorem sc_apply (i : ℤ) (E : SymmetricSpectrum) (y : ((trueGroups i).obj (CE K E).obj : Type)) :
    (trueGroups i).map (cofRepπ.app K ▷ cofRep.obj E) y = sc K i E y := rfl

theorem point_identity' (E : SymmetricSpectrum) (g : 𝟙_ SymmetricSpectrum ⟶ K)
    (g' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj K) (hg : g' ≫ cofRepπ.app K = g) :
    ((λ_ (CE K E)).inv ≫ cofHom (X := 𝟙_ CofSp) (Y := Kq K) g' ▷ CE K E).hom ≫ actMap K E =
      cofRepπ.app K ▷ cofRep.obj E ≫ lmul K E g :=
  (congrArg (· ≫ actMap K E) (hom_eq K E g')).trans (point_identity K E g g' hg)

theorem final_step (i : ℤ) (E : SymmetricSpectrum) (g : 𝟙_ SymmetricSpectrum ⟶ K)
    (g' : 𝟙_ SymmetricSpectrum ⟶ cofRep.obj K) (hg : g' ≫ cofRepπ.app K = g) (x : hom K i E) :
    (trueGroups i).map (actMap K E) ((trueGroups i).map ((λ_ (CE K E)).inv ≫
      cofHom (X := 𝟙_ CofSp) (Y := Kq K) g' ▷ CE K E).hom ((sc K i E).symm x)) =
      (trueGroups i).map (lmul K E g) x := by
  have h := congrArg (fun f => (trueGroups i).map f ((sc K i E).symm x)) (point_identity' K E g g' hg)
  exact (tg_comp i _ _ _).trans (h.trans ((tg_comp i _ _ _).symm.trans
    (congrArg ((trueGroups i).map (lmul K E g)) ((sc K i E).apply_symm_apply x))))

/-- **A strict coefficient class acts by the point-set left multiplication.** -/
theorem smul_cls (i : ℤ) {E : SymmetricSpectrum} (g : 𝟙_ SymmetricSpectrum ⟶ K) (x : hom K i E) :
    smul K i (cls g) x = (trueGroups i).map (lmul K E g) x := by
  obtain ⟨g', hg⟩ := liftQ K g
  unfold smul
  rw [toH0_cls K g g' hg, strictH_eq, repM_strict, ext_strict, Φ0_natural]
  unfold toH
  rw [AddEquiv.apply_symm_apply]
  exact final_step K i E g g' hg x

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
