module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.ShiftMapTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.EnrichedAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.EnrichedAdjunctionNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Map(λ_n, E)` is the adjoint structure map

* `lam_eq`: `λ_n = F_{n+1}(C ≅ C ∧ S⁰ → C^{∧1} ∧ S⁰) ≫ shP n S⁰` (the free shift map).
* `unitHomIso X : Map_*(S⁰, X) ≅ X` (evaluation at the non-basepoint), with
  `leftUnitor_inv_uncurry`.
* **`lam_map`**: under the enriched free adjunctions `Map(F_{n+1}C, E) ≅ Map_*(C, E_{n+1})` and
  `Map(F_nS⁰, E) ≅ Map_*(S⁰, E_n) ≅ E_n` (`freeMapIso`), restriction along `λ_n` is the adjoint
  structure map `adjStruct E n : E_n → Ωs E_{n+1}`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed

set_option linter.style.haveILetI false

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- `C ≅ C ∧ S⁰ → C^{∧1} ∧ S⁰`. -/
noncomputable abbrev tau : PointedSSet.circle ⟶ Sph 1 ⊗ 𝟙_ PointedSSet.{0} :=
  (ρ_ PointedSSet.circle).inv ≫ t1 ▷ 𝟙_ PointedSSet.{0}

/-- `λ_n` is the free shift map after `F_{n+1}(τ)`. -/
theorem lam_eq (n : ℕ) :
    lam n = (freeSpectrum (n + 1)).map tau ≫ VEnr.shP n (𝟙_ PointedSSet.{0}) := by
  apply ((freeSpectrumAdj (n + 1)).homEquiv _ _).injective
  rw [lam, Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left, VEnr.homEquiv_shP,
    structCoord, VEnr.shAdj, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rfl

/-- `Map_*(S⁰, X) ≅ X`. -/
noncomputable def unitHomIso (X : PointedSSet.{0}) : (ihom (𝟙_ PointedSSet.{0})).obj X ≅ X where
  hom := (λ_ _).inv ≫ (ihom.ev _).app X
  inv := curry (λ_ X).hom
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, leftUnitor_naturality, Iso.hom_inv_id_assoc,
      uncurry_id_eq_ev]
  inv_hom_id := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
      whiskerLeft_curry_ihom_ev_app, Iso.inv_hom_id]

lemma unitHomIso_hom (X : PointedSSet.{0}) :
    (unitHomIso X).hom = (λ_ _).inv ≫ (ihom.ev _).app X := rfl

lemma leftUnitor_inv_uncurry {K X : PointedSSet.{0}} (m : K ⟶ (ihom (𝟙_ PointedSSet.{0})).obj X) :
    (λ_ K).inv ≫ uncurry m = m ≫ (unitHomIso X).hom := by
  rw [uncurry_eq, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc, unitHomIso_hom]

lemma unitHomIso_natural {X Y : PointedSSet.{0}} (f : X ⟶ Y) :
    (ihom (𝟙_ PointedSSet.{0})).map f ≫ (unitHomIso Y).hom = (unitHomIso X).hom ≫ f := by
  rw [unitHomIso_hom, unitHomIso_hom, ← Category.assoc, leftUnitor_inv_naturality,
    Category.assoc, ihom.ev_naturality, Category.assoc]

/-! ### The free adjunction in the `MapG` vocabulary -/

/-- An isomorphism out of `spTensorK X`, read as one out of `TK X` (definitionally equal functors;
stated for a variable `X`, so no unfolding of concrete spectra is ever needed). -/
noncomputable def eGen (X : SymmetricSpectrum) {G : PointedSSet.{0} ⥤ SymmetricSpectrum}
    (e : spTensorK X ≅ G) : TK.obj X ≅ G := e

/-- A map `F'(A' ∧ K) ⟶ F(A ∧ K)` read between the composite functors (stated for variable
functors). -/
noncomputable def compHom (F F' : PointedSSet.{0} ⥤ SymmetricSpectrum) (A A' K : PointedSSet.{0})
    (ψ : F'.obj (A' ⊗ K) ⟶ F.obj (A ⊗ K)) :
    (tensorLeft A' ⋙ F').obj K ⟶ (tensorLeft A ⋙ F).obj K := ψ

/-- Transfer of a square from the `▷` vocabulary to the `TK` vocabulary (variable objects). -/
lemma eGen_comm {X X' : SymmetricSpectrum} (f : X' ⟶ X) {F F' : PointedSSet.{0} ⥤ SymmetricSpectrum}
    {A A' : PointedSSet.{0}} (e : spTensorK X ≅ tensorLeft A ⋙ F)
    (e' : spTensorK X' ≅ tensorLeft A' ⋙ F') (K : PointedSSet.{0})
    (σ : X ⊗ (freeSpectrum 0).obj K ⟶ F.obj (A ⊗ K)) (hσ : e.hom.app K = σ)
    (σ' : X' ⊗ (freeSpectrum 0).obj K ⟶ F'.obj (A' ⊗ K)) (hσ' : e'.hom.app K = σ')
    (ψ : F'.obj (A' ⊗ K) ⟶ F.obj (A ⊗ K)) (h : f ▷ (freeSpectrum 0).obj K ≫ σ = σ' ≫ ψ) :
    (TK.map f).app K ≫ (eGen X e).hom.app K =
      (eGen X' e').hom.app K ≫ compHom F F' A A' K ψ := by
  change f ▷ (freeSpectrum 0).obj K ≫ e.hom.app K = e'.hom.app K ≫ ψ
  rw [hσ, hσ', h]
  rfl

/-- The adjunction step after the free shift (variable functors). -/
lemma compHom_homEquiv {F F' : PointedSSet.{0} ⥤ SymmetricSpectrum} {G G' : SymmetricSpectrum ⥤ PointedSSet.{0}}
    (adj : F ⊣ G) (adj' : F' ⊣ G') {A A' K B : PointedSSet.{0}} {E : SymmetricSpectrum}
    (ψ₁ : A' ⊗ K ⟶ B) (ψ₂ : F'.obj B ⟶ F.obj (A ⊗ K)) (k : A ⊗ K ⟶ G.obj E)
    (k' : A' ⊗ K ⟶ G'.obj E)
    (h : ψ₁ ≫ adj'.homEquiv _ _ (ψ₂ ≫ (adj.homEquiv _ _).symm k) = k') :
    compHom F F' A A' K (F'.map ψ₁ ≫ ψ₂) ≫ (adj.homEquiv _ _).symm k =
      (adj'.homEquiv _ _).symm k' := by
  change (F'.map ψ₁ ≫ ψ₂) ≫ (adj.homEquiv _ _).symm k = (adj'.homEquiv _ _).symm k'
  apply (adj'.homEquiv _ _).injective
  rw [Category.assoc, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, h]

/-- `F_nA ⊗ F₀(-) ≅ F_n(A ∧ -)` in the `TK` vocabulary. -/
noncomputable def eFree (n : ℕ) (A : PointedSSet.{0}) :
    TK.obj ((freeSpectrum n).obj A) ≅ tensorLeft A ⋙ freeSpectrum n :=
  eGen _ (spTensorKFreeIsoN n A)

/-- `F_nA ⊗ F₀(-) ⊣ Map_*(A, ev_n -)`, with left adjoint `TK`. -/
noncomputable def adjG (n : ℕ) (A : PointedSSet.{0}) :
    TK.obj ((freeSpectrum n).obj A) ⊣ evSpectrum n ⋙ ihom A :=
  ((ihom.adjunction A).comp (freeSpectrumAdj n)).ofNatIsoLeft (eFree n A).symm

/-- **The enriched free adjunction** `Map(F_nA, E) ≅ Map_*(A, E_n)` for the mapping bifunctor
`MapG` (the same construction as `freeMapIso`). -/
noncomputable def phiG (n : ℕ) (A : PointedSSet.{0}) :
    MapG.obj (op ((freeSpectrum n).obj A)) ≅ evSpectrum n ⋙ ihom A :=
  Adjunction.rightAdjointUniq (mapAdj₂.adj _) (adjG n A)

lemma phiG_homEquiv (n : ℕ) (A K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : K ⟶ (MapG.obj (op ((freeSpectrum n).obj A))).obj E) :
    ((adjG n A).homEquiv K E).symm (f ≫ (phiG n A).hom.app E) =
      ((mapAdj₂.adj _).homEquiv K E).symm f := by
  rw [Adjunction.homEquiv_naturality_left_symm, phiG,
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, Adjunction.homEquiv_counit]

lemma adjG_homEquiv_symm (n : ℕ) (A K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (g : K ⟶ (ihom A).obj ((evSpectrum n).obj E)) :
    ((adjG n A).homEquiv K E).symm g =
      (eFree n A).hom.app K ≫ ((freeSpectrumAdj n).homEquiv _ _).symm (uncurry g) := by
  rw [adjG, ofNatIsoLeft_homEquiv_symm', Adjunction.comp_homEquiv, Iso.symm_inv]
  rfl

/-- The free shift identity, in the `▷` vocabulary. -/
lemma lam_freeSmash (n : ℕ) (K : PointedSSet.{0}) :
    lam n ▷ (freeSpectrum 0).obj K ≫ (freeSmashIso n (𝟙_ PointedSSet.{0}) K).hom =
      (freeSmashIso (n + 1) PointedSSet.circle K).hom ≫
        ((freeSpectrum (n + 1)).map (tau ▷ K ≫ (α_ (Sph 1) (𝟙_ PointedSSet.{0}) K).hom) ≫
          VEnr.shP n (𝟙_ PointedSSet.{0} ⊗ K)) := by
  rw [lam_eq, comp_whiskerRight, Category.assoc, VEnr.shP_freeSmashIso, ← Category.assoc,
    ← freeSmashIso_whiskerRight, Functor.map_comp]
  simp only [Category.assoc]

/-- The free shift identity in the `TK` vocabulary. -/
lemma lam_eFree (n : ℕ) (K : PointedSSet.{0}) :
    (TK.map (lam n)).app K ≫ (eFree n (𝟙_ PointedSSet.{0})).hom.app K =
      (eFree (n + 1) PointedSSet.circle).hom.app K ≫
        compHom (freeSpectrum n) (freeSpectrum (n + 1)) (𝟙_ PointedSSet.{0}) PointedSSet.circle K
          ((freeSpectrum (n + 1)).map (tau ▷ K ≫ (α_ (Sph 1) (𝟙_ PointedSSet.{0}) K).hom) ≫
            VEnr.shP n (𝟙_ PointedSSet.{0} ⊗ K)) :=
  eGen_comm (lam n) (spTensorKFreeIsoN n _) (spTensorKFreeIsoN (n + 1) _) K _ rfl _ rfl _
    (lam_freeSmash n K)

/-- Restriction along a map of spectra, on the tensor side (`MapG` vocabulary). -/
theorem mapAdj₂_homEquiv_symm_comp {X X' : SymmetricSpectrum} (f : X' ⟶ X) {K : PointedSSet.{0}}
    (E : SymmetricSpectrum) (g : K ⟶ (MapG.obj (op X)).obj E) :
    ((mapAdj₂.adj X').homEquiv K E).symm (g ≫ (MapG.map f.op).app E) =
      (TK.map f).app K ≫ ((mapAdj₂.adj X).homEquiv K E).symm g := by
  rw [Equiv.symm_apply_eq, ← ParametrizedAdjunction.homEquiv_eq,
    mapAdj₂.homEquiv_naturality_one, ParametrizedAdjunction.homEquiv_eq, Equiv.apply_symm_apply]

/-- The structure-map identity behind `lam_map`. -/
lemma tau_struct (E : SymmetricSpectrum) (n : ℕ) {K : PointedSSet.{0}}
    (m : K ⟶ (ihom (𝟙_ PointedSSet.{0})).obj ((evSpectrum n).obj E)) :
    (tau ▷ K ≫ (α_ (Sph 1) (𝟙_ PointedSSet.{0}) K).hom) ≫
        VEnr.shAdj n (𝟙_ PointedSSet.{0} ⊗ K) ≫
          (evSpectrum (n + 1)).map
            (((freeSpectrumAdj n).homEquiv (𝟙_ PointedSSet.{0} ⊗ K) E).symm (uncurry m)) =
      uncurry (m ≫ (unitHomIso _).hom ≫ adjStruct E n) := by
  have e1 : VEnr.shAdj n (𝟙_ PointedSSet.{0} ⊗ K) =
      Sph 1 ◁ (freeSpectrumAdj n).unit.app (𝟙_ PointedSSet.{0} ⊗ K) ≫
        sStr ((freeSpectrum n).obj (𝟙_ PointedSSet.{0} ⊗ K)) n := rfl
  have hnat : sStr ((freeSpectrum n).obj (𝟙_ PointedSSet.{0} ⊗ K)) n ≫
      (evSpectrum (n + 1)).map
        (((freeSpectrumAdj n).homEquiv (𝟙_ PointedSSet.{0} ⊗ K) E).symm (uncurry m)) =
        Sph 1 ◁ (evSpectrum n).map
          (((freeSpectrumAdj n).homEquiv (𝟙_ PointedSSet.{0} ⊗ K) E).symm (uncurry m)) ≫
          sStr E n :=
    seqStructure_natural (((freeSpectrumAdj n).homEquiv (𝟙_ PointedSSet.{0} ⊗ K) E).symm
      (uncurry m)) n
  have hu : (freeSpectrumAdj n).unit.app (𝟙_ PointedSSet.{0} ⊗ K) ≫ (evSpectrum n).map
      (((freeSpectrumAdj n).homEquiv (𝟙_ PointedSSet.{0} ⊗ K) E).symm (uncurry m)) =
        uncurry m := by
    have h := (freeSpectrumAdj n).homEquiv_unit (𝟙_ PointedSSet.{0} ⊗ K) E
      (((freeSpectrumAdj n).homEquiv (𝟙_ PointedSSet.{0} ⊗ K) E).symm (uncurry m))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have key : tau ▷ K ≫ (α_ (Sph 1) (𝟙_ PointedSSet.{0}) K).hom ≫ Sph 1 ◁ uncurry m =
      PointedSSet.circle ◁ (m ≫ (unitHomIso _).hom) ≫ t1 ▷ _ := by
    rw [tau, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      ← whisker_exchange, ← Category.assoc, triangle_assoc_comp_right_inv, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, leftUnitor_inv_uncurry]
  rw [e1]
  simp only [Category.assoc]
  rw [hnat, ← Category.assoc (Sph 1 ◁ _), ← MonoidalCategory.whiskerLeft_comp, hu,
    uncurry_natural_left, adjStruct, uncurry_natural_left, uncurry_curry, circStruct,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% key]

/-- **Restriction along `λ_n` is the adjoint structure map** (under `phiG`). -/
theorem lam_map (E : SymmetricSpectrum) (n : ℕ) :
    (MapG.map (lam n).op).app E ≫ (phiG (n + 1) PointedSSet.circle).hom.app E =
      (phiG n (𝟙_ PointedSSet.{0})).hom.app E ≫ (unitHomIso _).hom ≫ adjStruct E n := by
  apply ((adjG (n + 1) PointedSSet.circle).homEquiv _ E).symm.injective
  rw [phiG_homEquiv, ← Category.id_comp ((MapG.map (lam n).op).app E),
    mapAdj₂_homEquiv_symm_comp, ← phiG_homEquiv n, Category.id_comp,
    adjG_homEquiv_symm, adjG_homEquiv_symm, ← Category.assoc, lam_eFree]
  simp only [Category.assoc]
  congr 1
  refine compHom_homEquiv (freeSpectrumAdj n) (freeSpectrumAdj (n + 1)) _ _ _ _ ?_
  rw [Adjunction.homEquiv_naturality_right, VEnr.homEquiv_shP]
  exact tau_struct E n _

end StableAdams.SectionedFibrationClassification.SymStab
