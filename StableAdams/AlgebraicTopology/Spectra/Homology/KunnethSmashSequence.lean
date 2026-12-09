module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethNaturality
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Exactness
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeExactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Puppe sequence smashed with `QF` on the right is exact

* **`thetaR`**, **`thetaR_natural`**, **`coh_main`**: in any braided monoidal category,
  `θ_X = α ≫ M ◁ β_{N,X} : (M ⊗ N) ⊗ X ⟶ M ⊗ (X ⊗ N)` is natural and carries the boundary `eM` of `(M ⊗ N) ◁ δ`
  to the boundary of `M ◁ (δ ▷ N ≫ α)` (hexagons);
* **`tensor_exact_right`**: for cofibrant `M`, `N` and every map `h` of cofibrant spectra, `π_*([M] ⊗ (− ⊗ [N]))` of
  the actual Puppe sequence of `h` is exact at all three spots, with the boundary `bdryM (cofBdry h ▷ [N] ≫ α)`
  (from `tensor_exact` for `M ⊗ N` and `cofiberExactH`);
* **`efLes_target`**, **`efLes_cone`**, **`efLes_source`**: for `f : S ⟶ E`, the sequence
  `H(Q(QS) ⊗ QF) → H(Q(QE) ⊗ QF) → H(Q(C f) ⊗ QF) →D H(QS ⊗ QF) → H(QE ⊗ QF)` (mod `p`) is exact, with the maps
  induced by `Qf`, `incl f`, the boundary `δH f` and `f`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

section Coh

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- `θ_X : (M ⊗ N) ⊗ X ⟶ M ⊗ (X ⊗ N)`. -/
def thetaR (M N X : C) : (M ⊗ N) ⊗ X ⟶ M ⊗ (X ⊗ N) := (α_ M N X).hom ≫ M ◁ (β_ N X).hom

theorem thetaR_natural (M N : C) {X Y : C} (g : X ⟶ Y) :
    (M ⊗ N) ◁ g ≫ thetaR M N Y = thetaR M N X ≫ M ◁ (g ▷ N) := by
  unfold thetaR
  rw [associator_naturality_right_assoc]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    BraidedCategory.braiding_naturality_right]

theorem eM_natural_right' (M L : C) {X X' : C} (m : X ⟶ X') :
    M ◁ (L ◁ m) ≫ eM M L X' = eM M L X ≫ L ◁ (M ◁ m) := by
  unfold eM
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
  simp only [Category.assoc]

theorem coh_one (N : C) {L Z X : C} (δ : Z ⟶ L ⊗ X) :
    (β_ N Z).hom ≫ δ ▷ N ≫ (α_ L X N).hom = N ◁ δ ≫ eM N L X ≫ L ◁ (β_ N X).hom := by
  rw [← BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem coh_two (M N L X : C) :
    (α_ M N (L ⊗ X)).hom ≫ M ◁ eM N L X ≫ eM M L (N ⊗ X) = eM (M ⊗ N) L X ≫ L ◁ (α_ M N X).hom := by
  simp only [eM, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- **The boundary coherence of `θ`.** -/
theorem coh_main (M N : C) {L Z X : C} (δ : Z ⟶ L ⊗ X) :
    thetaR M N Z ≫ M ◁ (δ ▷ N ≫ (α_ L X N).hom) ≫ eM M L (X ⊗ N) =
      (M ⊗ N) ◁ δ ≫ eM (M ⊗ N) L X ≫ L ◁ thetaR M N X := by
  have h1 : M ◁ (β_ N Z).hom ≫ M ◁ (δ ▷ N ≫ (α_ L X N).hom) =
      M ◁ (N ◁ δ) ≫ M ◁ (eM N L X ≫ L ◁ (β_ N X).hom) := by
    rw [← MonoidalCategory.whiskerLeft_comp, coh_one, MonoidalCategory.whiskerLeft_comp]
  have h2 : M ◁ (eM N L X ≫ L ◁ (β_ N X).hom) ≫ eM M L (X ⊗ N) =
      M ◁ eM N L X ≫ eM M L (N ⊗ X) ≫ L ◁ (M ◁ (β_ N X).hom) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, eM_natural_right']
  have h3 : (α_ M N Z).hom ≫ M ◁ (N ◁ δ) = (M ⊗ N) ◁ δ ≫ (α_ M N (L ⊗ X)).hom :=
    (associator_naturality_right M N δ).symm
  calc thetaR M N Z ≫ M ◁ (δ ▷ N ≫ (α_ L X N).hom) ≫ eM M L (X ⊗ N)
      = (α_ M N Z).hom ≫ (M ◁ (β_ N Z).hom ≫ M ◁ (δ ▷ N ≫ (α_ L X N).hom)) ≫ eM M L (X ⊗ N) := by
        rw [thetaR]; simp only [Category.assoc]
    _ = ((α_ M N Z).hom ≫ M ◁ (N ◁ δ)) ≫ M ◁ (eM N L X ≫ L ◁ (β_ N X).hom) ≫ eM M L (X ⊗ N) := by
        rw [h1]; simp only [Category.assoc]
    _ = (M ⊗ N) ◁ δ ≫ ((α_ M N (L ⊗ X)).hom ≫ M ◁ eM N L X ≫ eM M L (N ⊗ X)) ≫ L ◁ (M ◁ (β_ N X).hom) := by
        rw [h3, h2]; simp only [Category.assoc]
    _ = (M ⊗ N) ◁ δ ≫ eM (M ⊗ N) L X ≫ L ◁ thetaR M N X := by
        rw [coh_two, thetaR, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]

end Coh

/-! ### The right-tensored Puppe sequence -/

section Right

variable (M N : CofSp)

/-- `[M ⊗ N] ⊗ X ≅ [M] ⊗ (X ⊗ [N])`. -/
def thIso (X : Ho.H) : ob (M ⊗ N) ⊗ X ≅ ob M ⊗ (X ⊗ ob N) :=
  whiskerRightIso (μI M N).symm X ≪≫ α_ (ob M) (ob N) X ≪≫ whiskerLeftIso (ob M) (β_ (ob N) X)

theorem thIso_hom (X : Ho.H) : (thIso M N X).hom = (μI M N).inv ▷ X ≫ thetaR (ob M) (ob N) X := rfl

theorem thIso_natural {X Y : Ho.H} (g : X ⟶ Y) :
    ob (M ⊗ N) ◁ g ≫ (thIso M N Y).hom = (thIso M N X).hom ≫ ob M ◁ (g ▷ ob N) := by
  rw [thIso_hom, thIso_hom, whisker_exchange_assoc, thetaR_natural]
  simp only [Category.assoc]

theorem thIso_bdry_hom {L Z X : Ho.H} (δ : Z ⟶ L ⊗ X) :
    (thIso M N Z).hom ≫ ob M ◁ (δ ▷ ob N ≫ (α_ L X (ob N)).hom) ≫ eM (ob M) L (X ⊗ ob N) =
      (ob (M ⊗ N) ◁ δ ≫ eM (ob (M ⊗ N)) L X) ≫ L ◁ (thIso M N X).hom := by
  rw [thIso_hom, Category.assoc, coh_main, ← whisker_exchange_assoc, ← Category.assoc ((μI M N).inv ▷ (L ⊗ X)),
    eM_natural_left, thIso_hom, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

theorem thIso_bdry (q : ℤ) {Z X : Ho.H} (δ : Z ⟶ hoD.L ⊗ X) (z : piH (q + 1) (ob (M ⊗ N) ⊗ Z)) :
    bdryM q (ob M) (δ ▷ ob N ≫ (α_ hoD.L X (ob N)).hom) (pmap (q + 1) (thIso M N Z).hom z) =
      pmap q (thIso M N X).hom (bdryM q (ob (M ⊗ N)) δ z) := by
  unfold bdryM
  rw [← bdry_pre, ← bdry_natural]
  congr 1
  simpa only [Category.assoc] using thIso_bdry_hom M N δ

theorem pmap_thIso_inv_bij (q : ℤ) (X : Ho.H) : Function.Bijective (pmap q (thIso M N X).inv) :=
  pmap_iso_bijective q (thIso M N X).symm

theorem thIso_inv_natural (q : ℤ) {X Y : Ho.H} (g : X ⟶ Y) (w : piH q (ob M ⊗ (X ⊗ ob N))) :
    pmap q (ob (M ⊗ N) ◁ g) (pmap q (thIso M N X).inv w) =
      pmap q (thIso M N Y).inv (pmap q (ob M ◁ (g ▷ ob N)) w) := by
  have hm : (thIso M N X).inv ≫ ob (M ⊗ N) ◁ g = ob M ◁ (g ▷ ob N) ≫ (thIso M N Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← thIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← pmap_comp, ← pmap_comp, hm]

theorem thIso_inv_bdry (q : ℤ) {Z X : Ho.H} (δ : Z ⟶ hoD.L ⊗ X) (w : piH (q + 1) (ob M ⊗ (Z ⊗ ob N))) :
    bdryM q (ob (M ⊗ N)) δ (pmap (q + 1) (thIso M N Z).inv w) =
      pmap q (thIso M N X).inv (bdryM q (ob M) (δ ▷ ob N ≫ (α_ hoD.L X (ob N)).hom) w) := by
  have e := thIso_bdry M N q δ (pmap (q + 1) (thIso M N Z).inv w)
  rw [← pmap_comp, Iso.inv_hom_id, pmap_id] at e
  rw [e, ← pmap_comp, Iso.hom_inv_id, pmap_id]

/-- **The Puppe sequence tensored with `[M]` on the left and `[N]` on the right is exact.** -/
theorem tensor_exact_right {A B : CofSp} (h : A.obj ⟶ B.obj) (q : ℤ) :
    Function.Exact (pmap q (ob M ◁ (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h) ▷ ob N)))
        (pmap q (ob M ◁ (cofibrantToMonoidalHo.map (baseC h) ▷ ob N))) ∧
      Function.Exact (pmap (q + 1) (ob M ◁ (cofibrantToMonoidalHo.map (baseC h) ▷ ob N)))
        (bdryM q (ob M) (cofBdry h ▷ ob N ≫ (α_ hoD.L (ob A) (ob N)).hom)) ∧
      Function.Exact (bdryM q (ob M) (cofBdry h ▷ ob N ≫ (α_ hoD.L (ob A) (ob N)).hom))
        (pmap q (ob M ◁ (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h) ▷ ob N))) := by
  obtain ⟨e1, e2, e3⟩ := tensor_exact (M ⊗ N) cofiberExactH h q
  refine ⟨?_, ?_, ?_⟩
  · refine exact_transfer' (pmap q (thIso M N (ob A)).inv) (pmap q (thIso M N (ob B)).inv)
      (pmap q (thIso M N (ob (cofC h))).inv) (pmap_thIso_inv_bij M N q _).2 (pmap_thIso_inv_bij M N q _)
      (pmap_thIso_inv_bij M N q _).1 (map_zero _) (fun x => thIso_inv_natural M N q _ x)
      (fun y => thIso_inv_natural M N q _ y) e1
  · refine exact_transfer' (pmap (q + 1) (thIso M N (ob B)).inv) (pmap (q + 1) (thIso M N (ob (cofC h))).inv)
      (pmap q (thIso M N (ob A)).inv) (pmap_thIso_inv_bij M N _ _).2 (pmap_thIso_inv_bij M N _ _)
      (pmap_thIso_inv_bij M N q _).1 (map_zero _) (fun x => thIso_inv_natural M N _ _ x)
      (fun y => thIso_inv_bdry M N q _ y) e2
  · refine exact_transfer' (pmap (q + 1) (thIso M N (ob (cofC h))).inv) (pmap q (thIso M N (ob A)).inv)
      (pmap q (thIso M N (ob B)).inv) (pmap_thIso_inv_bij M N _ _).2 (pmap_thIso_inv_bij M N q _)
      (pmap_thIso_inv_bij M N q _).1 (map_zero _) (fun x => thIso_inv_bdry M N q _ x)
      (fun y => thIso_inv_natural M N q _ y) e3

end Right

/-! ### The Künneth targets along the long exact sequence of a map -/

section Les

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-- The `H`-map of a map of spectra. -/
abbrev G {X Y : SymmetricSpectrum} (g : X ⟶ Y) : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y) :=
  cofibrantToMonoidalHo.map (Hom.qmap g)

variable {S E : SymmetricSpectrum} (f : S ⟶ E) (F : SymmetricSpectrum)

/-- `[Q(QX)] ≅ [QX]` along the replacement arrow. -/
def uQ (X : SymmetricSpectrum) : ob (Hom.Kq (cofRep.obj X)) ≅ ob (Hom.Kq X) :=
  isoOfW (X := Hom.Kq (cofRep.obj X)) (Y := Hom.Kq X) (cofRepπ.app (cofRep.obj X)) (q_WOmega _)

/-- `[Q(C f)] ≅ [C(Qf)]` along the replacement arrow. -/
def uC : ob (Hom.Kq (qcof f)) ≅ ob (cofC (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f)) :=
  isoOfW (X := Hom.Kq (qcof f)) (Y := cofC (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f)) (cofRepπ.app (qcof f))
    (q_WOmega _)

theorem δH_eq : δH f = (uC f).hom ≫ cofBdry (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f) := rfl

theorem sqA : G (cofRep.map f) ≫ (uQ E).hom = (uQ S).hom ≫ G f := by
  simp only [G, uQ, isoOfW, asIso_hom, ← Functor.map_comp, Hom.cofHom_comp]
  congr 2
  exact cofRepπ.naturality (cofRep.map f)

theorem sqB : G (incl f) ≫ (uC f).hom = (uQ E).hom ≫
    cofibrantToMonoidalHo.map (baseC (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f)) := by
  simp only [G, uQ, uC, isoOfW, asIso_hom, ← Functor.map_comp, Hom.cofHom_comp]
  congr 2
  exact cofRepπ.naturality (incl f)

/-- `ρ` followed by an `H`-isomorphism `[QX] ≅ Y` in the middle factor. -/
def rhoU (n : ℤ) {X : SymmetricSpectrum} {Y : Ho.H} (u : ob (Hom.Kq X) ≅ Y) :
    H k n (Hom.EF X F) → piH n (ob (Hom.Kq (HA k)) ⊗ (Y ⊗ ob (Hom.Kq F))) :=
  fun z => pmap n (ob (Hom.Kq (HA k)) ◁ (u.hom ▷ ob (Hom.Kq F))) (rhoE k n X F z)

theorem rhoU_bijective (n : ℤ) {X : SymmetricSpectrum} {Y : Ho.H} (u : ob (Hom.Kq X) ≅ Y) :
    Function.Bijective (rhoU p F n u) :=
  (pmap_iso_bijective n (whiskerLeftIso _ (whiskerRightIso u _))).comp (rhoE k n X F).bijective

theorem rhoU_hEF (n : ℤ) {X X' : SymmetricSpectrum} {Y Y' : Ho.H} (u : ob (Hom.Kq X) ≅ Y)
    (u' : ob (Hom.Kq X') ≅ Y') (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq X')) (ψ : Y ⟶ Y') (sq : φ ≫ u'.hom = u.hom ≫ ψ)
    (z : H k n (Hom.EF X F)) :
    pmap n (ob (Hom.Kq (HA k)) ◁ (ψ ▷ ob (Hom.Kq F))) (rhoU p F n u z) = rhoU p F n u' (hEF p n F φ z) := by
  have hm : ob (Hom.Kq (HA k)) ◁ (u.hom ▷ ob (Hom.Kq F)) ≫ ob (Hom.Kq (HA k)) ◁ (ψ ▷ ob (Hom.Kq F)) =
      ob (Hom.Kq (HA k)) ◁ (φ ▷ ob (Hom.Kq F)) ≫ ob (Hom.Kq (HA k)) ◁ (u'.hom ▷ ob (Hom.Kq F)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
      ← comp_whiskerRight, sq]
  unfold rhoU
  rw [rho_hEF, ← pmap_comp, ← pmap_comp, hm]

theorem rhoU_Dbdry (b : ℤ) (z : H k (b + 1) (Hom.EF (qcof f) F)) :
    bdryM b (ob (Hom.Kq (HA k))) (cofBdry (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f) ▷ ob (Hom.Kq F) ≫
        (α_ hoD.L (ob (Hom.Kq S)) (ob (Hom.Kq F))).hom) (rhoU p F (b + 1) (uC f) z) =
      rhoE k b S F (Dbdry p b F (δH f) z) := by
  rw [rho_Dbdry, δH_eq, comp_whiskerRight, Category.assoc, bdryM_pre b _ ((uC f).hom ▷ ob (Hom.Kq F))]
  rfl

theorem rhoE_hEF (n : ℤ) {X X' : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq X')) (z : H k n (Hom.EF X F)) :
    pmap n (ob (Hom.Kq (HA k)) ◁ (φ ▷ ob (Hom.Kq F))) (rhoE k n X F z) = rhoE k n X' F (hEF p n F φ z) :=
  (rho_hEF p n F φ z).symm

/-- **Exactness at `H(Q(QE) ⊗ QF)`.** -/
theorem efLes_target (n : ℤ) :
    Function.Exact (hEF p n F (G (cofRep.map f))) (hEF p n F (G (incl f))) := by
  have T := (tensor_exact_right (Hom.Kq (HA k)) (Hom.Kq F) (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f) n).1
  refine exact_transfer' (rhoU p F n (uQ S)) (rhoU p F n (uQ E)) (rhoU p F n (uC f))
    (rhoU_bijective p F n _).2 (rhoU_bijective p F n _) (rhoU_bijective p F n _).1 ?_ (fun x => ?_) (fun y => ?_) T
  · unfold rhoU; rw [map_zero, map_zero]
  · exact rhoU_hEF p F n _ _ _ _ (sqA f) x
  · exact rhoU_hEF p F n _ _ _ _ (sqB f) y

/-- **Exactness at `H(Q(C f) ⊗ QF)`.** -/
theorem efLes_cone (b : ℤ) :
    Function.Exact (hEF p (b + 1) F (G (incl f))) (Dbdry p b F (δH f)) := by
  have T := (tensor_exact_right (Hom.Kq (HA k)) (Hom.Kq F) (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f) b).2.1
  refine exact_transfer' (rhoU p F (b + 1) (uQ E)) (rhoU p F (b + 1) (uC f)) (rhoE k b S F)
    (rhoU_bijective p F _ _).2 (rhoU_bijective p F _ _) (rhoE k b S F).injective (map_zero _) (fun x => ?_)
    (fun y => ?_) T
  · exact rhoU_hEF p F _ _ _ _ _ (sqB f) x
  · exact rhoU_Dbdry p f F b y

/-- **Exactness at `H(QS ⊗ QF)`.** -/
theorem efLes_source (b : ℤ) :
    Function.Exact (Dbdry p b F (δH f)) (hEF p b F (G f)) := by
  have T := (tensor_exact_right (Hom.Kq (HA k)) (Hom.Kq F) (A := Hom.Kq S) (B := Hom.Kq E) (cofRep.map f) b).2.2
  refine exact_transfer' (rhoU p F (b + 1) (uC f)) (rhoE k b S F) (rhoE k b E F)
    (rhoU_bijective p F _ _).2 (rhoE k b S F).bijective (rhoE k b E F).injective (map_zero _) (fun x => ?_)
    (fun y => ?_) T
  · exact rhoU_Dbdry p f F b x
  · exact rhoE_hEF p F b _ y

end Les

end StableAdams.ConnectiveComplexKTheory.FieldKun
