module

public import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.StageSphere
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.HomotopyCategory.CofibrantComparison
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.InvertibleObject
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.DegreeZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere family in the monoidal stable homotopy category, and its representability

In `SpectralMonoidalHo` (`H`), with `[X] = cofibrantToMonoidalHo X`:

* `L = [F₀S¹]`, `L' = [F₁S⁰]`, `e : L' ⊗ L ≅ 𝟙` from the stable equivalence `sphShift 1`, `c = β ≫ e`;
  **`hoD : InvData H`**;
* `posIso n : S n ≅ [F₀Sⁿ]`, `negIso n : L'^{⊗n} ≅ [F_n S⁰]` (`freeFreeIso`, `freeZeroUnitIso`) and
  **`sphIso q : S q ≅ [sph q]`** (`lamKIter` for `q ≤ 1`);
* **`repM q X : (S q ⟶ X) ≃ π_q(X)`** for every `X : H` (`π_q = trueGroupsLoc q` after the comparison
  `monoidalHoToSymHo`), through `sphRep`; **`repM_comp`**: natural in every morphism of `H`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.GammaSpaceHomotopyTheory.Spectrum (stableN0 stableS0)

attribute [local instance] stableModelStructure

/-- The monoidal stable homotopy category. -/
abbrev H : Type _ := SpectralMonoidalHo

/-- The image of a cofibrant spectrum. -/
abbrev ob (X : CofSp) : H := cofibrantToMonoidalHo.obj X

/-- A free spectrum as a cofibrant spectrum. -/
abbrev Fc (n : ℕ) (K : PointedSSet.{0}) : CofSp := ⟨(freeSpectrum n).obj K, free_cof_initial n K⟩

/-- An isomorphism of cofibrant spectra from one of underlying spectra. -/
def cofIso {X Y : CofSp} (e : X.obj ≅ Y.obj) : X ≅ Y := (ObjectProperty.fullyFaithfulι IsCof).preimageIso e

/-- A stable equivalence of cofibrant spectra becomes an isomorphism. -/
theorem isIso_of_hom {X Y : CofSp} (f : X ⟶ Y) (hf : WOmega f.hom) : IsIso (cofibrantToMonoidalHo.map f) :=
  cofibrantToMonoidalHo_inverts f hf

/-- The cofibrant-spectra morphism of a map of underlying spectra. -/
def cofHom {X Y : CofSp} (f : X.obj ⟶ Y.obj) : X ⟶ Y := (ObjectProperty.fullyFaithfulι IsCof).preimage f

def isoOfW {X Y : CofSp} (f : X.obj ⟶ Y.obj) (hf : WOmega f) : ob X ≅ ob Y :=
  haveI := isIso_of_hom (cofHom f) hf
  asIso (cofibrantToMonoidalHo.map (cofHom f))

/-- `μ`. -/
abbrev μI (X Y : CofSp) : ob X ⊗ ob Y ≅ ob (X ⊗ Y) := Functor.Monoidal.μIso cofibrantToMonoidalHo X Y

/-- `[F₀S⁰] ≅ 𝟙`. -/
def unitIso : ob (Fc 0 (𝟙_ PointedSSet.{0})) ≅ 𝟙_ H :=
  cofibrantToMonoidalHo.mapIso (cofIso freeZeroUnitIso) ≪≫ (Functor.Monoidal.εIso cofibrantToMonoidalHo).symm

/-- `L = [F₀S¹]`. -/
abbrev L : H := ob (Fc 0 (sphK 1 (𝟙_ PointedSSet.{0})))

/-- `L' = [F₁S⁰]`. -/
abbrev L' : H := ob (Fc 1 (𝟙_ PointedSSet.{0}))

/-- `e : L' ⊗ L ≅ 𝟙`, from the stable equivalence `sphShift 1`. -/
def eI : L' ⊗ L ≅ 𝟙_ H :=
  μI _ _ ≪≫ isoOfW (X := Fc 1 (𝟙_ PointedSSet.{0}) ⊗ Fc 0 (sphK 1 (𝟙_ PointedSSet.{0}))) (Y := 𝟙_ CofSp)
    (sphShift 1) (sphShift_WOmega 1) ≪≫ (Functor.Monoidal.εIso cofibrantToMonoidalHo).symm

/-- **The invertible object `[F₀S¹]`.** -/
def hoD : InvData H := ⟨L, L', eI, (β_ L L') ≪≫ eI⟩

/-- Transport along equalities of free-spectrum data. -/
def castIso {a b : ℕ} {K K' : PointedSSet.{0}} (h1 : a = b) (h2 : K = K') : ob (Fc a K) ≅ ob (Fc b K') := by
  subst h1; subst h2; exact Iso.refl _

/-- `S n ≅ [F₀Sⁿ]`. -/
def posIso : (n : ℕ) → (hoD.S n ≅ ob (Fc 0 (sphK n (𝟙_ PointedSSet.{0}))))
  | 0 => unitIso.symm
  | n + 1 => whiskerLeftIso L (posIso n) ≪≫ μI _ _ ≪≫
      cofibrantToMonoidalHo.mapIso (cofIso (freeFreeIso 0 0 (sphK 1 (𝟙_ PointedSSet.{0})) (sphK n (𝟙_ PointedSSet.{0})) ≪≫
        (freeSpectrum (0 + 0)).mapIso (whiskerRightIso (ρ_ PointedSSet.circle) (sphK n (𝟙_ PointedSSet.{0})))))

/-- `L'^{⊗n} ≅ [F_n S⁰]`. -/
def negIso : (n : ℕ) → (InvData.pw L' n ≅ ob (Fc n (𝟙_ PointedSSet.{0})))
  | 0 => unitIso.symm
  | n + 1 => whiskerLeftIso L' (negIso n) ≪≫ μI _ _ ≪≫
      cofibrantToMonoidalHo.mapIso (cofIso (freeFreeIso 1 n (𝟙_ PointedSSet.{0}) (𝟙_ PointedSSet.{0}) ≪≫
        (freeSpectrum (1 + n)).mapIso (λ_ (𝟙_ PointedSSet.{0})) ≪≫ freeCast (by omega) _))

/-- `λ^k` as an isomorphism. -/
def lamIso (m k : ℕ) (K : PointedSSet.{0}) : ob (Fc (m + k) (sphK k K)) ≅ ob (Fc m K) :=
  isoOfW (X := Fc (m + k) (sphK k K)) (Y := Fc m K) (lamKIter m k K) (lamKIter_WOmega m k K)

theorem hN1 : stableN0 (1 : ℤ) = 0 + 1 := by decide
theorem hS1 : stableS0 (1 : ℤ) + 2 = 2 := by decide
theorem hNpos (n : ℕ) : 0 = stableN0 (Int.ofNat (n + 2)) := by
  simp only [stableN0, Int.ofNat_eq_natCast]; omega
theorem hSpos (n : ℕ) : n + 2 = stableS0 (Int.ofNat (n + 2)) + 2 := by
  simp only [stableS0, stableN0, Int.ofNat_eq_natCast]; omega
theorem hNneg (n : ℕ) : n + 1 + 2 = stableN0 (Int.negSucc n) := by
  simp only [stableN0, Int.negSucc_eq]; omega
theorem hSneg (n : ℕ) : 2 = stableS0 (Int.negSucc n) + 2 := by
  simp only [stableS0, stableN0, Int.negSucc_eq]; omega

/-- Degree zero through the stable equivalence `sphereW : F₂S² ⟶ 𝟙` (as in `sphereHomEquivTrue0`). -/
def sphIso0 : hoD.S 0 ≅ ob (Fc (stableN0 0) (sphK (stableS0 0 + 2) (𝟙_ PointedSSet.{0}))) :=
  Functor.Monoidal.εIso cofibrantToMonoidalHo ≪≫
    (isoOfW (X := Fc (stableN0 0) (sphK (stableS0 0 + 2) (𝟙_ PointedSSet.{0}))) (Y := 𝟙_ CofSp)
      sphereW sphereW_WOmega).symm

def sphIso1 : hoD.S 1 ≅ ob (Fc (stableN0 1) (sphK (stableS0 1 + 2) (𝟙_ PointedSSet.{0}))) :=
  posIso 1 ≪≫ (lamIso 0 1 _).symm ≪≫ castIso hN1.symm (congrArg (fun k => sphK k _) hS1.symm)

def sphIsoPos (n : ℕ) : hoD.S (Int.ofNat (n + 2)) ≅
    ob (Fc (stableN0 (Int.ofNat (n + 2))) (sphK (stableS0 (Int.ofNat (n + 2)) + 2) (𝟙_ PointedSSet.{0}))) :=
  posIso (n + 2) ≪≫ castIso (hNpos n) (congrArg (fun k => sphK k _) (hSpos n))

def sphIsoNeg (n : ℕ) : hoD.S (Int.negSucc n) ≅
    ob (Fc (stableN0 (Int.negSucc n)) (sphK (stableS0 (Int.negSucc n) + 2) (𝟙_ PointedSSet.{0}))) :=
  negIso (n + 1) ≪≫ (lamIso (n + 1) 2 _).symm ≪≫ castIso (hNneg n) (congrArg (fun k => sphK k _) (hSneg n))

/-- **The sphere family is represented by the stage spheres.** -/
def sphIso : (q : ℤ) → (hoD.S q ≅ ob (Fc (stableN0 q) (sphK (stableS0 q + 2) (𝟙_ PointedSSet.{0}))))
  | Int.ofNat 0 => sphIso0
  | Int.ofNat 1 => sphIso1
  | Int.ofNat (n + 2) => sphIsoPos n
  | Int.negSucc n => sphIsoNeg n

/-- The comparison functor to the stable homotopy category. -/
abbrev G : H ⥤ symStableHo := monoidalHoToSymHo

def GFF : G.FullyFaithful := spectralMonoidalComparison.fullyFaithfulFunctor

/-- `G [X] ≅ LS X`. -/
def facIso (X : CofSp) : G.obj (ob X) ≅ LS.obj X.obj :=
  (Localization.fac cofInclusionToHo cofInclusionToHo_inverts cofibrantToMonoidalHo).app X

/-- **Representability of the true groups by the sphere family in `H`.** -/
def repM (q : ℤ) (Y : H) : (hoD.S q ⟶ Y) ≃ ((trueGroupsLoc q).obj (G.obj Y) : Type) :=
  ((sphIso q).homCongr (Iso.refl Y)).trans (GFF.homEquiv.trans
    (((facIso _).homCongr (Iso.refl _)).trans (sphRep q (G.obj Y).as.obj)))

/-- **Naturality of `repM`.** -/
theorem repM_comp (q : ℤ) {Y Y' : H} (φ : hoD.S q ⟶ Y) (ψ : Y ⟶ Y') :
    repM q Y' (φ ≫ ψ) = (trueGroupsLoc q).map (G.map ψ) (repM q Y φ) := by
  simp only [repM, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  have e : (facIso _).inv ≫ GFF.homEquiv ((sphIso q).inv ≫ φ ≫ ψ) =
      ((facIso _).inv ≫ GFF.homEquiv ((sphIso q).inv ≫ φ)) ≫ G.map ψ := by
    simp [Functor.FullyFaithful.homEquiv_apply]
  rw [e]
  exact sphRep_comp q _ _

theorem facIso_inv_natural {A B : CofSp} (f : A.obj ⟶ B.obj) :
    (facIso A).inv ≫ G.map (cofibrantToMonoidalHo.map (cofHom f)) = LS.map f ≫ (facIso B).inv := by
  have h := (Localization.fac cofInclusionToHo cofInclusionToHo_inverts cofibrantToMonoidalHo).inv.naturality
    (cofHom f)
  simp only [Functor.comp_map] at h
  have hf : (cofHom f : A ⟶ B).hom = f := (ObjectProperty.fullyFaithfulι IsCof).map_preimage f
  have h' := h.symm
  simp only [ObjectProperty.ι_map, hf] at h'
  exact h'

/-- **In degree zero, `repM` is `sphereHomEquivTrue0`.** -/
theorem repM0_eq (Y : H) (φ : hoD.S 0 ⟶ Y) :
    repM 0 Y φ = sphereHomEquivTrue0 (G.obj Y).as.obj
      ((facIso (𝟙_ CofSp)).inv ≫ G.map ((Functor.Monoidal.εIso cofibrantToMonoidalHo).inv ≫ φ)) := by
  have e1 : (sphIso 0).inv = cofibrantToMonoidalHo.map (cofHom sphereW) ≫
      (Functor.Monoidal.εIso cofibrantToMonoidalHo).inv := rfl
  have e2 : sphereHomEquivTrue0 (G.obj Y).as.obj
      ((facIso (𝟙_ CofSp)).inv ≫ G.map ((Functor.Monoidal.εIso cofibrantToMonoidalHo).inv ≫ φ)) =
      sphRep 0 (G.obj Y).as.obj (LS.map sphereW ≫
        (facIso (𝟙_ CofSp)).inv ≫ G.map ((Functor.Monoidal.εIso cofibrantToMonoidalHo).inv ≫ φ)) :=
    sphere0_eq _ _
  rw [e2]
  unfold repM
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  congr 1
  rw [e1, Category.assoc, Functor.FullyFaithful.homEquiv_apply, Functor.map_comp, ← Category.assoc,
    facIso_inv_natural, Category.assoc]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
