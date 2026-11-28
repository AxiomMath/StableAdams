module

import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.TensorHomEquiv
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.RightUnitor
import Std.Internal.Order.Automation

@[expose] public section

/-!
# Vertices of the enriched `V ⊣ U`

Models: `V = forgetSeqLeft`,
`U = forgetSeq` between the retained strict sequential spectra `StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}` and the
symmetric spectra `SymmetricSpectrum` adapted from Tau Ceti (universe zero).

* `u0 : S⁰ ≅ plusP Δ[0]` (`Δ[0]₊` is `S⁰` in `PointedSSet`), `e₀ : 𝕊 ≅ F₀(Δ[0]₊)`
  (`freeZeroUnitIso` and `F₀ u0`);
* `tX X : X ⟶ X ⊗ Δ[0]` (`a ↦ a ∧ *`);
* `kap_unit`: `L_n(A ≅ A ∧ Δ[0]₊)` against `kap n A Δ[0]` is the genuine right unitor followed by
  `e₀` (from `freeSmashIso_inv_unitor`);
* **`forgetSeqAdj_homEquiv_unitor`**: for `g : VX ∧_𝕊 F₀(Δ[0]₊) ⟶ Z`, the adjoint under
  `forgetSeqAdj` of `(ρ_ VX)⁻¹ ≫ (VX ◁ e₀) ≫ g` is `tX X ≫ vTensorEquiv X Δ[0] Z g`.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed Opposite Simplicial

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

namespace VEnr

/-- The unique simplex of `Δ[0]` in each degree. -/
abbrev v0 (k : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{0}).obj k := SSet.stdSimplex.const 0 0 k

lemma v0_eq (k : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{0}).obj k) : x = v0 k :=
  SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- `A ⟶ A ∧ Δ[0]₊`, `a ↦ a ∧ *`. -/
def tA (A : PtSSet.{0}) : A ⟶ PtSSet.smash A (PtSSet.plus.obj Δ[0]) where
  app k := ⟨fun a => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk a (some (v0 k)),
    StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_point_left _⟩
  naturality _ l θ := Pointed.Hom.ext (funext fun a =>
    congrArg (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk (Y := (PtSSet.plus.obj Δ[0]).obj l) ((A.map θ).toFun a))
      (congrArg some (v0_eq l _).symm))

lemma tA_app (A : PtSSet.{0}) (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    ((tA A).app k).toFun a = StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk a (some (v0 k)) := rfl

/-- `X ⟶ X ⊗ Δ[0]`. -/
def tX (X : Spectrum.{0}) : X ⟶ Spectrum.tensor X Δ[0] :=
  ⟨fun n => tA (X.E n), fun _ =>
    NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun _ _ => rfl⟩

lemma tX_f (X : Spectrum.{0}) (n : ℕ) : (tX X).f n = tA (X.E n) := rfl

/-- The levels of `S⁰ ≅ Δ[0]₊`. -/
def u0Equiv (k : SimplexCategoryᵒᵖ) :
    (𝟙_ PointedSSet.{0}).right.obj k ≃ (plusP Δ[0]).right.obj k where
  toFun o := (Option.map (fun _ => v0 k) (o : Option PUnit.{1}) : Option ((Δ[0] : SSet.{0}).obj k))
  invFun o := (Option.map (fun _ => PUnit.unit) (o : Option ((Δ[0] : SSet.{0}).obj k)) :
    Option PUnit.{1})
  left_inv o := by
    rcases (o : Option PUnit.{1}) with _ | ⟨⟨⟩⟩ <;> rfl
  right_inv o := by
    rcases (o : Option ((Δ[0] : SSet.{0}).obj k)) with _ | x
    · rfl
    · exact congrArg some (v0_eq k x).symm

/-- **`S⁰ ≅ Δ[0]₊`** in `PointedSSet`. -/
noncomputable def u0 : 𝟙_ PointedSSet.{0} ≅ plusP Δ[0] :=
  Under.isoMk (NatIso.ofComponents (fun k => (u0Equiv k).toIso) (fun {k l} θ => by
    ext o
    rcases (o : Option PUnit.{1}) with _ | ⟨⟨⟩⟩
    · rfl
    · exact congrArg some (v0_eq l _))) (by
    ext k x
    rfl)

lemma u0_hom_app_some (k : SimplexCategoryᵒᵖ) :
    u0.hom.right.app k (PointedSSet.tensorUnitSimplex k) = (some (v0 k) : Option _) := rfl

/-- `𝕊 ≅ F₀(Δ[0]₊)`. -/
noncomputable def e₀ : 𝟙_ SymmetricSpectrum ≅ Mk Δ[0] :=
  freeZeroUnitIso.symm ≪≫ (freeSpectrum 0).mapIso u0

/-- The retained `A ≅ A ∧ Δ[0]₊` against the right unitor of `PointedSSet`. -/
lemma tA_sCmp (A : PtSSet.{0}) :
    PointedSSet.fromSimplicialPointed.map (tA A) ≫ (sCmp A (PtSSet.plus.obj Δ[0])).hom =
      (ρ_ (PointedSSet.fromSimplicialPointed.obj A)).inv ≫
        PointedSSet.fromSimplicialPointed.obj A ◁ u0.hom := by
  refine pss_ext fun d x => ?_
  exact rfl

lemma kap_inv_eq (n : ℕ) (A : PtSSet.{0}) (K : SSet.{0}) :
    (kap n A K).inv = (freeSpectrum n).map (sCmp A (PtSSet.plus.obj K)).hom ≫
      (freeSmashIso n (PointedSSet.fromSimplicialPointed.obj A) (plusP K)).inv := rfl

/-- `F_m(ρ_B)⁻¹` against `freeSmashIso` at `S⁰`. -/
lemma freeSmashIso_inv_unitor' (n : ℕ) (B : PointedSSet.{0}) :
    (freeSpectrum n).map (ρ_ B).inv ≫ (freeSmashIso n B (𝟙_ _)).inv =
      (ρ_ ((freeSpectrum n).obj B)).inv ≫ (freeSpectrum n).obj B ◁ freeZeroUnitIso.inv := by
  rw [← cancel_mono ((freeSpectrum n).obj B ◁ freeZeroUnitIso.hom ≫
    (ρ_ ((freeSpectrum n).obj B)).hom)]
  simp only [Category.assoc]
  rw [freeSmashIso_inv_unitor, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id]

/-- Naturality of `freeSmashIso` in the second variable, inverse form. -/
lemma freeSmashIso_inv_natural_right (n : ℕ) (B : PointedSSet.{0}) {K K' : PointedSSet.{0}}
    (j : K ⟶ K') :
    (freeSpectrum n).map (B ◁ j) ≫ (freeSmashIso n B K').inv =
      (freeSmashIso n B K).inv ≫ (freeSpectrum n).obj B ◁ (freeSpectrum 0).map j := by
  have h := freeSmashIso_natural n (𝟙 B) j
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  exact (iso_sq (freeSmashIso n B K) (freeSmashIso n B K') _ _ h).symm

/-- **`L_n(A ≅ A ∧ Δ[0]₊)` against `kap`**: the genuine right unitor followed by `e₀`. -/
theorem kap_unit (n : ℕ) (A : PtSSet.{0}) :
    (Lfree n).map (tA A) ≫ (kap n A Δ[0]).inv =
      (ρ_ ((Lfree n).obj A)).inv ≫ (Lfree n).obj A ◁ e₀.hom := by
  rw [kap_inv_eq, Lfree_map, ← Functor.map_comp_assoc, tA_sCmp, Functor.map_comp,
    Category.assoc, freeSmashIso_inv_natural_right, ← Category.assoc,
    freeSmashIso_inv_unitor', Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [show e₀.hom = freeZeroUnitIso.inv ≫ (freeSpectrum 0).map u0.hom from rfl]
  simp only [Functor.comp_obj]

lemma kapX_inv_eq (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) :
    (kapX X n K).inv = (kap n (X.E n) K).inv := rfl

/-- `L_n(tX) ≫ kap⁻¹` at the levels of a spectrum. -/
lemma kapX_unit (X : Spectrum.{0}) (n : ℕ) :
    (Lfree n).map ((tX X).f n) ≫ (kapX X n Δ[0]).inv =
      (ρ_ ((Lfree n).obj (X.E n))).inv ≫ (Lfree n).obj (X.E n) ◁ e₀.hom :=
  kap_unit n (X.E n)

/-- **The spectrum-side identification at `K = Δ[0]`.** -/
theorem forgetSeqAdj_homEquiv_unitor (X : Spectrum.{0}) (Z : SymmetricSpectrum)
    (g : forgetSeqLeft.obj X ⊗ Mk Δ[0] ⟶ Z) :
    forgetSeqAdj.homEquiv X Z (((ρ_ (forgetSeqLeft.obj X)).inv ≫
        forgetSeqLeft.obj X ◁ e₀.hom) ≫ g) = tX X ≫ vTensorEquiv X Δ[0] Z g := by
  refine Spectrum.hom_ext fun n => ?_
  have key : vι X n ≫ ((ρ_ (forgetSeqLeft.obj X)).inv ≫ forgetSeqLeft.obj X ◁ e₀.hom) ≫ g =
      (Lfree n).map ((tX X).f n) ≫ (kapX X n Δ[0]).inv ≫ vι X n ▷ Mk Δ[0] ≫ g := by
    rw [← Category.assoc ((Lfree n).map _), kapX_unit, Category.assoc, Category.assoc,
      rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  rw [forgetSeqAdj_homEquiv_f, spec_comp_f, vTensorEquiv_f]
  exact (congrArg ((adjN n).homEquiv _ _) key).trans ((adjN n).homEquiv_naturality_left _ _)

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
