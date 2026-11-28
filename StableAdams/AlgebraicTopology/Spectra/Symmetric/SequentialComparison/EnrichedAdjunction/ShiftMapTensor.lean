module

import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.LevelGenerator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.TensorStructureMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The free shift map commutes with `- ∧_𝕊 F₀P` (`P` in `PointedSSet`)

Model: the symmetric spectra adapted from Tau Ceti
(`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere`, `PointedSSet.{0}`).

`shP n B : F_{n+1}(C^{∧1} ∧ B) ⟶ F_nB` is the free shift map, adjoint to
`shAdj n B : C^{∧1} ∧ B → C^{∧1} ∧ (F_nB)_n → (F_nB)_{n+1}` (the generator followed by the
sequential structure map).  **`shP_freeSmashIso`**: under `F_mB ∧_𝕊 F₀P ≅ F_m(B ∧ P)`
(`freeSmashIso`), `shP n B ∧_𝕊 F₀P` corresponds to `shP n (B ∧ P)` precomposed with the
associator.

The proof is simplex-wise: every structural identity enters through an elementwise form
(`*_elt`), obtained from the morphism-level lemma once, generically.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel

local notation "𝔪" => FiniteBijection.mk

namespace VEnr

/-! ### Elementwise forms -/

lemma iso_hom_inv_elt {X Y : PointedSSet.{0}} (e : X ≅ Y) (d : SimplexCategoryᵒᵖ)
    (x : X.right.obj d) : e.inv.right.app d (e.hom.right.app d x) = x :=
  congrArg (fun φ : X ⟶ X => φ.right.app d x) e.hom_inv_id

lemma iso_inv_hom_elt {X Y : PointedSSet.{0}} (e : X ≅ Y) (d : SimplexCategoryᵒᵖ)
    (y : Y.right.obj d) : e.hom.right.app d (e.inv.right.app d y) = y :=
  congrArg (fun φ : Y ⟶ Y => φ.right.app d y) e.inv_hom_id

lemma ev_inv_hom_elt (m : ℕ) {E E' : SymmetricSpectrum} (e : E ≅ E') (d : SimplexCategoryᵒᵖ)
    (y : ((evSpectrum m).obj E').right.obj d) :
    ((evSpectrum m).map e.hom).right.app d (((evSpectrum m).map e.inv).right.app d y) = y :=
  congrArg (fun φ : (evSpectrum m).obj E' ⟶ (evSpectrum m).obj E' => φ.right.app d y)
    (((evSpectrum m).mapIso e).inv_hom_id)

lemma TK_map_app {A A' : SymmetricSpectrum} (f : A ⟶ A') (K : PointedSSet.{0}) :
    (TK.map f).app K = f ▷ (freeSpectrum 0).obj K := rfl

lemma seqStructure_TK (E : SymmetricSpectrum) (K : PointedSSet.{0}) (n : ℕ) :
    seqStructure ((TK.obj E).obj K) n = seqStructure (E ⊗ (freeSpectrum 0).obj K) n := rfl

lemma ev_map_eq (m : ℕ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    (evSpectrum m).map f = f.hom.natTrans.app (𝔪 m) := rfl

/-- The generator formula, elementwise. -/
lemma m2_elt (m : ℕ) (B K : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ) (b : B.right.obj d)
    (k : K.right.obj d) :
    ((evSpectrum m).map (freeSmashIso m B K).inv).right.app d
        (((freeSpectrumAdj m).unit.app (B ⊗ K)).right.app d (PointedSSet.smashMk b k)) =
      (levIso m ((freeSpectrum m).obj B) K).inv.right.app d
        (PointedSSet.smashMk (((freeSpectrumAdj m).unit.app B).right.app d b) k) := by
  have h := congrArg (fun φ => φ.right.app d (PointedSSet.smashMk b k))
    (unit_freeSmashIso_inv_levIso m B K)
  simp only [PointedSSet.comp_right_app_apply] at h
  rw [← iso_hom_inv_elt (levIso m ((freeSpectrum m).obj B) K) d
    (((evSpectrum m).map (freeSmashIso m B K).inv).right.app d _), h]
  erw [PointedSSet.whiskerRight_app_smashMk]

lemma m2_elt' (m : ℕ) (B K : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ) (b : B.right.obj d)
    (k : K.right.obj d) :
    ((evSpectrum m).map (freeSmashIso m B K).hom).right.app d
        ((levIso m ((freeSpectrum m).obj B) K).inv.right.app d
          (PointedSSet.smashMk (((freeSpectrumAdj m).unit.app B).right.app d b) k)) =
      ((freeSpectrumAdj m).unit.app (B ⊗ K)).right.app d (PointedSSet.smashMk b k) := by
  rw [← m2_elt, ev_inv_hom_elt]

lemma natA_elt (m : ℕ) {A A' : SymmetricSpectrum} (f : A ⟶ A') (K : PointedSSet.{0})
    (d : SimplexCategoryᵒᵖ) (e : ((evSpectrum m).obj A).right.obj d) (k : K.right.obj d) :
    ((evSpectrum m).map ((TK.map f).app K)).right.app d
        ((levIso m A K).inv.right.app d (PointedSSet.smashMk e k)) =
      (levIso m A' K).inv.right.app d
        (PointedSSet.smashMk (((evSpectrum m).map f).right.app d e) k) := by
  have h := congrArg (fun φ => φ.right.app d ((levIso m A K).inv.right.app d
    (PointedSSet.smashMk e k))) (levIso_natA m f K)
  simp only [PointedSSet.comp_right_app_apply] at h
  rw [← iso_hom_inv_elt (levIso m A' K) d
    (((evSpectrum m).map ((TK.map f).app K)).right.app d _), h, iso_inv_hom_elt]
  erw [PointedSSet.whiskerRight_app_smashMk]

lemma ls_elt (n : ℕ) (E : SymmetricSpectrum) (K : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ)
    (c : (Sph 1).right.obj d) (e : (E.X.functor.obj (𝔪 n)).right.obj d) (k : K.right.obj d) :
    (levIso (n + 1) E K).inv.right.app d
        (PointedSSet.smashMk ((seqStructure E n).right.app d (PointedSSet.smashMk c e)) k) =
      (seqStructure ((TK.obj E).obj K) n).right.app d
        (PointedSSet.smashMk c ((levIso n E K).inv.right.app d (PointedSSet.smashMk e k))) := by
  have h := congrArg (fun φ => φ.right.app d
    (PointedSSet.smashMk c ((levIso n E K).inv.right.app d (PointedSSet.smashMk e k))))
    (levIso_seqStructure n E K)
  simp only at h
  rw [PointedSSet.comp_right_app_apply (seqStructure ((TK.obj E).obj K) n)
    (levIso (n + 1) E K).hom] at h
  have e3 : (Under.Hom.right (f := Sph 1 ⊗ ((evSpectrum n).obj E ⊗ K))
      (α_ (Sph 1) (E.X.functor.obj (𝔪 n)) K).inv).app d
      (PointedSSet.smashMk (Y := (evSpectrum n).obj E ⊗ K) c (PointedSSet.smashMk e k)) =
        PointedSSet.smashMk (PointedSSet.smashMk c e) k :=
    PointedSSet.associator_inv_app_smashMk c e k
  have e4 : (seqStructure E n ▷ K).right.app d (PointedSSet.smashMk (PointedSSet.smashMk c e) k) =
      PointedSSet.smashMk ((seqStructure E n).right.app d (PointedSSet.smashMk c e)) k :=
    PointedSSet.whiskerRight_app_smashMk _ _ _
  have h2 : (CategoryStruct.comp (Sph 1 ◁ (levIso n E K).hom)
        ((α_ (Sph 1) (E.X.functor.obj (𝔪 n)) K).inv ≫ (seqStructure E n ▷ K))).right.app d
      (PointedSSet.smashMk c ((levIso n E K).inv.right.app d (PointedSSet.smashMk e k))) =
      PointedSSet.smashMk ((seqStructure E n).right.app d (PointedSSet.smashMk c e)) k := by
    rw [PointedSSet.comp_right_app_apply]
    erw [PointedSSet.comp_right_app_apply]
    rw [PointedSSet.whiskerLeft_app_smashMk, iso_inv_hom_elt (levIso n E K) d (PointedSSet.smashMk e k),
      e3, e4]
  rw [← iso_hom_inv_elt (levIso (n + 1) E K) d
    ((seqStructure ((TK.obj E).obj K) n).right.app d _)]
  erw [h, h2]
  rfl

lemma sn_elt {E E' : SymmetricSpectrum} (f : E ⟶ E') (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (c : (Sph 1).right.obj d) (x : (E.X.functor.obj (𝔪 n)).right.obj d) :
    ((evSpectrum (n + 1)).map f).right.app d ((seqStructure E n).right.app d
        (PointedSSet.smashMk c x)) =
      (seqStructure E' n).right.app d (PointedSSet.smashMk c (((evSpectrum n).map f).right.app d x)) := by
  have h := congrArg (fun φ => φ.right.app d (PointedSSet.smashMk c x)) (seqStructure_natural f n)
  simp only [PointedSSet.comp_right_app_apply, PointedSSet.whiskerLeft_app_smashMk] at h
  rw [ev_map_eq, ev_map_eq]
  exact h

lemma unit_elt (m : ℕ) (B : PointedSSet.{0}) {E : SymmetricSpectrum}
    (φ : (freeSpectrum m).obj B ⟶ E) (d : SimplexCategoryᵒᵖ) (x : B.right.obj d) :
    ((evSpectrum m).map φ).right.app d (((freeSpectrumAdj m).unit.app B).right.app d x) =
      ((freeSpectrumAdj m).homEquiv _ _ φ).right.app d x := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-! ### The free shift map -/

/-- The adjunct of the free shift map. -/
noncomputable def shAdj (n : ℕ) (B : PointedSSet.{0}) :
    Sph 1 ⊗ B ⟶ (evSpectrum (n + 1)).obj ((freeSpectrum n).obj B) :=
  Sph 1 ◁ (freeSpectrumAdj n).unit.app B ≫ seqStructure ((freeSpectrum n).obj B) n

lemma shAdj_elt (n : ℕ) (B : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ) (c : (Sph 1).right.obj d)
    (b : B.right.obj d) :
    (shAdj n B).right.app d (PointedSSet.smashMk c b) =
      (seqStructure ((freeSpectrum n).obj B) n).right.app d
        (PointedSSet.smashMk c (((freeSpectrumAdj n).unit.app B).right.app d b)) := by
  rw [shAdj]
  exact rfl

/-- The free shift map `F_{n+1}(C^{∧1} ∧ B) ⟶ F_nB`. -/
noncomputable def shP (n : ℕ) (B : PointedSSet.{0}) :
    (freeSpectrum (n + 1)).obj (Sph 1 ⊗ B) ⟶ (freeSpectrum n).obj B :=
  ((freeSpectrumAdj (n + 1)).homEquiv _ _).symm (shAdj n B)

lemma homEquiv_shP (n : ℕ) (B : PointedSSet.{0}) :
    (freeSpectrumAdj (n + 1)).homEquiv _ _ (shP n B) = shAdj n B := by
  rw [shP, Equiv.apply_symm_apply]

/-- **The free shift map commutes with `- ∧_𝕊 F₀P`.** -/
theorem shP_freeSmashIso (n : ℕ) (B P : PointedSSet.{0}) :
    (shP n B ▷ (freeSpectrum 0).obj P) ≫ (freeSmashIso n B P).hom =
      (freeSmashIso (n + 1) (Sph 1 ⊗ B) P).hom ≫ (freeSpectrum (n + 1)).map (α_ (Sph 1) B P).hom ≫
        shP n (B ⊗ P) := by
  rw [← cancel_epi (freeSmashIso (n + 1) (Sph 1 ⊗ B) P).inv, Iso.inv_hom_id_assoc]
  apply ((freeSpectrumAdj (n + 1)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, homEquiv_shP, Adjunction.homEquiv_unit,
    ← TK_map_app]
  refine PointedSSet.tensor_ext fun d x p => ?_
  induction x using PointedSSet.smashMk_induction with
  | h s b => ?_
  simp only [Functor.map_comp, PointedSSet.comp_right_app_apply,
    PointedSSet.associator_hom_app_smashMk]
  rw [m2_elt, natA_elt, unit_elt, homEquiv_shP, shAdj_elt]
  erw [ls_elt n ((freeSpectrum n).obj B) P d s (((freeSpectrumAdj n).unit.app B).right.app d b) p]
  rw [seqStructure_TK]
  erw [sn_elt]
  erw [m2_elt' n B P d b p]
  rw [shAdj_elt]

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
