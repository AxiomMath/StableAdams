module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.FreeSummandComparison
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.ShiftMapTensor
import all Mathlib.CategoryTheory.Limits.HasLimits
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.EnrichedAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.EnrichedAdjunctionNaturality

@[expose] public section

/-!
# The free pieces of `V(X ⊗ K)` and of `VX ∧_𝕊 F₀(K₊)`: shift and structure squares

Retained side: `StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}`,
`StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}`; symmetric side: `PointedSSet.{0}` and the symmetric spectra adapted from Tau Ceti.  `L_n = F_n ∘ fromSP` (`Lfree`).

* `shiftA n A : L_{n+1}(C ∧ A) ⟶ L_nA`, the free shift map of the presentation of `V`
  (`shiftMap X n = shiftA n (X.E n)`), and `shiftA_eq`: it is the shift map `shP` precomposed
  with the explicit circle/smash adapter `psiA A : fromSP(C ∧ A) ⟶ C^{∧1} ∧ fromSP A`;
* `kap' n A K : L_{n+1}(C ∧ A) ∧_𝕊 F₀(K₊) ≅ L_{n+1}(C ∧ (A ∧ K₊))`;
* **`kap_shift`**: `(shiftA n A ∧_𝕊 F₀K₊) ≫ kap n A K = kap' n A K ≫ shiftA n (A ∧ K₊)`;
* **`kap_sigma`**: `(L_{n+1}σ_n ∧_𝕊 F₀K₊) ≫ kap (n+1) X_{n+1} K = kap' n X_n K ≫ L_{n+1}(σ^{X ⊗ K}_n)`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

local notation "𝔪" => FiniteBijection.mk

namespace VEnr

/-! ### The adapter `fromSP(C ∧ A) ⟶ C^{∧1} ∧ fromSP A` -/

/-- `fromSP(C ∧ A) ⟶ C^{∧1} ∧ fromSP A`, `c ∧ a ↦ [c] ∧ a`. -/
noncomputable def psiA (A : PtSSet.{0}) : PointedSSet.fromSimplicialPointed.obj (PtSSet.smash ptCircle A) ⟶ Sph 1 ⊗ PointedSSet.fromSimplicialPointed.obj A :=
  PointedSSet.fromSimplicialPointed.map (PtSSet.smashMap ptCircleToSph1 (𝟙 A)) ≫ (sCmp (PointedSSet.toSimplicialPointed.obj (Sph 1)) A).hom ≫
    (PointedSSet.unitIso.inv.app (Sph 1) ▷ PointedSSet.fromSimplicialPointed.obj A)

/-- The circle coordinate `c ↦ [c] ∈ C^{∧1}` on simplices. -/
noncomputable def cS (d : SimplexCategoryᵒᵖ) (c : ptCircle.obj d) : (Sph 1).right.obj d :=
  (ptCircleToSph1.app d).toFun c

/-- A simplex of `A`, as a simplex of `fromSP A`. -/
def toP {A : PtSSet.{0}} (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    (PointedSSet.fromSimplicialPointed.obj A).right.obj d := a

lemma psiA_mk (A : PtSSet.{0}) (d : SimplexCategoryᵒᵖ) (c : ptCircle.obj d) (a : A.obj d) :
    (psiA A).right.app d (toP d (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk c a)) =
      PointedSSet.smashMk (X := Sph 1) (Y := PointedSSet.fromSimplicialPointed.obj A) (cS d c) (toP d a) := (rfl)

/-! ### The retained free shift map -/

/-- The free shift map `L_{n+1}(C ∧ A) ⟶ L_nA` (as in `shiftMap`). -/
noncomputable def shiftA (n : ℕ) (A : PtSSet.{0}) :
    (Lfree (n + 1)).obj (PtSSet.smash ptCircle A) ⟶ (Lfree n).obj A :=
  ((adjN (n + 1)).homEquiv _ _).symm
    (PtSSet.smashMap (𝟙 _) ((adjN n).unit.app A) ≫ forgetσ ((Lfree n).obj A) n)

lemma shiftMap_eq (X : Spectrum.{0}) (n : ℕ) : shiftMap X n = shiftA n (X.E n) := rfl

lemma adjN_unit_elt (n : ℕ) (A : PtSSet.{0}) (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    (((adjN n).unit.app A).app d).toFun a =
      ((freeSpectrumAdj n).unit.app (PointedSSet.fromSimplicialPointed.obj A)).right.app d a := rfl

lemma Rlev_map_eq (n : ℕ) {Z Z' : SymmetricSpectrum} (φ : Z ⟶ Z') :
    (Rlev n).map φ = PointedSSet.toSimplicialPointed.map ((evSpectrum n).map φ) := rfl

lemma tSP_map_elt {X Y : PointedSSet.{0}} (g : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (z : (PointedSSet.toSimplicialPointed.obj X).obj d) :
    ((PointedSSet.toSimplicialPointed.map g).app d).toFun z = g.right.app d z := rfl

lemma forgetσ_elt (E : SymmetricSpectrum) (n : ℕ) (d : SimplexCategoryᵒᵖ) (c : ptCircle.obj d)
    (x : (PointedSSet.toSimplicialPointed.obj (E.X.functor.obj (𝔪 n))).obj d) :
    ((forgetσ E n).app d).toFun (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk c x) =
      (seqStructure E n).right.app d (PointedSSet.smashMk ((ptCircleToSph1.app d).toFun c) x) := (rfl)

lemma unit_nat_elt (m : ℕ) {B B' : PointedSSet.{0}} (g : B ⟶ B') (d : SimplexCategoryᵒᵖ)
    (y : B.right.obj d) :
    ((evSpectrum m).map ((freeSpectrum m).map g)).right.app d
        (((freeSpectrumAdj m).unit.app B).right.app d y) =
      ((freeSpectrumAdj m).unit.app B').right.app d (g.right.app d y) :=
  (congrArg (fun φ => φ.right.app d y) ((freeSpectrumAdj m).unit.naturality g)).symm

lemma adjN_homEquiv_elt (n : ℕ) (A : PtSSet.{0}) {Z : SymmetricSpectrum}
    (φ : (Lfree n).obj A ⟶ Z) (d : SimplexCategoryᵒᵖ) (z : A.obj d) :
    ((((adjN n).homEquiv A Z) φ).app d).toFun z =
      ((evSpectrum n).map φ).right.app d
        (((freeSpectrumAdj n).unit.app (PointedSSet.fromSimplicialPointed.obj A)).right.app d
          (toP d z)) := rfl

lemma shiftAdj_elt (n : ℕ) (A : PtSSet.{0}) (d : SimplexCategoryᵒᵖ) (c : ptCircle.obj d)
    (a : A.obj d) :
    ((PtSSet.smashMap (𝟙 _) ((adjN n).unit.app A) ≫ forgetσ ((Lfree n).obj A) n).app d).toFun
        (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk c a) =
      (seqStructure ((freeSpectrum n).obj (PointedSSet.fromSimplicialPointed.obj A)) n).right.app d
        (PointedSSet.smashMk (cS d c)
          (((freeSpectrumAdj n).unit.app (PointedSSet.fromSimplicialPointed.obj A)).right.app d
            (toP d a))) :=
  (rfl)

/-- **The retained shift map is the shift map `shP` after the adapter.** -/
theorem shiftA_eq (n : ℕ) (A : PtSSet.{0}) :
    shiftA n A = (freeSpectrum (n + 1)).map (psiA A) ≫ shP n (PointedSSet.fromSimplicialPointed.obj A) := by
  apply ((adjN (n + 1)).homEquiv _ _).injective
  rw [shiftA, Equiv.apply_symm_apply]
  refine NatTrans.ext (funext fun d => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun c a => ?_)
  rw [shiftAdj_elt, adjN_homEquiv_elt, Functor.map_comp, PointedSSet.comp_right_app_apply,
    unit_nat_elt (n + 1) (psiA A) d (toP d (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk c a)), psiA_mk]
  conv_rhs => erw [unit_elt (n + 1) (Sph 1 ⊗ PointedSSet.fromSimplicialPointed.obj A)
    (E := (freeSpectrum n).obj (PointedSSet.fromSimplicialPointed.obj A))
    (shP n (PointedSSet.fromSimplicialPointed.obj A)) d (PointedSSet.smashMk (cS d c) (toP d a))]
  rw [homEquiv_shP, shAdj_elt]

/-! ### Naturality of the shift map `shP` -/

lemma shP_natural (n : ℕ) {B B' : PointedSSet.{0}} (g : B ⟶ B') :
    shP n B ≫ (freeSpectrum n).map g = (freeSpectrum (n + 1)).map (Sph 1 ◁ g) ≫ shP n B' := by
  apply ((freeSpectrumAdj (n + 1)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, homEquiv_shP,
    homEquiv_shP]
  refine PointedSSet.tensor_ext fun d s b => ?_
  rw [PointedSSet.comp_right_app_apply, PointedSSet.comp_right_app_apply, shAdj_elt,
    PointedSSet.whiskerLeft_app_smashMk, shAdj_elt]
  erw [sn_elt]
  rw [unit_nat_elt]

/-! ### The adapter identity -/

/-- The associator `(A ∧ B) ∧ C ≅ A ∧ (B ∧ C)` of retained pointed simplicial sets. -/
def assocIso (A B C : PtSSet.{0}) : PtSSet.smash (PtSSet.smash A B) C ≅ PtSSet.smash A (PtSSet.smash B C) where
  hom := SeqFreeEnr.assocHom A B C
  inv := PtSSet.assocInv A B C
  hom_inv_id := NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_left fun _ _ _ => rfl
  inv_hom_id := NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_right fun _ _ _ => rfl

lemma port_adapter (A : PtSSet.{0}) (K : SSet.{0}) :
    (psiA A ▷ plusP K) ≫ (α_ (Sph 1) (PointedSSet.fromSimplicialPointed.obj A) (plusP K)).hom ≫
        (Sph 1 ◁ (sCmp A (PtSSet.plus.obj K)).inv) =
      (sCmp (PtSSet.smash ptCircle A) (PtSSet.plus.obj K)).inv ≫
        PointedSSet.fromSimplicialPointed.map (assocIso ptCircle A (PtSSet.plus.obj K)).hom ≫
          psiA (PtSSet.smash A (PtSSet.plus.obj K)) := by
  refine PointedSSet.tensor_ext fun d x p => ?_
  obtain ⟨c, a, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_surjective (X := ptCircle.obj d) (Y := A.obj d) x
  exact rfl

/-! ### The squares for `kap` -/

/-- `L_{n+1}(C ∧ A) ∧_𝕊 F₀(K₊) ≅ L_{n+1}(C ∧ (A ∧ K₊))`. -/
noncomputable def kap' (n : ℕ) (A : PtSSet.{0}) (K : SSet.{0}) :
    (Lfree (n + 1)).obj (PtSSet.smash ptCircle A) ⊗ (freeSpectrum 0).obj (plusP K) ≅
      (Lfree (n + 1)).obj (PtSSet.smash ptCircle (PtSSet.smash A (PtSSet.plus.obj K))) :=
  kap (n + 1) (PtSSet.smash ptCircle A) K ≪≫
    (Lfree (n + 1)).mapIso (assocIso ptCircle A (PtSSet.plus.obj K))

lemma kap_hom (m : ℕ) (A : PtSSet.{0}) (K : SSet.{0}) :
    (kap m A K).hom = (freeSmashIso m (PointedSSet.fromSimplicialPointed.obj A) (plusP K)).hom ≫
      (freeSpectrum m).map (sCmp A (PtSSet.plus.obj K)).inv := rfl

lemma kap'_hom (n : ℕ) (A : PtSSet.{0}) (K : SSet.{0}) :
    (kap' n A K).hom = (kap (n + 1) (PtSSet.smash ptCircle A) K).hom ≫
      (freeSpectrum (n + 1)).map (PointedSSet.fromSimplicialPointed.map
        (assocIso ptCircle A (PtSSet.plus.obj K)).hom) := rfl

/-- **The shift square.** -/
theorem kap_shift (n : ℕ) (A : PtSSet.{0}) (K : SSet.{0}) :
    (shiftA n A ▷ (freeSpectrum 0).obj (plusP K)) ≫ (kap n A K).hom =
      (kap' n A K).hom ≫ shiftA n (PtSSet.smash A (PtSSet.plus.obj K)) := by
  rw [shiftA_eq, shiftA_eq, kap_hom, kap'_hom, kap_hom, comp_whiskerRight, Category.assoc,
    reassoc_of% shP_freeSmashIso, ← reassoc_of% freeSmashIso_whiskerRight, shP_natural]
  simp only [Category.assoc]
  congr 1
  simp only [← Functor.map_comp_assoc]
  rw [port_adapter]

/-- **The structure-map square.** -/
theorem kap_sigma (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) :
    ((Lfree (n + 1)).map (X.σ n) ▷ (freeSpectrum 0).obj (plusP K)) ≫
        (kap (n + 1) (X.E (n + 1)) K).hom =
      (kap' n (X.E n) K).hom ≫ (Lfree (n + 1)).map ((Spectrum.tensor X K).σ n) := by
  rw [kap_natural_left, kap'_hom, Category.assoc]
  congr 1
  have e : PtSSet.smashMap (X.σ n) (𝟙 (PtSSet.plus.obj K)) =
      (assocIso ptCircle (X.E n) (PtSSet.plus.obj K)).hom ≫ (Spectrum.tensor X K).σ n :=
    NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_left fun _ _ _ => rfl
  rw [e]
  exact (Lfree (n + 1)).map_comp _ _


end VEnr


end StableAdams.SectionedFibrationClassification.SymSp
