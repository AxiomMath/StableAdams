module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.SecondTransition
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The twist coordinates of `R (R W)` against `cotLevelIso 1` applied twice

* `uncurry_comp_phi` (generic): `uncurry (x ≫ phi A X Z) = α ≫ A ◁ uncurry x ≫ ev`;
* `symm_cot1`: the free adjunct of `uncurry (cotLevelIso 1 C m)` is `ffi(1,m)⁻¹ ≫` the adjunct of `𝟙`;
* **`cot_bridge`**: at every level `k`,
  `ev_k Ψ ≫ cotLevelIso (1+1) (C ∧ C) k = cotLevelIso 1 C k ≫ Map_*(C, cotLevelIso 1 C (1+k)) ≫ φ ≫
  Map_*(C ∧ C, zrelG 1 1 k)` (both sides compared through their adjuncts; `assoc_freeFreeIso` via
  `TowerTwist.assoc_inv` and `adj_rho`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.IteratedCotensorLevelIso

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist StableAdams.ConnectiveComplexKTheory.SymStab.TowerTwist

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- Generic: uncurrying through the currying map `phi`. -/
lemma uncurry_comp_phi {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D] (A X Z T : D)
    (x : T ⟶ (ihom X).obj ((ihom A).obj Z)) :
    uncurry (x ≫ IhomComp.phi A X Z) = (α_ A X T).hom ≫ A ◁ uncurry x ≫ (ihom.ev A).app Z := by
  rw [uncurry_natural_left, IhomComp.uncurry_phi, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq x]

/-- `cotLevelIso 1 C m` at `X`, with its domain and codomain written as level objects. -/
def c1 (m : ℕ) (X : SymmetricSpectrum) :
    (evSpectrum m).obj ((ihom F1C).obj X) ⟶ (ihom C).obj ((evSpectrum (1 + m)).obj X) :=
  (cotLevelIso 1 C m).hom.app X

/-- The free adjunct of the uncurried level identification. -/
lemma symm_cot1 (m : ℕ) (X : SymmetricSpectrum) :
    (freeFreeIso 1 m C ((evSpectrum m).obj ((ihom F1C).obj X))).hom ≫
        ((freeSpectrumAdj (1 + m)).homEquiv _ _).symm (uncurry (c1 m X)) =
      ((adj1 1 C m).homEquiv ((evSpectrum m).obj ((ihom F1C).obj X)) X).symm (𝟙 _) :=
  (cot_symm_right 1 C m _ X ((cotLevelIso 1 C m).hom.app X)).symm.trans
    ((congrArg _ (Category.id_comp _).symm).trans (cot_symm_iso 1 C m _ X (𝟙 _)))

lemma adj1_symm (a : ℕ) (K : PointedSSet.{0}) (m : ℕ) (T : PointedSSet.{0}) (X : SymmetricSpectrum)
    (f : T ⟶ (ihom ((freeSpectrum a).obj K) ⋙ evSpectrum m).obj X) :
    ((adj1 a K m).homEquiv T X).symm f = uncurry (((freeSpectrumAdj m).homEquiv T _).symm f) := by
  rw [adj1, Adjunction.comp_homEquiv, Equiv.symm_trans_apply, MonoidalClosed.homEquiv_symm_apply_eq]

/-- `freeAdj.symm (ev Ψ) = e ≫ Ψ`. -/
lemma symm_ev (m : ℕ) {X Y : SymmetricSpectrum} (g : X ⟶ Y) :
    ((freeSpectrumAdj m).homEquiv _ Y).symm ((evSpectrum m).map g) =
      ((freeSpectrumAdj m).homEquiv _ X).symm (𝟙 _) ≫ g :=
  (congrArg _ (Category.id_comp _).symm).trans (Adjunction.homEquiv_naturality_right_symm _ _ _)

/-- The left side in adjunct form. -/
lemma lhs_adj (k : ℕ) (W : SymmetricSpectrum) :
    ((adj2 (1 + 1) (C ⊗ C) k).homEquiv ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W))) W).symm
        ((evSpectrum k).map (TwistBlock.Ψ W) ≫ (cotLevelIso (1 + 1) (C ⊗ C) k).hom.app W) =
      ((TwistBlock.ffi).inv ▷ (freeSpectrum k).obj ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))) ≫
        (α_ F1C F1C _).hom ≫
          F1C ◁ uncurry (((freeSpectrumAdj k).homEquiv _ _).symm (𝟙 _)) ≫ (ihom.ev F1C).app W := by
  refine (cot_symm_iso (1 + 1) (C ⊗ C) k _ W _).trans ?_
  rw [adj1_symm, symm_ev, uncurry_natural_left, TwistBlock.Ψ, uncurry_pre_app, IhomComp.uncurry_phi]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← uncurry_eq (((freeSpectrumAdj k).homEquiv _ _).symm (𝟙 _))]

/-- The right-hand coordinates: `cotLevelIso 1` twice, currying and the block relabelling. -/
def theta2 (k : ℕ) (W : SymmetricSpectrum) :
    (evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)) ⟶
      (ihom (C ⊗ C)).obj ((evSpectrum (1 + 1 + k)).obj W) :=
  c1 k ((ihom F1C).obj W) ≫ (ihom C).map (c1 (1 + k) W) ≫
    IhomComp.phi C C ((evSpectrum (1 + (1 + k))).obj W) ≫ (ihom (C ⊗ C)).map (zrelG 1 1 k W)

/-- Generic: uncurrying the two-step coordinates. -/
lemma unc_gen {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D] (A T Y X X' : D)
    (a : T ⟶ (ihom A).obj Y) (c : Y ⟶ (ihom A).obj X) (z : X ⟶ X') :
    uncurry (a ≫ (ihom A).map c ≫ IhomComp.phi A A X ≫ (ihom (A ⊗ A)).map z) =
      (α_ A A T).hom ≫ (A ◁ uncurry a ≫ uncurry c) ≫ z := by
  have e : a ≫ (ihom A).map c ≫ IhomComp.phi A A X ≫ (ihom (A ⊗ A)).map z =
      ((a ≫ (ihom A).map c) ≫ IhomComp.phi A A X) ≫ (ihom (A ⊗ A)).map z := by
    simp only [Category.assoc]
  rw [e, uncurry_natural_right, uncurry_comp_phi, uncurry_natural_right,
    MonoidalCategory.whiskerLeft_comp, uncurry_eq c]
  simp only [Category.assoc]

lemma unc_theta2 (k : ℕ) (W : SymmetricSpectrum) :
    uncurry (theta2 k W) =
      (α_ C C ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))).hom ≫
        (C ◁ uncurry (c1 k ((ihom F1C).obj W)) ≫ uncurry (c1 (1 + k) W)) ≫ zrelG 1 1 k W :=
  unc_gen C _ _ _ _ (c1 k ((ihom F1C).obj W)) (c1 (1 + k) W) (zrelG 1 1 k W)

/-- Adjuncts through `α ≫ - ≫ zrelG`. -/
lemma symm_rho (k : ℕ) (T : PointedSSet.{0}) (W : SymmetricSpectrum)
    (v : C ⊗ (C ⊗ T) ⟶ (evSpectrum (1 + (1 + k))).obj W) :
    ((freeSpectrumAdj (1 + 1 + k)).homEquiv ((tensorLeft (C ⊗ C)).obj T) W).symm
        ((α_ C C T).hom ≫ v ≫ zrelG 1 1 k W) =
      rhoS 1 1 k C C T ≫ ((freeSpectrumAdj (1 + (1 + k))).homEquiv _ W).symm v := by
  rw [Equiv.symm_apply_eq]
  exact ((adj_rho 1 1 k C C T W _).trans (by rw [Equiv.apply_symm_apply])).symm

/-- The inner adjunct. -/
lemma symm_inner (k : ℕ) (W : SymmetricSpectrum) :
    ((freeSpectrumAdj (1 + (1 + k))).homEquiv _ W).symm
        (C ◁ uncurry (c1 k ((ihom F1C).obj W)) ≫ uncurry (c1 (1 + k) W)) =
      (freeFreeIso 1 (1 + k) C (C ⊗ (evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))).inv ≫
        F1C ◁ ((freeFreeIso 1 k C ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))).inv ≫
          uncurry (((freeSpectrumAdj k).homEquiv _ _).symm (𝟙 _))) ≫ (ihom.ev F1C).app W := by
  have h5 : ((freeSpectrumAdj (1 + (1 + k))).homEquiv _ W).symm (uncurry (c1 (1 + k) W)) =
      (freeFreeIso 1 (1 + k) C ((evSpectrum (1 + k)).obj ((ihom F1C).obj W))).inv ≫
        uncurry (((freeSpectrumAdj (1 + k)).homEquiv _ _).symm (𝟙 _)) :=
    (Iso.eq_inv_comp _).mpr ((symm_cot1 (1 + k) W).trans (adj1_symm 1 C (1 + k) _ W (𝟙 _)))
  have h7 : ((freeSpectrumAdj (1 + k)).homEquiv _ ((ihom F1C).obj W)).symm (uncurry (c1 k ((ihom F1C).obj W))) =
      (freeFreeIso 1 k C ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))).inv ≫
        uncurry (((freeSpectrumAdj k).homEquiv _ _).symm (𝟙 _)) :=
    (Iso.eq_inv_comp _).mpr ((symm_cot1 k ((ihom F1C).obj W)).trans (adj1_symm 1 C k _ _ (𝟙 _)))
  have h8 : (freeSpectrum (1 + k)).map (uncurry (c1 k ((ihom F1C).obj W))) ≫
        ((freeSpectrumAdj (1 + k)).homEquiv _ _).symm (𝟙 _) =
      ((freeSpectrumAdj (1 + k)).homEquiv _ ((ihom F1C).obj W)).symm (uncurry (c1 k ((ihom F1C).obj W))) :=
    (Adjunction.homEquiv_naturality_left_symm _ _ _).symm.trans (congrArg _ (Category.comp_id _))
  have hc := (ffiInv_nat (1 + k) (uncurry (c1 k ((ihom F1C).obj W)))).symm
  refine (Adjunction.homEquiv_naturality_left_symm _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) h5).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hc).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine (uncurry_natural_left _ _).symm.trans ?_
  refine (congrArg uncurry (h8.trans h7)).trans ?_
  exact uncurry_eq _

/-- The right side in adjunct form. -/
lemma rhs_adj (k : ℕ) (W : SymmetricSpectrum) :
    ((adj2 (1 + 1) (C ⊗ C) k).homEquiv ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W))) W).symm
        (theta2 k W) =
      ((TwistBlock.ffi).inv ▷ (freeSpectrum k).obj ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))) ≫
        (α_ F1C F1C _).hom ≫
          F1C ◁ uncurry (((freeSpectrumAdj k).homEquiv _ _).symm (𝟙 _)) ≫ (ihom.ev F1C).app W := by
  refine (cot_symm_right (1 + 1) (C ⊗ C) k _ W (theta2 k W)).trans ?_
  rw [unc_theta2, symm_rho, symm_inner]
  have hA := assoc_inv k ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))
  have e2 : (cLeftIso (1 + 1) (C ⊗ C) k).hom.app ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W))) =
      (freeFreeIso (1 + 1) k (C ⊗ C) ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W)))).hom := rfl
  rw [e2, ← reassoc_of% hA, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]

/-- **The bridge between the twist coordinates and `cotLevelIso 1` applied twice.** -/
theorem cot_bridge (k : ℕ) (W : SymmetricSpectrum) :
    (evSpectrum k).map (TwistBlock.Ψ W) ≫ (cotLevelIso (1 + 1) (C ⊗ C) k).hom.app W = theta2 k W := by
  apply ((adj2 (1 + 1) (C ⊗ C) k).homEquiv
    ((evSpectrum k).obj ((ihom F1C).obj ((ihom F1C).obj W))) W).symm.injective
  exact (lhs_adj k W).trans (rhs_adj k W).symm

end StableAdams.ConnectiveComplexKTheory.SymStab.IteratedCotensorLevelIso
