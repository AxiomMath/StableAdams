module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The maximum `I₊ ∧ I₊ ⟶ I₊`

The pointwise maximum of simplices of `Δ[1]` induces a based map `maxI : I₊ ∧ I₊ ⟶ I₊`, and its
restrictions to the ends are the identity at `0` and the constant end `1`
(`maxI_endpt_zero_right`, `maxI_endpt_one_right`, `maxI_endpt_one_left`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

/-- Simplices of `Δ[0] ⨿ Δ[1]` as a sum. -/
noncomputable abbrev cpIso : Iplus.right ≅ FunctorToTypes.coprod Δ[0] Δ[1] :=
  FunctorToTypes.binaryCoproductIso _ _

/-- The pointwise maximum of two simplices of `Δ[1]`. -/
def smax {n : SimplexCategoryᵒᵖ} (s t : (Δ[1] : SSet.{0}).obj n) : (Δ[1] : SSet.{0}).obj n :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => max (SSet.stdSimplex.objEquiv s i) (SSet.stdSimplex.objEquiv t i),
      fun _ _ h => max_le_max ((SSet.stdSimplex.objEquiv s).toOrderHom.monotone h)
        ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone h)⟩)

lemma smax_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (s t : (Δ[1] : SSet.{0}).obj n) :
    (Δ[1] : SSet.{0}).map θ (smax s t) = smax ((Δ[1] : SSet.{0}).map θ s) ((Δ[1] : SSet.{0}).map θ t) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  rfl

/-- The underlying map of the maximum `I₊ ∧ I₊ ⟶ I₊` on pairs of simplices. -/
noncomputable def maxFun {n : SimplexCategoryᵒᵖ} (x y : Iplus.right.obj n) : Iplus.right.obj n :=
  Sum.elim (fun _ => Iplus.point n)
    (fun s : (Δ[1] : SSet.{0}).obj n => Sum.elim (fun _ => Iplus.point n)
      (fun t : (Δ[1] : SSet.{0}).obj n => cpIso.inv.app n (Sum.inr (smax s t)))
      (cpIso.hom.app n y : (Δ[0] : SSet.{0}).obj n ⊕ (Δ[1] : SSet.{0}).obj n))
    (cpIso.hom.app n x : (Δ[0] : SSet.{0}).obj n ⊕ (Δ[1] : SSet.{0}).obj n)

lemma cp_hom_inv {n : SimplexCategoryᵒᵖ} (s : (Δ[0] : SSet.{0}).obj n ⊕ (Δ[1] : SSet.{0}).obj n) :
    cpIso.hom.app n (cpIso.inv.app n s) = s := by
  change (cpIso.inv ≫ cpIso.hom).app n s = s
  rw [Iso.inv_hom_id]; rfl

lemma cp_surj {n : SimplexCategoryᵒᵖ} (x : Iplus.right.obj n) :
    ∃ s, x = cpIso.inv.app n s :=
  ⟨cpIso.hom.app n x, by change x = (cpIso.hom ≫ cpIso.inv).app n x; rw [Iso.hom_inv_id]; rfl⟩

lemma cp_inv_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : (Δ[0] : SSet.{0}).obj n ⊕ (Δ[1] : SSet.{0}).obj n) :
    Iplus.right.map θ (cpIso.inv.app n s) =
      cpIso.inv.app m (Sum.map ((Δ[0] : SSet.{0}).map θ) ((Δ[1] : SSet.{0}).map θ) s) :=
  (NatTrans.naturality_apply cpIso.inv θ s).symm

lemma point_eq (n : SimplexCategoryᵒᵖ) :
    Iplus.point n = cpIso.inv.app n (Sum.inl (SSet.stdSimplex.const 0 0 n)) := by
  change ((coprod.inl : (Δ[0] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1])).app n _ = _
  rw [← FunctorToTypes.inl_comp_binaryCoproductIso_inv_apply]
  rfl

lemma maxFun_inv {n : SimplexCategoryᵒᵖ} (s t : (Δ[0] : SSet.{0}).obj n ⊕ (Δ[1] : SSet.{0}).obj n) :
    maxFun (cpIso.inv.app n s) (cpIso.inv.app n t) =
      Sum.elim (fun _ => Iplus.point n) (fun a => Sum.elim (fun _ => Iplus.point n)
        (fun b => cpIso.inv.app n (Sum.inr (smax a b))) t) s := by
  simp only [maxFun, cp_hom_inv]

/-- The maximum `I₊ × I₊ ⟶ I₊`, sending the wedge to the basepoint. -/
noncomputable def maxNat : Iplus.right ⊗ Iplus.right ⟶ Iplus.right where
  app n := ↾fun p => maxFun p.1 p.2
  naturality n m θ := by
    ext ⟨x, y⟩
    obtain ⟨s, rfl⟩ := cp_surj x
    obtain ⟨t, rfl⟩ := cp_surj y
    change maxFun (Iplus.right.map θ (cpIso.inv.app n s)) (Iplus.right.map θ (cpIso.inv.app n t)) =
      Iplus.right.map θ (maxFun (cpIso.inv.app n s) (cpIso.inv.app n t))
    erw [cp_inv_map, cp_inv_map, maxFun_inv, maxFun_inv]
    rcases s with s | s <;> rcases t with t | t <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, PointedSSet.map_point,
        cp_inv_map, smax_map]

/-- The maximum `I₊ ∧ I₊ ⟶ I₊`. -/
noncomputable def maxI : Iplus ⊗ Iplus ⟶ Iplus :=
  PointedSSet.smashLift maxNat
    (fun n y => by
      change maxFun (Iplus.point n) y = Iplus.point n
      obtain ⟨t, rfl⟩ := cp_surj y
      erw [point_eq, maxFun_inv]; rfl)
    (fun n x => by
      change maxFun x (Iplus.point n) = Iplus.point n
      obtain ⟨s, rfl⟩ := cp_surj x
      erw [point_eq, maxFun_inv]
      rcases s with s | s <;> rfl)

lemma maxI_smashMk {n : SimplexCategoryᵒᵖ} (x y : Iplus.right.obj n) :
    maxI.right.app n (PointedSSet.smashMk x y) = maxFun x y :=
  PointedSSet.smashLift_app_smashMk _ _ _ _ _


lemma endpt_unit (i : Fin 2) (n : SimplexCategoryᵒᵖ) :
    (endpt i).right.app n (PointedSSet.tensorUnitSimplex n) =
      cpIso.inv.app n (Sum.inr (SSet.stdSimplex.const 1 i n)) := by
  change (Δ[0] ⨿ Δ[1] : SSet.{0}).map (toZero n)
    ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app _ (SSet.stdSimplex.const 1 i _)) = _
  rw [← NatTrans.naturality_apply, ← FunctorToTypes.inr_comp_binaryCoproductIso_inv_apply]
  rfl

lemma collapse_inl {n : SimplexCategoryᵒᵖ} (a : (Δ[0] : SSet.{0}).obj n) :
    collapse.right.app n (cpIso.inv.app n (Sum.inl a)) = (𝟙_ PointedSSet.{0}).point n := by
  erw [FunctorToTypes.inl_comp_binaryCoproductIso_inv_apply]
  exact (congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ (𝟙_ PointedSSet.{0}).right => φ.app n a)
    (coprod.inl_desc _ _)).trans (PointedSSet.hom_app _ n a)

lemma collapse_inr {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj n) :
    collapse.right.app n (cpIso.inv.app n (Sum.inr t)) = PointedSSet.tensorUnitSimplex n := by
  erw [FunctorToTypes.inr_comp_binaryCoproductIso_inv_apply]
  exact congrArg (fun φ : (Δ[1] : SSet.{0}) ⟶ (𝟙_ PointedSSet.{0}).right => φ.app n t)
    (coprod.inr_desc _ _)

lemma smax_one_left {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj n) :
    smax (SSet.stdSimplex.const 1 1 n) t = SSet.stdSimplex.const 1 1 n := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  change (max 1 _ : Fin 2).val = (1 : Fin 2).val
  rw [max_eq_left (show _ ≤ (1 : Fin 2) from Fin.le_last _)]

lemma smax_one_right {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj n) :
    smax s (SSet.stdSimplex.const 1 1 n) = SSet.stdSimplex.const 1 1 n := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  change (max _ 1 : Fin 2).val = (1 : Fin 2).val
  rw [max_eq_right (show _ ≤ (1 : Fin 2) from Fin.le_last _)]

lemma smax_zero_right {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj n) :
    smax s (SSet.stdSimplex.const 1 0 n) = s := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  change (max _ 0 : Fin 2).val = _
  rw [max_eq_left (Fin.zero_le _)]
  rfl

theorem maxI_endpt_one_left :
    endpt 1 ▷ Iplus ≫ maxI = (λ_ Iplus).hom ≫ collapse ≫ endpt 1 := by
  apply PointedSSet.tensor_ext; intro n u y
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex u with rfl | rfl
  · rw [PointedSSet.smashMk_point_left, PointedSSet.app_point, PointedSSet.app_point]

  · obtain ⟨t, rfl⟩ := cp_surj y
    rw [PointedSSet.comp_right_app_apply, PointedSSet.whiskerRight_app_smashMk, maxI_smashMk,
      endpt_unit, PointedSSet.comp_right_app_apply, PointedSSet.comp_right_app_apply,
      PointedSSet.leftUnitor_hom_app_smashMk]
    erw [maxFun_inv]
    rcases t with a | t
    · erw [collapse_inl]; rw [PointedSSet.app_point]; rfl
    · erw [collapse_inr, endpt_unit]; simp only [Sum.elim_inr, smax_one_left]

theorem maxI_endpt_zero_right : Iplus ◁ endpt 0 ≫ maxI = (ρ_ Iplus).hom := by
  apply PointedSSet.tensor_ext; intro n y u
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex u with rfl | rfl
  · rw [PointedSSet.smashMk_point_right, PointedSSet.app_point, PointedSSet.app_point]
  · obtain ⟨s, rfl⟩ := cp_surj y
    rw [PointedSSet.comp_right_app_apply, PointedSSet.whiskerLeft_app_smashMk, maxI_smashMk,
      endpt_unit, PointedSSet.rightUnitor_hom_app_smashMk]
    erw [maxFun_inv]
    rcases s with a | s
    · simp only [Sum.elim_inl]; erw [point_eq]; congr 2; exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    · simp only [Sum.elim_inr, smax_zero_right]

theorem maxI_endpt_one_right :
    Iplus ◁ endpt 1 ≫ maxI = (ρ_ Iplus).hom ≫ collapse ≫ endpt 1 := by
  apply PointedSSet.tensor_ext; intro n y u
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex u with rfl | rfl
  · rw [PointedSSet.smashMk_point_right, PointedSSet.app_point, PointedSSet.app_point]
  · obtain ⟨s, rfl⟩ := cp_surj y
    rw [PointedSSet.comp_right_app_apply, PointedSSet.whiskerLeft_app_smashMk, maxI_smashMk,
      endpt_unit, PointedSSet.comp_right_app_apply, PointedSSet.comp_right_app_apply,
      PointedSSet.rightUnitor_hom_app_smashMk]
    erw [maxFun_inv]
    rcases s with a | s
    · erw [collapse_inl]; rw [PointedSSet.app_point]; rfl
    · erw [collapse_inr, endpt_unit]; simp only [Sum.elim_inr, smax_one_right]

end StableAdams.ConnectiveComplexKTheory.SymStab
