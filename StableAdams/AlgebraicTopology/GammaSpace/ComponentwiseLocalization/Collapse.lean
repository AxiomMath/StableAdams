module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZero
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.ChangeOfRank
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Unitary
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of the corrected localization: the collapse to `loc` and the change of rank monoid

* generic: **`colV r L : locV r L ⟶ loc r L`**, collapsing the rank-zero fibre, with **`colV_rank`**
  (`colV ≫ locRank = locRankV`);
* universe `0`, for `φ : A ⟶ B` over ANY additive `c : M →+ M'` (no injectivity: the zero fibre is retained):
  `ptIncl_fibHomOver`, `isPt_over`, **`locHomOverV c L φ hφ : locV rA L ⟶ locV rB L`** with **`locHomOverV_rank`**
  (over `Γ(c)`) and **`locUnitV_over`** (`φ ≫ η_B = η_A ≫ locHomOverV`);
* instance: **`kLocV L = locV rankHom L`**, **`sLocV L = locV sRank L`** (the localization of `S⁻¹𝒰` keeping
  its whole rank-zero virtual component), and the actual Γ-comparison **`kLocVToS L`** along the strict unit
  `unitΓ`, with **`kLocVToS_rank`**, **`kLocVToS_unit`**, and **`kLocVToK`** = `colV` to the original `KLoc L`.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

section Collapse

universe u

variable {M : Type u} [AddCommMonoid M] {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) (L : SSet.{u} ⥤ SSet.{u})

open Classical in
/-- Collapse of the rank-zero fibre. -/
def cnrm {X : FinPt} (v : Vec M X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) : Elt r L X K :=
  if hv : v = zv X then none else some ⟨⟨v, hv⟩, τ⟩

lemma cnrm_of_eq {X : FinPt} {v : Vec M X} {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K)
    (hv : v = zv X) : cnrm r L v τ = none := by
  simp only [cnrm, hv, ↓reduceDIte]

lemma cnrm_of_ne {X : FinPt} {v : Vec M X} {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K)
    (hv : v ≠ zv X) : cnrm r L v τ = some ⟨⟨v, hv⟩, τ⟩ := by
  simp only [cnrm, hv, ↓reduceDIte]

/-- The collapse on simplices. -/
def eltCol {X : FinPt} {K : SimplexCategoryᵒᵖ} (e : EltV r L X K) : Elt r L X K :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => cnrm r L v τ.1

lemma eltCol_nrm {X : FinPt} {K : SimplexCategoryᵒᵖ} (v : Vec M X) (τ : (L.obj (fib r X v)).obj K) :
    eltCol r L (nrm r L X v τ) = cnrm r L v τ := by
  by_cases h : IsPt r L X v τ
  · rw [nrm_of_pt r L h, cnrm_of_eq r L τ h.1]
    rfl
  · rw [nrm_of_not r L h]
    rfl

lemma eltMap_cnrm {X : FinPt} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (v : Vec M X)
    (τ : (L.obj (fib r X v)).obj K) :
    eltMap r L θ (cnrm r L v τ) = cnrm r L v ((L.obj (fib r X v)).map θ τ) := by
  by_cases hv : v = zv X
  · rw [cnrm_of_eq r L _ hv, cnrm_of_eq r L _ hv]
    rfl
  · rw [cnrm_of_ne r L _ hv, cnrm_of_ne r L _ hv]
    rfl

lemma eltAct_cnrm {X Y : FinPt} (f : X ⟶ Y) {K : SimplexCategoryᵒᵖ} (v : Vec M X)
    (τ : (L.obj (fib r X v)).obj K) :
    eltAct r L f K (cnrm r L v τ) = cnrm r L (push f v) ((L.map (fibMap r f v _ rfl)).app K τ) := by
  by_cases hv : v = zv X
  · subst hv
    rw [cnrm_of_eq r L _ rfl, cnrm_of_eq r L _ (push_zv f)]
    rfl
  · rw [cnrm_of_ne r L _ hv]
    by_cases h : push f v = zv Y
    · rw [eltAct_some_of_eq r L f ⟨v, hv⟩ τ h, cnrm_of_eq r L _ h]
    · rw [eltAct_some_of_ne r L f ⟨v, hv⟩ τ _ rfl h, cnrm_of_ne r L _ h]

/-- **The collapse `locV ⟶ loc` of the rank-zero fibre.** -/
def colV : locV r L ⟶ loc r L where
  hom :=
    { app X :=
        { app K := ⟨eltCol r L, rfl⟩
          naturality K K' θ := by
            refine Pointed.Hom.ext (funext fun e => ?_)
            rcases e with _ | ⟨v, τ⟩
            · rfl
            · change eltCol r L (nrm r L X v ((L.obj (fib r X v)).map θ τ.1)) = eltMap r L θ (cnrm r L v τ.1)
              rw [eltCol_nrm, eltMap_cnrm] }
      naturality X Y f := by
        refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
        rcases e with _ | ⟨v, τ⟩
        · rfl
        · change eltCol r L (actW r L f v (push f v) rfl τ.1) = eltAct r L f K (cnrm r L v τ.1)
          unfold actW
          rw [eltCol_nrm, eltAct_cnrm] }

theorem colV_rank : colV r L ≫ locRank r L = locRankV r L := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext fun K =>
    Pointed.Hom.ext (funext fun e => ?_))))
  rcases e with _ | ⟨v, τ⟩
  · rfl
  · change eltRank r L (cnrm r L v τ.1) = v
    by_cases hv : v = zv X
    · rw [cnrm_of_eq r L _ hv, hv]
      rfl
    · rw [cnrm_of_ne r L _ hv]
      rfl

end Collapse

section Over

variable {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] (c : M →+ M')
  {A B : GammaSpace.{0}} {rA : A ⟶ gammaSpace M} {rB : B ⟶ gammaSpace M'} (L : SSet.{0} ⥤ SSet.{0})

lemma vecMap_zv (X : FinPt) : vecMap c X (zv X) = zv X := Subtype.ext (funext fun _ => map_zero c)

lemma ptIncl_fibHomOver (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) (X : FinPt) (v : Vec M X)
    (h : v = zv X) (h' : vecMap c X v = zv X) :
    ptIncl rA X v h ≫ fibHomOver c φ hφ X v = ptIncl rB X (vecMap c X v) h' := by
  ext K x
  exact Subtype.ext ((φ.hom.app X).app K).map_point

lemma isPt_over (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) {X : FinPt} {v : Vec M X}
    {K : SimplexCategoryᵒᵖ} {τ : (L.obj (fib rA X v)).obj K} (h : IsPt rA L X v τ) :
    IsPt rB L X (vecMap c X v) ((L.map (fibHomOver c φ hφ X v)).app K τ) := by
  obtain ⟨h, y, rfl⟩ := h
  have h' : vecMap c X v = zv X := by rw [h]; exact vecMap_zv c X
  refine ⟨h', y, ?_⟩
  rw [← ptIncl_fibHomOver c φ hφ X v h h', L.map_comp, NatTrans.comp_app_apply]

/-- The change of rank monoid on simplices. -/
def eltOverV (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) {X : FinPt} {K : SimplexCategoryᵒᵖ}
    (e : EltV rA L X K) : EltV rB L X K :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => nrm rB L X (vecMap c X v) ((L.map (fibHomOver c φ hφ X v)).app K τ.1)

lemma eltOverV_nrm (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) {X : FinPt} {K : SimplexCategoryᵒᵖ}
    (v : Vec M X) (τ : (L.obj (fib rA X v)).obj K) :
    eltOverV c L φ hφ (nrm rA L X v τ) = nrm rB L X (vecMap c X v) ((L.map (fibHomOver c φ hφ X v)).app K τ) := by
  by_cases h : IsPt rA L X v τ
  · rw [nrm_of_pt rA L h, nrm_of_pt rB L (isPt_over c L φ hφ h)]
    rfl
  · rw [nrm_of_not rA L h]
    rfl

/-- **The corrected localization along a change of rank monoid.** -/
def locHomOverV (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) : locV rA L ⟶ locV rB L where
  hom :=
    { app X :=
        { app K := ⟨eltOverV c L φ hφ, rfl⟩
          naturality K K' θ := by
            refine Pointed.Hom.ext (funext fun e => ?_)
            rcases e with _ | ⟨v, τ⟩
            · rfl
            · change eltOverV c L φ hφ (nrm rA L X v ((L.obj (fib rA X v)).map θ τ.1)) =
                eltMapV rB L θ (nrm rB L X (vecMap c X v) ((L.map (fibHomOver c φ hφ X v)).app K τ.1))
              rw [eltOverV_nrm, eltMapV_nrm, NatTrans.naturality_apply] }
      naturality X Y f := by
        refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
        rcases e with _ | ⟨v, τ⟩
        · rfl
        · change eltOverV c L φ hφ (actW rA L f v (push f v) rfl τ.1) =
            eltActV rB L f K (nrm rB L X (vecMap c X v) ((L.map (fibHomOver c φ hφ X v)).app K τ.1))
          unfold actW
          rw [eltOverV_nrm, eltActV_nrm rB L f _ _ _ (push_vecMap c f v)]
          unfold actW
          rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← L.map_comp, ← L.map_comp,
            fibHomOver_fibMap] }

/-- `locHomOverV` lies over `Γ(c)`. -/
theorem locHomOverV_rank (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) :
    locHomOverV c L φ hφ ≫ locRankV rB L = locRankV rA L ≫ gammaMonoidMap c := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext fun K =>
    Pointed.Hom.ext (funext fun e => ?_))))
  rcases e with _ | ⟨v, τ⟩
  · exact (vecMap_zv c X).symm
  · exact eltRankV_nrm rB L _ _

variable {L} (η : 𝟭 SSet.{0} ⟶ L)

/-- **The units are natural along a change of rank monoid.** -/
theorem locUnitV_over (φ : A ⟶ B) (hφ : φ ≫ rB = rA ≫ gammaMonoidMap c) :
    φ ≫ locUnitV rB η = locUnitV rA η ≫ locHomOverV c L φ hφ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext fun K =>
    Pointed.Hom.ext (funext fun σ => ?_))))
  change unitW rB η (((φ.hom.app X).app K).toFun σ) _ rfl = eltOverV c L φ hφ (unitW rA η σ _ rfl)
  rw [unitW_congr rB η _ _ _ rfl (rk_over c φ hφ σ)]
  unfold unitW
  rw [eltOverV_nrm]
  congr 1
  exact congrArg (fun ψ => ψ.app K ⟨σ, rfl⟩) (η.naturality (fibHomOver c φ hφ X (rk rA σ)))

end Over

/-! ### The actual instance -/

variable (L : SSet.{0} ⥤ SSet.{0}) {L} (η : 𝟭 SSet.{0} ⟶ L)

variable (L) in
/-- The corrected componentwise localization of `KGeom`. -/
abbrev kLocV : GammaSpace.{0} := locV rankHom L

variable (L) in
/-- **The corrected componentwise localization of `S⁻¹𝒰`**, retaining its rank-zero virtual component. -/
abbrev sLocV : GammaSpace.{0} := locV sRank L

variable (L) in
/-- **The actual Γ-comparison** `kLocV L ⟶ sLocV L` along the strict unit `unitΓ`. -/
abbrev kLocVToS : kLocV L ⟶ sLocV L :=
  locHomOverV (Nat.castAddMonoidHom ℤ) L unitΓ sRank_unit_triangle

theorem kLocVToS_rank : kLocVToS L ≫ locRankV sRank L = locRankV rankHom L ≫ natToInt :=
  locHomOverV_rank _ L unitΓ sRank_unit_triangle

theorem kLocVToS_unit : unitΓ ≫ locUnitV sRank η = locUnitV rankHom η ≫ kLocVToS L :=
  locUnitV_over _ η unitΓ sRank_unit_triangle

variable (L) in
/-- The collapse of the corrected source onto the original `KLoc L`. -/
abbrev kLocVToK : kLocV L ⟶ KLoc L := colV rankHom L

theorem kLocVToK_rank : kLocVToK L ≫ kLocRank L = locRankV rankHom L := colV_rank rankHom L

end StableAdams.AlgebraicPermutativeCategories.RankLocal
