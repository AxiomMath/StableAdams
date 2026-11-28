module

public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.BoundedProCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Columns
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The component map of a constant simplicial scheme in a range of degrees

With the bounded realization lemma (`Diag.proCohSurj_diag_of_columns`,
`Diag.proCohInj_diag_of_columns`) the degrees used in the column reduction are explicit:

* `proCohSurj_compNT_of_columns`, `proCohInj_compNT_of_columns`: the diagonal component map is
  pro-surjective on `Hᴺ` if the columns are pro-surjective at `p + n ≤ N` and pro-injective at
  `p + n ≤ N + 1`, and pro-injective on `Hᴺ` if they are pro-surjective at `p + n < N` and
  pro-injective at `p + n ≤ N`;
* `AnalyticLocalAcyclicLe k N Z`: every class of `Hᵍ⁺¹(Sing Z^{an}; k)` with `q + 1 ≤ N` dies on
  some étale surjection onto `Z`;
* **`proCohSurj_const_le`**, **`proCohInj_const_le`**: for a constant simplicial scheme `cY`, the
  analytic component map `ρ` is pro-surjective on `Hⁿ` for `n ≤ N` and pro-injective on `Hⁿ` for
  `n ≤ N + 1`, given local acyclicity in degrees `≤ N` and the `H⁰` component comparison of the terms
  of the rigid hypercoverings.

The field-wise transports (`proCohSurj_of_iso`, `proCohSurj_whiskerLeft`,
`proCohSurj_of_whiskerLeft_equiv` and their injectivity forms) are the halves of the existing
transports of `ProCohIso`.
-/

noncomputable section

universe u v w v' w'

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

variable {k : Type u} [Field k]

section iso

variable {J : Type v} [Category.{w} J] {F G F' G' : J ⥤ SSet.{u}}

theorem proCohSurj_of_iso {n : ℕ} (α : F ⟶ G) (α' : F' ⟶ G') (eF : F ≅ F') (eG : G ≅ G')
    (hc : α ≫ eG.hom = eF.hom ≫ α') (h : ProCohSurj k α n) : ProCohSurj k α' n := by
  have hc' : α' ≫ eG.inv = eF.inv ≫ α := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  intro j c
  obtain ⟨j', f, d, hd⟩ := h j (Hmap k (eF.hom.app j) n c)
  refine ⟨j', f, Hmap k (eG.inv.app j') n d, ?_⟩
  rw [← Hmap_comp_apply, ← NatTrans.comp_app, hc', NatTrans.comp_app, Hmap_comp_apply, hd,
    ← Hmap_comp_apply, ← Hmap_comp_apply]
  congr 2
  simp

theorem proCohInj_of_iso {n : ℕ} (α : F ⟶ G) (α' : F' ⟶ G') (eF : F ≅ F') (eG : G ≅ G')
    (hc : α ≫ eG.hom = eF.hom ≫ α') (h : ProCohInj k α n) : ProCohInj k α' n := by
  intro j d hd
  have hd' : Hmap k (α.app j) n (Hmap k (eG.hom.app j) n d) = 0 := by
    rw [← Hmap_comp_apply, ← NatTrans.comp_app, hc, NatTrans.comp_app, Hmap_comp_apply, hd,
      map_zero]
  obtain ⟨j', f, hf⟩ := h j _ hd'
  refine ⟨j', f, ?_⟩
  have := congrArg (Hmap k (eG.inv.app j') n) hf
  rw [map_zero, ← Hmap_comp_apply, ← Hmap_comp_apply] at this
  refine Eq.trans ?_ this
  congr 2
  simp

end iso

section whisker

variable {I : Type v'} [Category.{w'} I] [IsCofiltered I] {J : Type v} [Category.{w} J]
  [∀ a b : J, Subsingleton (a ⟶ b)] (L : I ⥤ J) (hL : ∀ j, ∃ i, Nonempty (L.obj i ⟶ j))
  {F G : J ⥤ SSet.{u}} (α : F ⟶ G)

include hL in
theorem proCohSurj_whiskerLeft {n : ℕ} (h : ProCohSurj k α n) :
    ProCohSurj k (Functor.whiskerLeft L α) n := by
  intro i c
  obtain ⟨j', f, d, hd⟩ := h (L.obj i) c
  obtain ⟨i'', ⟨g⟩⟩ := hL j'
  let i₀ := IsCofiltered.min i i''
  refine ⟨i₀, IsCofiltered.minToLeft i i'', Hmap k (G.map (L.map
    (IsCofiltered.minToRight i i'') ≫ g)) n d, ?_⟩
  change Hmap k (α.app (L.obj i₀)) n _ = Hmap k (F.map (L.map _)) n c
  rw [← Hmap_comp_apply, ← α.naturality, Hmap_comp_apply, hd, ← Hmap_comp_apply, ← F.map_comp]
  congr 3
  exact Subsingleton.elim _ _

include hL in
theorem proCohInj_whiskerLeft {n : ℕ} (h : ProCohInj k α n) :
    ProCohInj k (Functor.whiskerLeft L α) n := by
  intro i d hd
  obtain ⟨j', f, hf⟩ := h (L.obj i) d hd
  obtain ⟨i'', ⟨g⟩⟩ := hL j'
  refine ⟨IsCofiltered.min i i'', IsCofiltered.minToLeft i i'', ?_⟩
  change Hmap k (G.map (L.map _)) n d = 0
  rw [show L.map (IsCofiltered.minToLeft i i'') = L.map (IsCofiltered.minToRight i i'') ≫ g ≫ f
    from Subsingleton.elim _ _, G.map_comp, G.map_comp, Hmap_comp_apply, Hmap_comp_apply, hf,
    map_zero, map_zero]

end whisker

section equiv

variable {J' : Type v'} [Category.{w'} J'] {J : Type v} [Category.{w} J] (e : J' ⥤ J)
  [e.IsEquivalence] {F G : J ⥤ SSet.{u}} (α : F ⟶ G)

/-- **Pro-surjectivity descends along an equivalence of index categories.** -/
theorem proCohSurj_of_whiskerLeft_equiv {n : ℕ} (h : ProCohSurj k (Functor.whiskerLeft e α) n) :
    ProCohSurj k α n := by
  intro j c
  let φ := e.objObjPreimageIso j
  obtain ⟨i', g, d, hd⟩ := h (e.objPreimage j) (Hmap k (F.map φ.hom) n c)
  refine ⟨e.obj i', e.map g ≫ φ.hom, d, ?_⟩
  refine hd.trans ?_
  change Hmap k (F.map (e.map g)) n (Hmap k (F.map φ.hom) n c) = _
  rw [← Hmap_comp_apply, ← F.map_comp]

/-- **Pro-injectivity descends along an equivalence of index categories.** -/
theorem proCohInj_of_whiskerLeft_equiv {n : ℕ} (h : ProCohInj k (Functor.whiskerLeft e α) n) :
    ProCohInj k α n := by
  intro j d hd
  let φ := e.objObjPreimageIso j
  have hd' : Hmap k (α.app (e.obj (e.objPreimage j))) n (Hmap k (G.map φ.hom) n d) = 0 := by
    rw [Hmap_app_map, hd, map_zero]
  obtain ⟨i', g, hg⟩ := h (e.objPreimage j) _ hd'
  refine ⟨e.obj i', e.map g ≫ φ.hom, ?_⟩
  rw [G.map_comp, Hmap_comp_apply]
  exact hg

end equiv

end ConstCoh

namespace Artin

open AnalyticMiddle LiftOver Diag Diag.Assembly SheafCech ConstCoh

/-! ### Bounded column reduction for the component map -/

section columns

variable {B : Scheme.{0}} {An : Over B ⥤ TopCat.{0}} (κ : An ⟶ Over.forget B ⋙ Scheme.forgetToTop)
  {J : Type*} [Category J] (F : J ⥤ (SimplexCategoryᵒᵖ ⥤ Over B)) {k : Type} [Field k]

/-- **Bounded column reduction, surjectivity half.** -/
theorem proCohSurj_compNT_of_columns (N : ℕ)
    (hS : ∀ p n, p + n ≤ N → ProCohSurj k (Functor.whiskerLeft (F ⋙
      (evaluation SimplexCategoryᵒᵖ (Over B)).obj (op ⦋p⦌)) (compT κ)) n)
    (hI : ∀ p n, p + n ≤ N + 1 → ProCohInj k (Functor.whiskerLeft (F ⋙
      (evaluation SimplexCategoryᵒᵖ (Over B)).obj (op ⦋p⦌)) (compT κ)) n) :
    ProCohSurj k (Functor.whiskerLeft F (compNT κ)) N :=
  proCohSurj_of_iso _ _ (Iso.refl _) (diagPIso F) (cBisF_diag κ F)
    (proCohSurj_diag_of_columns (cBisF κ F) N hS hI)

/-- **Bounded column reduction, injectivity half.** -/
theorem proCohInj_compNT_of_columns (N : ℕ)
    (hS : ∀ p n, p + n < N → ProCohSurj k (Functor.whiskerLeft (F ⋙
      (evaluation SimplexCategoryᵒᵖ (Over B)).obj (op ⦋p⦌)) (compT κ)) n)
    (hI : ∀ p n, p + n ≤ N → ProCohInj k (Functor.whiskerLeft (F ⋙
      (evaluation SimplexCategoryᵒᵖ (Over B)).obj (op ⦋p⦌)) (compT κ)) n) :
    ProCohInj k (Functor.whiskerLeft F (compNT κ)) N :=
  proCohInj_of_iso _ _ (Iso.refl _) (diagPIso F) (cBisF_diag κ F)
    (proCohInj_diag_of_columns (cBisF κ F) N hS hI)

variable {F} (G : J ⥤ Over B)

/-- A column is pro-injective in every positive degree: the target is constant. -/
theorem proCohInj_col_succ (q : ℕ) : ProCohInj k (Functor.whiskerLeft G (compT κ)) (q + 1) :=
  fun j d _ => ⟨j, 𝟙 j, by rw [constH_succ_eq_zero k _ q d, map_zero]⟩

/-- A column is pro-surjective in degree `q + 1` when its classes die after refinement. -/
theorem proCohSurj_col_succ (q : ℕ)
    (hkill : ∀ j (c : H k ((An ⋙ TopCat.toSSet).obj (G.obj j)) (q + 1)),
      ∃ (j' : J) (f : j' ⟶ j), Hmap k ((An ⋙ TopCat.toSSet).map (G.map f)) (q + 1) c = 0) :
    ProCohSurj k (Functor.whiskerLeft G (compT κ)) (q + 1) := by
  intro j c
  obtain ⟨j', f, hc⟩ := hkill j c
  exact ⟨j', f, 0, by rw [map_zero]; exact hc.symm⟩

end columns

/-! ### Local acyclicity in a range of degrees -/

variable (k : Type) [Field k]

/-- **Analytic local acyclicity in degrees `≤ N`.** -/
def AnalyticLocalAcyclicLe (N : ℕ) (Z : Over SpecC) : Prop :=
  ∀ (q : ℕ), q + 1 ≤ N → ∀ c : H k (TopCat.toSSet.obj (ptFunctor.obj Z)) (q + 1),
    ∃ (W : Over SpecC) (g : W ⟶ Z), Etale g.left ∧ Surjective g.left ∧
      Hmap k (TopCat.toSSet.map (ptFunctor.map g)) (q + 1) c = 0

section artin

variable (Y : Over SpecC) [IsLocallyNoetherian Y.left]
  (hres : ∀ z : Y.left, Nonempty (Y.left.residueField z ⟶ CommRingCat.of ℂ))

include hres in
/-- **Bounded column kills from local acyclicity and rigid refinement.** -/
theorem col_killLe {N : ℕ} (hLA : ∀ (R : PointedRigidHypercover ℂ Y.left) (p : ℕ),
      AnalyticLocalAcyclicLe k N (((FY Y).obj R).obj (op ⦋p⦌)))
    (p q : ℕ) (hq : q + 1 ≤ N) (R : PointedRigidHypercover ℂ Y.left)
    (c : H k ((ptFunctor ⋙ TopCat.toSSet).obj
      (((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)).obj R)) (q + 1)) :
    ∃ (R' : PointedRigidHypercover ℂ Y.left) (f : R' ⟶ R),
      Hmap k ((ptFunctor ⋙ TopCat.toSSet).map
        (((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)).map f)) (q + 1) c = 0 := by
  obtain ⟨W, g, hge, hgs, hc⟩ := hLA R p q hq c
  let Wy : Over Y.left := Over.mk (g.left ≫ (R.obj.W.obj (op ⦋p⦌)).hom)
  let gy : Wy ⟶ R.obj.W.obj (op ⦋p⦌) := Over.homMk g.left
  obtain ⟨R', f, h, hh⟩ := rigid_refine_through hres R p gy ⟨hge, hgs⟩
  refine ⟨R', f, ?_⟩
  let h' : ((FY Y).obj R').obj (op ⦋p⦌) ⟶ W := Over.homMk h.left (by
    have e1 : h.left ≫ (g.left ≫ (R.obj.W.obj (op ⦋p⦌)).hom) = (R'.obj.W.obj (op ⦋p⦌)).hom :=
      Over.w h
    have e2 : g.left ≫ ((R.obj.W.obj (op ⦋p⦌)).hom ≫ Y.hom) = W.hom := Over.w g
    change h.left ≫ W.hom = (R'.obj.W.obj (op ⦋p⦌)).hom ≫ Y.hom
    rw [← e2, ← e1, Category.assoc]
    exact congrArg (h.left ≫ ·) (Category.assoc _ _ _).symm)
  have hfac : ((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)).map f =
      h' ≫ g := by
    ext : 1
    exact (congrArg CommaMorphism.left hh).symm
  rw [hfac, Functor.map_comp, Hmap_comp_apply]
  change Hmap k (TopCat.toSSet.map (ptFunctor.map h')) (q + 1)
    (Hmap k (TopCat.toSSet.map (ptFunctor.map g)) (q + 1) c) = 0
  rw [hc, map_zero]

variable {N : ℕ} (hLA : ∀ (R : PointedRigidHypercover ℂ Y.left) (p : ℕ),
      AnalyticLocalAcyclicLe k N (((FY Y).obj R).obj (op ⦋p⦌)))
  (h0 : ∀ (R : PointedRigidHypercover ℂ Y.left) (p : ℕ),
      AnalyticPi0Coh k (((FY Y).obj R).obj (op ⦋p⦌)))

include hres hLA h0

lemma col_surj_le (p n : ℕ) (hn : n ≤ N) :
    ProCohSurj k (Functor.whiskerLeft ((FY Y) ⋙
      (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)) (compT ptκ)) n := by
  cases n with
  | zero => exact (proCohIso_col_zero ptκ ((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)) (fun R => h0 R p)).surj
  | succ q => exact proCohSurj_col_succ ptκ ((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)) q (col_killLe k Y hres hLA p q hn)

omit hres hLA in
lemma col_inj_all (p n : ℕ) :
    ProCohInj k (Functor.whiskerLeft ((FY Y) ⋙
      (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)) (compT ptκ)) n := by
  cases n with
  | zero => exact (proCohIso_col_zero ptκ ((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)) (fun R => h0 R p)).inj
  | succ q => exact proCohInj_col_succ ptκ ((FY Y) ⋙ (evaluation SimplexCategoryᵒᵖ (Over SpecC)).obj (op ⦋p⦌)) q

/-- **The constant comparison is pro-surjective on `Hⁿ`, `n ≤ N`**, from local acyclicity in
degrees `≤ N` and the `H⁰` component comparison of the terms of the rigid hypercoverings. -/
theorem proCohSurj_const_le (n : ℕ) (hn : n ≤ N) :
    ProCohSurj k (analyticρh ℂ (cY Y)) n :=
  proCohSurj_of_whiskerLeft_equiv (cE Y) _
    (proCohSurj_compNT_of_columns ptκ (FY Y) n
      (fun p m hpm => col_surj_le k Y hres hLA h0 p m (by omega))
      (fun p m _ => col_inj_all k Y h0 p m))

/-- **The constant comparison is pro-injective on `Hⁿ`, `n ≤ N + 1`.** -/
theorem proCohInj_const_le (n : ℕ) (hn : n ≤ N + 1) :
    ProCohInj k (analyticρh ℂ (cY Y)) n :=
  proCohInj_of_whiskerLeft_equiv (cE Y) _
    (proCohInj_compNT_of_columns ptκ (FY Y) n
      (fun p m hpm => col_surj_le k Y hres hLA h0 p m (by omega))
      (fun p m _ => col_inj_all k Y h0 p m))

end artin

end Artin

end StableAdams.EtaleHomotopyType
