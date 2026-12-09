module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.HomCube
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.LeftAnodyne
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.LastVertex
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceThroughInterval
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The initial vertex of a nerve is left anodyne

For a small category `C` with an initial object `c₀`, the vertex `{c₀} ↪ N C` (`vtx`) is a retract of its initial
cylinder `(N C × {0}) ∪ ({c₀} × Δ[1]) ↪ N C × Δ[1]` (`vtxRetract`): the section is `x ↦ (x, 1)` and the retraction is
the nerve of the contraction functor `H : C × [1] → C` of the natural transformation `c₀ → id`
(`(c, 0) ↦ c₀`, `(c, 1) ↦ c`; `contrN`). Hence **`vtx_leftAnodyne`**. This generalizes the `Δ[m]` case
(`StableAdams.SectionedFibrationClassification.MapOverL.firstV_leftAnodyne`) and is used for initial evaluation of homotopy limits over under-categories.
-/

open CategoryTheory MonoidalCategory Limits Simplicial MorphismProperty Opposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.NerveInit

open SSet StableAdams.SectionedFibrationClassification

universe u

variable {C : Type u} [SmallCategory C] {c0 : C} (t : IsInitial c0)

/-- `(c, 0) ↦ c₀`, `(c, 1) ↦ c`. -/
def Hobj (x : C × Fin 2) : C := if x.2 = 0 then c0 else x.1

omit [SmallCategory C] in
theorem Hobj_zero {x : C × Fin 2} (hx : x.2 = 0) : Hobj (c0 := c0) x = c0 := by simp [Hobj, hx]

omit [SmallCategory C] in
theorem Hobj_ne {x : C × Fin 2} (hx : x.2 ≠ 0) : Hobj (c0 := c0) x = x.1 := by simp [Hobj, hx]

include t in
theorem hom_eq_of_zero {x : C × Fin 2} (hx : x.2 = 0) {Z : C} (g g' : (Hobj (c0 := c0) x) ⟶ Z) : g = g' := by
  have h : Hobj (c0 := c0) x = c0 := Hobj_zero hx
  revert g g'
  rw [h]
  exact fun g g' => t.hom_ext g g'

theorem snd_ne_zero {x y : C × Fin 2} (f : x ⟶ y) (hx : x.2 ≠ 0) : y.2 ≠ 0 := fun hy => hx (by
  have := f.2.le
  rw [hy] at this
  exact Fin.le_zero_iff.1 this)

/-- The map part of the contraction functor. -/
def Hmap {x y : C × Fin 2} (f : x ⟶ y) : Hobj (c0 := c0) x ⟶ Hobj (c0 := c0) y :=
  if hx : x.2 = 0 then eqToHom (Hobj_zero hx) ≫ t.to _
  else eqToHom (Hobj_ne hx) ≫ f.1 ≫ eqToHom (Hobj_ne (snd_ne_zero f hx)).symm

/-- **The contraction functor** `C × [1] → C` of the natural transformation `c₀ → id`. -/
def H : C × Fin 2 ⥤ C where
  obj := Hobj
  map := Hmap t
  map_id x := by
    by_cases hx : x.2 = 0
    · exact hom_eq_of_zero t hx _ _
    · simp only [Hmap, hx, ↓reduceDIte, prod_id_fst, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {x y z} f g := by
    by_cases hx : x.2 = 0
    · exact hom_eq_of_zero t hx _ _
    · have hy := snd_ne_zero f hx
      simp only [Hmap, hx, hy, ↓reduceDIte, prod_comp_fst, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]

theorem H_obj_one (c : C) : (H t).obj (c, 1) = c := rfl

/-- **The contraction** `N C × Δ[1] → N C`. -/
def contrN : nerve C ⊗ Δ[1] ⟶ nerve C where
  app U := ↾fun xt => Functor.prod' xt.1 (stdSimplex.objEquiv xt.2).toOrderHom.monotone.functor ⋙ H t
  naturality U V θ := by
    ext xt
    rfl

/-- The vertex `c₀ : Δ[0] → N C`. -/
def vtx (c0 : C) : (Δ[0] : SSet.{u}) ⟶ nerve C := yonedaEquiv.symm (ComposableArrows.mk₀ c0)

include t in
theorem hom_eq_of_eq {X Z : C} (h : X = c0) (g g' : X ⟶ Z) : g = g' := by
  subst h
  exact t.hom_ext g g'

/-- The point `(c₀, 1)` of the initial cylinder. -/
def ptMap0 : (Δ[0] : SSet.{u}) ⟶ nerve C ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (vtx c0) (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))

/-- `x ↦ (x, 1)`. -/
def oneSec : nerve C ⟶ nerve C ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (MapOver.toPt _ ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))

variable (c0) in
/-- The initial cylinder of the vertex `c₀`. -/
abbrev cyl0 : (nerve C ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (Subcomplex.range (vtx c0)).unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)

theorem ptMap0_mem {U : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj U) :
    (ptMap0 (c0 := c0)).app U x ∈ (cyl0 c0).obj U :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨x, rfl⟩)

theorem contrN_cyl {U : SimplexCategoryᵒᵖ} (xt : (nerve C ⊗ Δ[1] : SSet.{u}).obj U) (h : xt ∈ (cyl0 c0).obj U)
    (y : (Δ[0] : SSet.{u}).obj U) : (contrN t).app U xt = (vtx c0).app U y := by
  have hobj : ∀ i, (Functor.prod' xt.1 (stdSimplex.objEquiv xt.2).toOrderHom.monotone.functor ⋙ H t).obj i = c0 := by
    intro i
    change Hobj (xt.1.obj i, (stdSimplex.objEquiv xt.2).toOrderHom i) = c0
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h1 | ⟨z, hz⟩
    · rw [CubeNerve.mem_horn10] at h1
      rw [h1]
      exact Hobj_zero (by simp [CubeNerve.cst])
    · rw [← hz]
      change (if _ then c0 else c0) = c0
      split_ifs <;> rfl
  refine CategoryTheory.Functor.ext hobj (fun i j f => hom_eq_of_eq t (hobj i) _ _)

theorem prod_one_H {p : ℕ} (y : Fin (p + 1) ⥤ C) (τ : Fin (p + 1) →o Fin 2) (hτ : ∀ i, τ i = 1) :
    Functor.prod' y τ.monotone.functor ⋙ H t = y := by
  refine CategoryTheory.Functor.ext (fun i => Hobj_ne (c0 := c0) (x := (y.obj i, τ i)) (by rw [hτ i]; show (1 : Fin 2) ≠ 0; decide))
    (fun i j f => ?_)
  have hi : ¬ τ i = 0 := by rw [hτ i]; decide
  dsimp only [CategoryTheory.Functor.comp_map, H]
  simp only [Hmap, Functor.prod'_obj, Monotone.functor_obj, hi, ↓reduceDIte, Functor.prod'_map]

theorem oneSec_contrN : oneSec ≫ contrN t = 𝟙 (nerve C) := by
  ext U x
  exact prod_one_H t (p := U.unop.len) x _ (fun _ => rfl)

/-- **The vertex `c₀` is a retract of its initial cylinder.** -/
def vtxRetract : RetractArrow (vtx c0) (cyl0 c0).ι where
  i := Arrow.homMk (Subcomplex.lift (ptMap0 (c0 := c0)) (by rintro U _ ⟨x, rfl⟩; exact ptMap0_mem x)) oneSec (by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · ext U x
      rfl)
  r := Arrow.homMk (MapOver.toPt _) (contrN t) (by
    ext U x
    exact (contrN_cyl t x.1 x.2 _).symm)
  retract := by
    apply Arrow.hom_ext
    · ext U x
      apply stdSimplex.objEquiv.injective
      ext k : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    · exact oneSec_contrN t

instance : Mono (vtx (C := C) c0) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y _
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact Subsingleton.elim (α := Fin 1) _ _

include t in
/-- **The initial vertex of the nerve of a category with an initial object is left anodyne.** -/
theorem vtx_leftAnodyne : leftAnodyne (vtx (C := C) c0) :=
  haveI : leftAnodyne.{u}.IsStableUnderRetracts := inferInstanceAs (leftFibrations.llp.IsStableUnderRetracts)
  MorphismProperty.of_retract (vtxRetract t)
    (leftAnodyne_leftCylinder (Subcomplex.range (vtx (C := C) c0)).ι
      (Subcomplex.unionProd.pushoutObjObj (Subcomplex.range (vtx (C := C) c0)) (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.NerveInit
