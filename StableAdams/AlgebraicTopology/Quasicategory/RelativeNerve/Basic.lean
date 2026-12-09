module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The relative nerve of an ordinary diagram

For a diagram `Y : B ⥤ sSet` of simplicial sets over a small category, `R_B Y → N B` has as
`q`-simplices a chain `b : [q] → B` together with, for every nonempty `J ⊆ [q]`, a simplex
`y_J : Δ[J] → Y(b(max J))` such that `y_J|_{Δ[I]} = Y(b(max I → max J)) y_I` for `I ⊆ J`. An operator
`θ : [p] → [q]` sends `(b, y)` to `(b θ, J ↦ y_{θ J} ∘ θ|_J)`. This is a simplicial set over `N B`,
natural in `Y`, compatible with restriction along base functors, and its strict fiber over an object
`b` is `Y(b)`. No Kan condition is used.
-/

open CategoryTheory Simplicial Opposite SSet

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RelNerve

variable {B : Type u} [SmallCategory B] (Y : B ⥤ SSet.{u})

/-! ### Faces and their transport -/

lemma face_map_le {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (J : Finset (Fin (p + 1))) :
    Subcomplex.range ((stdSimplex.face.{u} J).ι ≫ SSet.stdSimplex.map θ) ≤ stdSimplex.face (J.image θ.toOrderHom) := by
  rintro ⟨⟨d⟩⟩ _ ⟨⟨x, hx⟩, rfl⟩
  rw [stdSimplex.mem_face_iff] at hx ⊢
  intro i
  exact Finset.mem_image_of_mem _ (hx i)

/-- The restriction `θ|_J : Δ[J] → Δ[θ J]`. -/
noncomputable def restr {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (J : Finset (Fin (p + 1))) :
    (stdSimplex.face.{u} J : SSet.{u}) ⟶ stdSimplex.face (J.image θ.toOrderHom) :=
  Subcomplex.lift _ (face_map_le θ J)

/-- The inclusion `Δ[I] → Δ[J]` for `I ⊆ J`. -/
noncomputable abbrev incl {q : ℕ} {I J : Finset (Fin (q + 1))} (h : I ⊆ J) :
    (stdSimplex.face.{u} I : SSet.{u}) ⟶ stdSimplex.face J :=
  Subcomplex.homOfLE ((stdSimplex.face_le_face_iff I J).2 h)

lemma incl_restr {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) {I J : Finset (Fin (p + 1))} (h : I ⊆ J) :
    incl.{u} h ≫ restr θ J = restr θ I ≫ incl (Finset.image_subset_image h) := rfl

/-! ### Simplices of the relative nerve -/

/-- A `q`-simplex of `R_B Y`: a chain `b` and compatible simplices `y_J : Δ[J] → Y(b(max J))`. -/
structure Simp (q : ℕ) where
  /-- the base chain -/
  b : ComposableArrows B q
  /-- the simplices `y_J` -/
  y : ∀ (J : Finset (Fin (q + 1))) (hJ : J.Nonempty), (stdSimplex.face.{u} J : SSet.{u}) ⟶ Y.obj (b.obj (J.max' hJ))
  compat : ∀ (I J : Finset (Fin (q + 1))) (hI : I.Nonempty) (hJ : J.Nonempty) (h : I ⊆ J),
    incl h ≫ y J hJ = y I hI ≫ Y.map (b.map (homOfLE (Finset.max'_subset hI h)))

variable {Y}

lemma Simp.ext' {q : ℕ} {s t : Simp Y q} (hb : s.b = t.b)
    (hy : ∀ J hJ, s.y J hJ = t.y J hJ ≫ eqToHom (by rw [hb])) : s = t := by
  rcases s with ⟨b, y, hy₁⟩
  rcases t with ⟨b', y', hy₂⟩
  change b = b' at hb
  subst hb
  have : y = y' := funext fun J => funext fun hJ => (hy J hJ).trans (Category.comp_id _)
  subst this
  rfl

/-- Transport of `y_J` along an equality of subsets. -/
lemma Simp.y_congr {q : ℕ} (s : Simp Y q) {J J' : Finset (Fin (q + 1))} (e : J = J') (hJ : J.Nonempty)
    (hJ' : J'.Nonempty) :
    s.y J hJ = incl.{u} (e ▸ subset_refl J : J ⊆ J') ≫ s.y J' hJ' ≫ eqToHom (by subst e; rfl) := by
  subst e
  simp

lemma map_eqToHom_congr {q : ℕ} (b : ComposableArrows B q) {k₁ k₂ k₁' k₂' : Fin (q + 1)} (e₁ : k₁ = k₁')
    (e₂ : k₂ = k₂') (f : k₁ ⟶ k₂) (f' : k₁' ⟶ k₂') :
    Y.map (b.map f) ≫ eqToHom (by rw [e₂]) = eqToHom (by rw [e₁]) ≫ Y.map (b.map f') := by
  subst e₁ e₂
  rw [Subsingleton.elim f f']
  simp

variable (Y)

lemma max'_image_eq {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (J : Finset (Fin (p + 1))) (hJ : J.Nonempty) :
    (J.image θ.toOrderHom).max' (hJ.image _) = θ.toOrderHom (J.max' hJ) :=
  Finset.max'_image θ.toOrderHom.monotone J _

/-- **The operator action** `θ^*(b, y) = (b θ, J ↦ y_{θ J} ∘ θ|_J)`. -/
noncomputable def mapSimp {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (s : Simp Y q) : Simp Y p where
  b := s.b.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor
  y J hJ := restr θ J ≫ s.y (J.image θ.toOrderHom) (hJ.image _) ≫
    eqToHom (congrArg (fun k => Y.obj (s.b.obj k)) (max'_image_eq θ J hJ))
  compat I J hI hJ h := by
    rw [← Category.assoc, incl_restr, Category.assoc, ← Category.assoc (incl _), s.compat _ _ (hI.image _)]
    simp only [Category.assoc]
    congr 2
    exact map_eqToHom_congr s.b (max'_image_eq θ I hI) (max'_image_eq θ J hJ) _ _

variable {Y}

lemma comp_eqToHom_eqToHom {C : Type*} [Category C] {X Y Z W : C} (f : X ⟶ Y) (p : Y = Z) (q : Z = W)
    (r : Y = W) : f ≫ eqToHom p ≫ eqToHom q = f ≫ eqToHom r := by
  rw [eqToHom_trans]

lemma comp_eqToHom₂₃ {C : Type*} [Category C] {X Y Z W Z' W' : C} (f : X ⟶ Y) (p : Y = Z) (q : Z = W)
    (p' : Y = Z') (q' : Z' = W') (r' : W' = W) : f ≫ eqToHom p ≫ eqToHom q = f ≫ eqToHom p' ≫ eqToHom q' ≫ eqToHom r' := by
  subst p q p' q'; simp

lemma comp_eqToHom_eqToHom_self {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (p : Y = Z) (q : Z = Y) :
    f ≫ eqToHom p ≫ eqToHom q = f := by
  subst p; simp

lemma restr_id_incl {q : ℕ} (J : Finset (Fin (q + 1))) (h : J.image (𝟙 ⦋q⦌ : ⦋q⦌ ⟶ ⦋q⦌).toOrderHom ⊆ J) :
    restr.{u} (𝟙 ⦋q⦌) J ≫ incl h = 𝟙 _ := by
  rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.homOfLE_ι, restr, Subcomplex.lift_ι,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

lemma restr_comp_incl {p q r : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋r⦌) (J : Finset (Fin (p + 1)))
    (h : J.image (θ ≫ θ').toOrderHom ⊆ (J.image θ.toOrderHom).image θ'.toOrderHom) :
    restr.{u} (θ ≫ θ') J ≫ incl h = restr θ J ≫ restr θ' (J.image θ.toOrderHom) := by
  rw [← cancel_mono (Subcomplex.ι _)]
  simp only [restr, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
    CategoryTheory.Functor.map_comp]

lemma image_id' {q : ℕ} (J : Finset (Fin (q + 1))) : J.image (𝟙 ⦋q⦌ : ⦋q⦌ ⟶ ⦋q⦌).toOrderHom = J :=
  Finset.image_id

lemma image_comp' {p q r : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋r⦌) (J : Finset (Fin (p + 1))) :
    J.image (θ ≫ θ').toOrderHom = (J.image θ.toOrderHom).image θ'.toOrderHom := by
  rw [Finset.image_image]
  rfl

lemma mapSimp_id {q : ℕ} (s : Simp Y q) : mapSimp Y (𝟙 ⦋q⦌) s = s := by
  refine Simp.ext' rfl fun J hJ => ?_
  change restr (𝟙 ⦋q⦌) J ≫ s.y _ _ ≫ eqToHom _ = s.y J hJ ≫ eqToHom _
  rw [s.y_congr (image_id' J) (hJ.image _) hJ, ← Category.assoc, ← Category.assoc, restr_id_incl, Category.id_comp,
    Category.assoc]
  exact comp_eqToHom_eqToHom _ _ _ _

lemma mapSimp_comp {p q r : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋r⦌) (s : Simp Y r) :
    mapSimp Y (θ ≫ θ') s = mapSimp Y θ (mapSimp Y θ' s) := by
  refine Simp.ext' rfl fun J hJ => ?_
  change restr (θ ≫ θ') J ≫ s.y _ _ ≫ eqToHom _ =
    (restr θ J ≫ (restr θ' _ ≫ s.y _ _ ≫ eqToHom _) ≫ eqToHom _) ≫ eqToHom _
  rw [s.y_congr (image_comp' θ θ' J) _ ((hJ.image _).image _), ← Category.assoc, ← Category.assoc,
    restr_comp_incl]
  simp only [Category.assoc]
  exact congrArg (restr θ J ≫ ·) (congrArg (restr θ' _ ≫ ·) (comp_eqToHom₂₃ _ _ _ _ _ _))

variable (Y)

/-- **The relative nerve** `R_B Y`. -/
noncomputable def RN : SSet.{u} where
  obj U := Simp Y U.unop.len
  map θ := ↾fun s => mapSimp Y θ.unop s
  map_id U := by
    ext s
    exact mapSimp_id s
  map_comp θ θ' := by
    ext s
    exact mapSimp_comp θ'.unop θ.unop s

/-- **The projection** `R_B Y → N B`. -/
noncomputable def proj : RN Y ⟶ nerve B where
  app U := ↾fun s => (s : Simp Y U.unop.len).b
  naturality _ _ _ := rfl

variable {Y}

lemma Simp.y_eq_of_eq {q : ℕ} {t t' : Simp Y q} (e : t = t') (J : Finset (Fin (q + 1))) (hJ : J.Nonempty) :
    t.y J hJ = t'.y J hJ ≫ eqToHom (by rw [e]) := by
  subst e; simp

@[simp]
lemma proj_app {q : ℕ} (s : (RN Y).obj (op ⦋q⦌)) : (proj Y).app (op ⦋q⦌) s = (s : Simp Y q).b := rfl

/-! ### Naturality in the diagram -/

/-- Postcomposition with a natural map `φ : Y ⟶ Y'`. -/
@[simps]
def mapY {Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y') {q : ℕ} (s : Simp Y q) : Simp Y' q where
  b := s.b
  y J hJ := s.y J hJ ≫ φ.app _
  compat I J hI hJ h := by
    rw [← Category.assoc, s.compat I J hI hJ h, Category.assoc, φ.naturality, Category.assoc]

lemma mapY_mapSimp {Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y') {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (s : Simp Y q) :
    mapY φ (mapSimp Y θ s) = mapSimp Y' θ (mapY φ s) := by
  refine Simp.ext' rfl fun J hJ => ?_
  change (restr θ J ≫ s.y _ _ ≫ eqToHom _) ≫ φ.app _ = (restr θ J ≫ (s.y _ _ ≫ φ.app _) ≫ eqToHom _) ≫ eqToHom _
  simp only [Category.assoc, eqToHom_refl, Category.comp_id]
  congr 2
  exact (eqToHom_naturality (fun k => φ.app (s.b.obj k)) (max'_image_eq θ J hJ)).symm

/-- **Naturality in `Y`**: the induced map of relative nerves `R_B Y → R_B Y'` over `N B`. -/
noncomputable def map {Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y') : RN Y ⟶ RN Y' where
  app U := ↾fun s => mapY φ (s : Simp Y U.unop.len)
  naturality U V θ := by
    ext s
    exact mapY_mapSimp φ θ.unop s

lemma map_proj {Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y') : map φ ≫ proj Y' = proj Y := rfl

lemma map_id : map (𝟙 Y) = 𝟙 (RN Y) := by
  ext U s
  exact Simp.ext' rfl fun J hJ => by
    change s.y J hJ ≫ 𝟙 _ = s.y J hJ ≫ eqToHom _
    simp

lemma map_comp {Y' Y'' : B ⥤ SSet.{u}} (φ : Y ⟶ Y') (ψ : Y' ⟶ Y'') : map (φ ≫ ψ) = map φ ≫ map ψ := by
  ext U s
  exact Simp.ext' rfl fun J hJ => by
    change s.y J hJ ≫ (φ ≫ ψ).app _ = (s.y J hJ ≫ φ.app _ ≫ ψ.app _) ≫ eqToHom _
    simp

/-! ### Restriction along a base functor -/

section Base

variable {A : Type u} [SmallCategory A] (F : A ⥤ B)

/-- Restriction of base chains along `F`, keeping the simplices: `R_A (F ⋙ Y) → R_B Y`. -/
def baseSimp {q : ℕ} (s : Simp (F ⋙ Y) q) : Simp Y q where
  b := s.b ⋙ F
  y := s.y
  compat := s.compat

variable (Y) in
/-- **Naturality in base functors**: `R_A (F ⋙ Y) → R_B Y`, covering `N F : N A → N B`. -/
noncomputable def baseMap : RN (F ⋙ Y) ⟶ RN Y where
  app U := ↾fun s => baseSimp F (s : Simp (F ⋙ Y) U.unop.len)
  naturality _ _ _ := rfl

lemma baseMap_proj : baseMap Y F ≫ proj Y = proj (F ⋙ Y) ≫ nerveMap F := rfl

/-- **The relative nerve of the restricted diagram is the pullback relative nerve.** -/
theorem baseMap_isPullback : IsPullback (baseMap Y F) (proj (F ⋙ Y)) (proj Y) (nerveMap F) := by
  refine IsPullback.of_forall_isPullback_app fun U => ?_
  obtain ⟨⟨q⟩⟩ := U
  rw [Limits.Types.isPullback_iff]
  refine ⟨rfl, fun s s' ⟨h₁, h₂⟩ => ?_, fun t a e => ?_⟩
  · change (s : Simp (F ⋙ Y) q).b = (s' : Simp (F ⋙ Y) q).b at h₂
    exact Simp.ext' h₂ fun J hJ => Simp.y_eq_of_eq (t := baseSimp F s) (t' := baseSimp F s') h₁ J hJ
  · rcases t with ⟨tb, ty, tc⟩
    change tb = a ⋙ F at e
    subst e
    exact ⟨(⟨a, ty, tc⟩ : Simp (F ⋙ Y) q), rfl, rfl⟩

end Base

/-! ### The strict fiber -/

section Fiber

variable (b : B)

/-- The vertex `b` of `N B`, as a map `Δ[0] → N B`; all its simplices are constant chains. -/
def pt : (Δ[0] : SSet.{u}) ⟶ nerve B where
  app _ := ↾fun _ => (Functor.const _).obj b
  naturality _ _ _ := rfl

/-- The map to the point. -/
def toPt (X : SSet.{u}) : X ⟶ Δ[0] := SSet.const (stdSimplex.const 0 0 _)

lemma pt_subsingleton {m : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj m) : x = y :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))

instance isIso_face_univ (q : ℕ) : IsIso (stdSimplex.face.{u} (Finset.univ : Finset (Fin (q + 1)))).ι := by
  rw [stdSimplex.face_univ]
  exact inferInstanceAs (IsIso (Subcomplex.topIso _).hom)

variable (Y) in
/-- The simplex of the fiber attached to `x ∈ Y(b)_q`: the constant chain at `b` and
`y_J = x|_{Δ[J]}`. -/
noncomputable def fiberSimp {q : ℕ} (x : (Y.obj b).obj (op ⦋q⦌)) : Simp Y q where
  b := (Functor.const _).obj b
  y J _ := (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm x
  compat I J hI hJ h := by
    rw [Functor.const_obj_map]
    erw [Y.map_id, Category.comp_id]
    rfl

variable (Y) in
/-- The inclusion of the fiber `Y(b) → R_B Y`. -/
noncomputable def fiberIncl : Y.obj b ⟶ RN Y where
  app U := ↾fun x => fiberSimp Y b (q := U.unop.len) x
  naturality U V θ := by
    ext x
    refine Simp.ext' rfl fun J hJ => ?_
    change (fiberSimp Y b ((Y.obj b).map θ x)).y J hJ = (mapSimp Y θ.unop (fiberSimp Y b x)).y J hJ ≫ eqToHom _
    change (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm ((Y.obj b).map θ x) =
      (restr θ.unop J ≫ ((stdSimplex.face _).ι ≫ SSet.yonedaEquiv.symm x) ≫ eqToHom _) ≫ eqToHom _
    simp only [Category.assoc, restr, Subcomplex.lift_ι_assoc, yonedaEquiv_symm_naturality_left_assoc]
    exact congrArg ((stdSimplex.face J).ι ≫ ·) (comp_eqToHom_eqToHom_self _ _ _).symm

/-- **The strict fiber of `R_B Y → N B` over `b` is exactly `Y(b)`.** -/
theorem fiber_isPullback :
    IsPullback (fiberIncl Y b) (toPt (Y.obj b)) (proj Y) (pt b) := by
  refine IsPullback.of_forall_isPullback_app fun U => ?_
  obtain ⟨⟨q⟩⟩ := U
  rw [Limits.Types.isPullback_iff]
  refine ⟨rfl, fun x x' ⟨h₁, _⟩ => ?_, fun s _ e => ?_⟩
  · have h := Simp.y_eq_of_eq h₁ Finset.univ Finset.univ_nonempty
    simp only [eqToHom_refl, Category.comp_id] at h
    change (stdSimplex.face _).ι ≫ SSet.yonedaEquiv.symm x = (stdSimplex.face _).ι ≫ SSet.yonedaEquiv.symm x' at h
    exact SSet.yonedaEquiv.symm.injective ((cancel_epi _).1 h)
  · rcases s with ⟨sb, sy, sc⟩
    change sb = (Functor.const _).obj b at e
    subst e
    refine ⟨SSet.yonedaEquiv (inv (stdSimplex.face Finset.univ).ι ≫ sy Finset.univ Finset.univ_nonempty), ?_,
      pt_subsingleton _ _⟩
    refine Simp.ext' rfl fun J hJ => ?_
    change (stdSimplex.face J).ι ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = sy J hJ ≫ eqToHom _
    rw [Equiv.symm_apply_apply]
    change _ = sy J hJ ≫ 𝟙 _
    rw [Category.comp_id]
    have hc := sc J Finset.univ hJ Finset.univ_nonempty (Finset.subset_univ J)
    rw [Functor.const_obj_map] at hc
    erw [Y.map_id, Category.comp_id] at hc
    rw [← hc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (stdSimplex.face Finset.univ).ι, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl

end Fiber

end RelNerve

end StableAdams.SectionedFibrationClassification
