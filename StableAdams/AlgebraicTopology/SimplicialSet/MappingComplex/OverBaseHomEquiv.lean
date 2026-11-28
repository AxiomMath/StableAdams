module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBase
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.LastVertex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Slice.ProductCone
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping complexes over a base: maps from arbitrary sources, restriction, postcomposition

For `q : Z → S` and `c : C → S`, maps `K → Map_S(C, Z)` are the maps `C × K → Z` over `C × K → C → S`
(`homEquiv`), naturally in `K`. Under this description restriction along `i : A → C` is precomposition
with `i × K` and postcomposition with a map `f : E → F` over `S` is postcomposition with `f`.
Restriction is taken with an explicit target base `a` and a proof of `i ≫ c = a`, which avoids
dependent rewriting of bases.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

namespace FibWeak

open SSet MapOver

section General

variable {S Z : SSet.{u}} (q : Z ⟶ S)

/-- **Maps into `Map_S(C, Z)`** from an arbitrary `K` are the maps `C × K → Z` over `S`. -/
noncomputable def homEquiv (C : SSet.{u}) (c : C ⟶ S) (K : SSet.{u}) :
    (K ⟶ MapS q C c) ≃ {g : C ⊗ K ⟶ Z // g ≫ q = fst _ _ ≫ c} where
  toFun g := ⟨uncurry (g ≫ incl q C c), by
    rw [← uncurry_natural_right, Category.assoc, incl_map, ← Category.assoc, uncurry_natural_left]
    unfold name
    rw [uncurry_curry, ← Category.assoc]
    congr 1⟩
  invFun f := pullback.lift (curry f.1) (toUnit _) (by
    rw [← curry_natural_right, f.2]
    unfold name
    rw [← curry_natural_left]
    congr 1)
  left_inv g := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact curry_uncurry _
    · exact toUnit_unique _ _
  right_inv f := Subtype.ext (by
    refine (congrArg uncurry (pullback.lift_fst _ _ _)).trans ?_
    exact uncurry_curry _)

variable {q}

lemma homEquiv_val {C : SSet.{u}} {c : C ⟶ S} {K : SSet.{u}} (h : K ⟶ MapS q C c) :
    (homEquiv q C c K h).1 = uncurry (h ≫ incl q C c) := rfl

lemma homEquiv_comp {C : SSet.{u}} {c : C ⟶ S} {K K' : SSet.{u}} (θ : K' ⟶ K) (h : K ⟶ MapS q C c) :
    (homEquiv q C c K' (θ ≫ h)).1 = C ◁ θ ≫ (homEquiv q C c K h).1 := by
  rw [homEquiv_val, homEquiv_val, Category.assoc, uncurry_natural_left]

lemma hom_ext {C : SSet.{u}} {c : C ⟶ S} {K : SSet.{u}} {h h' : K ⟶ MapS q C c}
    (e : (homEquiv q C c K h).1 = (homEquiv q C c K h').1) : h = h' :=
  (homEquiv q C c K).injective (Subtype.ext e)

@[simp]
lemma homEquiv_symm_val {C : SSet.{u}} {c : C ⟶ S} {K : SSet.{u}}
    (g : {g : C ⊗ K ⟶ Z // g ≫ q = fst _ _ ≫ c}) :
    (homEquiv q C c K ((homEquiv q C c K).symm g)).1 = g.1 := by
  rw [Equiv.apply_symm_apply]

variable (q)

/-- **Restriction** along `i : A → C`, with an explicit base `a = i ≫ c`. -/
noncomputable def resE {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) (a : A ⟶ S) (h : i ≫ c = a) :
    MapS q C c ⟶ MapS q A a :=
  pullback.lift (incl q C c ≫ (pre i).app Z) (pullback.snd _ _) (by
    subst h
    rw [Category.assoc, pre_comm_ihom_map, ← Category.assoc, incl_map, Category.assoc, name_pre])

lemma resE_eq_res {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) : resE q i c (i ≫ c) rfl = res q i c := rfl

variable {q}

lemma homEquiv_resE {A C K : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) (a : A ⟶ S) (e : i ≫ c = a)
    (h : K ⟶ MapS q C c) :
    (homEquiv q A a K (h ≫ resE q i c a e)).1 = i ▷ K ≫ (homEquiv q C c K h).1 := by
  rw [homEquiv_val, homEquiv_val, Category.assoc, resE, pullback.lift_fst, ← Category.assoc,
    uncurry_pre_app]

lemma resE_comp {A B C : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C) (c : C ⟶ S) (b : B ⟶ S) (a : A ⟶ S)
    (e₁ : j ≫ c = b) (e₂ : i ≫ b = a) (e₃ : (i ≫ j) ≫ c = a) :
    resE q j c b e₁ ≫ resE q i b a e₂ = resE q (i ≫ j) c a e₃ := by
  apply hom_ext
  rw [homEquiv_resE, ← Category.id_comp (resE q j c b e₁), homEquiv_resE, ← Category.id_comp (resE q _ c a e₃),
    homEquiv_resE, ← Category.assoc, comp_whiskerRight]

lemma resE_id {C : SSet.{u}} (c : C ⟶ S) (e : 𝟙 C ≫ c = c) : resE q (𝟙 C) c c e = 𝟙 _ := by
  apply hom_ext
  rw [← Category.id_comp (resE q _ c c e), homEquiv_resE, id_whiskerRight, Category.id_comp]

lemma resE_congr {A C : SSet.{u}} {i i' : A ⟶ C} (hi : i = i') (c : C ⟶ S) (a : A ⟶ S) (e : i ≫ c = a)
    (e' : i' ≫ c = a) : resE q i c a e = resE q i' c a e' := by
  subst hi; rfl

instance resE_isIso {A C : SSet.{u}} (i : A ⟶ C) [IsIso i] (c : C ⟶ S) (a : A ⟶ S) (e : i ≫ c = a) :
    IsIso (resE q i c a e) :=
  ⟨⟨resE q (inv i) a c (by rw [← e, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]),
    by rw [resE_comp _ _ _ _ _ _ _ (by rw [IsIso.inv_hom_id, Category.id_comp]),
      resE_congr (IsIso.inv_hom_id i) _ _ _ (Category.id_comp _), resE_id],
    by rw [resE_comp _ _ _ _ _ _ _ (by rw [IsIso.hom_inv_id, Category.id_comp]),
      resE_congr (IsIso.hom_inv_id i) _ _ _ (Category.id_comp _), resE_id]⟩⟩

/-- **Postcomposition** with a map `f : E → F` over `S`. -/
noncomputable def post {E F : SSet.{u}} (p : E ⟶ S) (q : F ⟶ S) (f : E ⟶ F) (hf : f ≫ q = p)
    (C : SSet.{u}) (c : C ⟶ S) : MapS p C c ⟶ MapS q C c :=
  pullback.lift (incl p C c ≫ (ihom C).map f) (pullback.snd _ _) (by
    rw [Category.assoc, ← Functor.map_comp, hf, incl_map])

section Post

variable {E F : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} {f : E ⟶ F} (hf : f ≫ q = p)

lemma homEquiv_post {C K : SSet.{u}} (c : C ⟶ S) (h : K ⟶ MapS p C c) :
    (homEquiv q C c K (h ≫ post p q f hf C c)).1 = (homEquiv p C c K h).1 ≫ f := by
  rw [homEquiv_val, homEquiv_val, Category.assoc, post, pullback.lift_fst, ← Category.assoc,
    uncurry_natural_right]

lemma resE_post {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) (a : A ⟶ S) (e : i ≫ c = a) :
    resE p i c a e ≫ post p q f hf A a = post p q f hf C c ≫ resE q i c a e := by
  apply hom_ext
  rw [homEquiv_post, homEquiv_resE, ← Category.id_comp (resE p i c a e), homEquiv_resE,
    ← Category.id_comp (post p q f hf C c), homEquiv_post, Category.assoc]

end Post

end General

/-! ### Vertices and edges of mapping complexes -/

section Vertices

variable {S Z : SSet.{u}} {q : Z ⟶ S} {C : SSet.{u}} {c : C ⟶ S}

lemma fst_lift_toPt (C : SSet.{u}) : fst C (Δ[0] : SSet.{u}) ≫ lift (𝟙 C) (MapOver.toPt C) = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (ProductCone.toPt_ext _ _)

/-- The map `C → Z` named by a vertex of `Map_S(C, Z)`. -/
noncomputable def toMap (x : (MapS q C c) _⦋0⦌) : C ⟶ Z :=
  lift (𝟙 C) (MapOver.toPt C) ≫ (homEquiv q C c Δ[0] (yonedaEquiv.symm x)).1

lemma toMap_over (x : (MapS q C c) _⦋0⦌) : toMap x ≫ q = c := by
  rw [toMap, Category.assoc, (homEquiv q C c Δ[0] (yonedaEquiv.symm x)).2, ← Category.assoc, lift_fst,
    Category.id_comp]

/-- The vertex of `Map_S(C, Z)` named by a map `φ : C → Z` over `S`. -/
noncomputable def ofMap (φ : C ⟶ Z) (hφ : φ ≫ q = c) : (MapS q C c) _⦋0⦌ :=
  yonedaEquiv ((homEquiv q C c Δ[0]).symm ⟨fst _ _ ≫ φ, by rw [Category.assoc, hφ]⟩)

lemma homEquiv_vertex (x : (MapS q C c) _⦋0⦌) :
    (homEquiv q C c Δ[0] (yonedaEquiv.symm x)).1 = fst _ _ ≫ toMap x := by
  rw [toMap, ← Category.assoc, fst_lift_toPt, Category.id_comp]

@[simp]
lemma toMap_ofMap (φ : C ⟶ Z) (hφ : φ ≫ q = c) : toMap (ofMap φ hφ) = φ := by
  rw [toMap, ofMap, Equiv.symm_apply_apply, homEquiv_symm_val, ← Category.assoc, lift_fst,
    Category.id_comp]

lemma ofMap_toMap (x : (MapS q C c) _⦋0⦌) : ofMap (toMap x) (toMap_over x) = x := by
  apply yonedaEquiv.symm.injective
  rw [ofMap, Equiv.symm_apply_apply]
  apply hom_ext
  rw [homEquiv_symm_val, homEquiv_vertex]

lemma eq_of_toMap {x y : (MapS q C c) _⦋0⦌} (h : toMap x = toMap y) : x = y := by
  rw [← ofMap_toMap x, ← ofMap_toMap y]
  congr 1

lemma toMap_post {E F : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} {f : E ⟶ F} (hf : f ≫ q = p)
    (x : (MapS p C c) _⦋0⦌) : toMap ((post p q f hf C c).app _ x) = toMap x ≫ f := by
  rw [toMap, toMap, ← yonedaEquiv_symm_comp, homEquiv_post, Category.assoc]

/-- The homotopy `C × Δ[1] → Z` over `S` named by a `1`-simplex of `Map_S(C, Z)`. -/
noncomputable def toHtpy (e : (MapS q C c) _⦋1⦌) : C ⊗ Δ[1] ⟶ Z :=
  (homEquiv q C c Δ[1] (yonedaEquiv.symm e)).1

lemma toHtpy_over (e : (MapS q C c) _⦋1⦌) : toHtpy e ≫ q = fst _ _ ≫ c :=
  (homEquiv q C c Δ[1] (yonedaEquiv.symm e)).2

/-- The `1`-simplex of `Map_S(C, Z)` named by a homotopy over `S`. -/
noncomputable def ofHtpy (H : C ⊗ Δ[1] ⟶ Z) (hH : H ≫ q = fst _ _ ≫ c) : (MapS q C c) _⦋1⦌ :=
  yonedaEquiv ((homEquiv q C c Δ[1]).symm ⟨H, hH⟩)

@[simp]
lemma toHtpy_ofHtpy (H : C ⊗ Δ[1] ⟶ Z) (hH : H ≫ q = fst _ _ ≫ c) : toHtpy (ofHtpy H hH) = H := by
  rw [toHtpy, ofHtpy, Equiv.symm_apply_apply, homEquiv_symm_val]

lemma toPt_δ (C : SSet.{u}) (j : Fin 2) :
    MapOver.toPt C ≫ stdSimplex.δ j = SSet.const (stdSimplex.obj₀Equiv.{u}.symm (j.succAbove 0)) := by
  ext U x
  apply stdSimplex.objEquiv.injective
  ext k : 3
  rfl

lemma toMap_δ (e : (MapS q C c) _⦋1⦌) (j : Fin 2) :
    toMap ((MapS q C c).δ j e) =
      lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (j.succAbove 0))) ≫ toHtpy e := by
  rw [toMap, ← stdSimplex.δ_comp_yonedaEquiv_symm, homEquiv_comp, toHtpy, ← Category.assoc,
    lift_whiskerLeft, toPt_δ]

lemma ι₀_toHtpy (e : (MapS q C c) _⦋1⦌) : SSet.ι₀ ≫ toHtpy e = toMap ((MapS q C c).δ 1 e) := by
  rw [toMap_δ]
  rfl

lemma ι₁_toHtpy (e : (MapS q C c) _⦋1⦌) : SSet.ι₁ ≫ toHtpy e = toMap ((MapS q C c).δ 0 e) := by
  rw [toMap_δ]
  rfl

end Vertices

/-! ### Fiber maps -/

/-- **The fiber map** `E_b → F_b` of a map `f : E → F` over `B`, at a vertex `b` of `B`. -/
noncomputable def fibMap {B E F : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (f : E ⟶ F) (hf : f ≫ q = p)
    (b : B _⦋0⦌) : (ContrFiber.fib p b : SSet.{u}) ⟶ (ContrFiber.fib q b : SSet.{u}) :=
  ContrFiber.fibLift q b ((ContrFiber.fib p b).ι ≫ f) (by rw [Category.assoc, hf, ContrFiber.fib_ι_q])

@[reassoc (attr := simp)]
lemma fibMap_ι {B E F : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (f : E ⟶ F) (hf : f ≫ q = p) (b : B _⦋0⦌) :
    fibMap p q f hf b ≫ (ContrFiber.fib q b).ι = (ContrFiber.fib p b).ι ≫ f := rfl

end FibWeak

end StableAdams.SectionedFibrationClassification
