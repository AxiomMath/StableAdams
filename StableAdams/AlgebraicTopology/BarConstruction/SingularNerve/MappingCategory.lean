module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rows of the singular nerve as nerves of mapping categories

For a category `A` internal to CGWH spaces and a compactly generated space `D`, the **mapping category**
`MapObj A D` has objects the continuous maps `D → A.Ob`, arrows `a ⟶ b` the continuous maps `f : D → A.Mor` with
`src ∘ f = a`, `tgt ∘ f = b`, and pointwise identities and composites (continuous by
`continuous_comp_fam`).

* `rowEquiv A D k : C(D, A.Level k) ≃ ComposableArrows (MapObj A D) k`: a continuous family of composable strings is a
  composable string of continuous families (`toMapStr`, `ofMapStr`, via `continuous_obj`,
  `continuous_arr` and `continuous_toLevel_iff`);
* **`rowIso A m`**: for `D = Δᵐ`, the row `k ↦ Sing_m(N_k A)` of the singular bisimplicial set is isomorphic to the
  nerve of `MapObj A Δᵐ`, naturally in `k`;
* `mapFun Φ`: a continuous internal functor induces a functor of mapping categories, and **`rowIso_naturality`**: the
  row map of `Φ` corresponds to `nerveMap (mapFun Φ)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowCat

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The mapping category -/

section MapCat

variable (A : ContArrowCat.{0}) (D : Type) [TopologicalSpace D] [UCompactlyGeneratedSpace.{0} D]

/-- Objects of the mapping category: continuous maps `D → A.Ob`. -/
@[ext]
structure MapObj where
  f : C(D, A.Ob)

/-- Arrows of the mapping category. -/
@[ext]
structure MapHom (a b : MapObj A D) where
  val : C(D, A.Mor)
  src_eq : ∀ t, A.src (val t) = a.f t
  tgt_eq : ∀ t, A.tgt (val t) = b.f t

variable {A D}

theorem ident_comp_gen (x : A.Mor) (a : A.Ob) (h : A.src x = a) (hc : A.tgt (A.ident a) = A.src x) :
    A.comp (A.ident a) x hc = x := by
  subst h; exact A.ident_comp x

theorem comp_ident_gen (x : A.Mor) (b : A.Ob) (h : A.tgt x = b) (hc : A.tgt x = A.src (A.ident b)) :
    A.comp x (A.ident b) hc = x := by
  subst h; exact A.comp_ident x

/-- The identity of the mapping category. -/
def mapId (a : MapObj A D) : MapHom A D a a :=
  ⟨⟨fun t => A.ident (a.f t), A.continuous_ident.comp a.f.continuous⟩, fun _ => A.src_ident _,
    fun _ => A.tgt_ident _⟩

/-- The composition of the mapping category. -/
def mapComp {a b c : MapObj A D} (g : MapHom A D a b) (h : MapHom A D b c) : MapHom A D a c :=
  ⟨⟨fun t => A.comp (g.val t) (h.val t) ((g.tgt_eq t).trans (h.src_eq t).symm),
      continuous_comp_fam g.val.continuous h.val.continuous _⟩,
    fun t => (A.src_comp _ _ _).trans (g.src_eq t), fun t => (A.tgt_comp _ _ _).trans (h.tgt_eq t)⟩

instance mapCategory : Category (MapObj A D) where
  Hom := MapHom A D
  id := mapId
  comp := mapComp
  id_comp g := MapHom.ext (ContinuousMap.ext fun t => ident_comp_gen _ _ (g.src_eq t) _)
  comp_id g := MapHom.ext (ContinuousMap.ext fun t => comp_ident_gen _ _ (g.tgt_eq t) _)
  assoc f g h := MapHom.ext (ContinuousMap.ext fun t => A.assoc _ _ _ _ _)

@[simp] theorem mapId_val (a : MapObj A D) (t : D) : (𝟙 a : MapHom A D a a).val t = A.ident (a.f t) := rfl

@[simp] theorem mapComp_val {a b c : MapObj A D} (g : a ⟶ b) (h : b ⟶ c) (t : D) :
    (g ≫ h : MapHom A D a c).val t = A.comp ((g : MapHom A D a b).val t) ((h : MapHom A D b c).val t)
      (((g : MapHom A D a b).tgt_eq t).trans ((h : MapHom A D b c).src_eq t).symm) := rfl

theorem mapHom_ext {a b : MapObj A D} {g h : a ⟶ b} (e : ∀ t, (g : MapHom A D a b).val t = (h : MapHom A D a b).val t) :
    g = h :=
  MapHom.ext (ContinuousMap.ext e)

theorem mapEqToHom_comp_comp_val {a a' b b' : MapObj A D} (h₁ : a = a') (g : a' ⟶ b') (h₂ : b' = b) (t : D) :
    (eqToHom h₁ ≫ g ≫ eqToHom h₂ : MapHom A D a b).val t = (g : MapHom A D a' b').val t := by
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-! ### Strings of continuous families -/

/-- The arrow of a composable string along a morphism of `Fin (k+1)`. -/
theorem map_val_eq_arr {k : ℕ} (F : A.Level k) {i j : Fin (k + 1)} (g : i ⟶ j) :
    ((F.map g : _ ⟶ _) : ArrowCat.Hom _ _ _).val = arr F i j (leOfHom g) := by
  rw [show g = homOfLE (leOfHom g) from Subsingleton.elim _ _]

theorem continuous_map_val {k : ℕ} {i j : Fin (k + 1)} (g : i ⟶ j) :
    Continuous fun F : A.Level k => ((F.map g : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  have : (fun F : A.Level k => ((F.map g : _ ⟶ _) : ArrowCat.Hom _ _ _).val) =
      fun F => arr F i j (leOfHom g) := funext fun F => map_val_eq_arr F g
  rw [this]
  exact continuous_arr (j.1 - i.1) i j (leOfHom g) (by have := Fin.le_def.1 (leOfHom g); omega)

/-- A continuous family of composable strings, as a composable string of continuous families. -/
def toMapStr {k : ℕ} (σ : C(D, A.Level k)) : ComposableArrows (MapObj A D) k where
  obj i := ⟨⟨fun t => ((σ t).obj i : A.Ob), (continuous_obj i).comp σ.continuous⟩⟩
  map {i j} g := ⟨⟨fun t => (((σ t).map g : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
      (continuous_map_val g).comp σ.continuous⟩,
    fun t => ((σ t).map g : ArrowCat.Hom _ _ _).src_eq, fun t => ((σ t).map g : ArrowCat.Hom _ _ _).tgt_eq⟩
  map_id i := mapHom_ext fun t => by
    change (((σ t).map (𝟙 i) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp g h := mapHom_ext fun t => by
    change (((σ t).map (g ≫ h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- The composable string at a point of a string of continuous families. -/
def evalStr {k : ℕ} (G : ComposableArrows (MapObj A D) k) (t : D) : A.Level k where
  obj i := (G.obj i).f t
  map {i j} g := ⟨(G.map g : MapHom A D _ _).val t, (G.map g : MapHom A D _ _).src_eq t,
    (G.map g : MapHom A D _ _).tgt_eq t⟩
  map_id i := ArrowCat.hom_ext (by
    change (G.map (𝟙 i) : MapHom A D _ _).val t = A.ident _
    rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp g h := ArrowCat.hom_ext (by
    change (G.map (g ≫ h) : MapHom A D _ _).val t = _
    rw [CategoryTheory.Functor.map_comp]; rfl)

theorem continuous_evalStr {k : ℕ} (G : ComposableArrows (MapObj A D) k) : Continuous (evalStr G) := by
  rw [continuous_toLevel_iff]
  exact (continuous_pi fun i => (G.obj i).f.continuous).prodMk
    (continuous_pi fun i => (G.map' i (i + 1) : MapHom A D _ _).val.continuous)

/-- A composable string of continuous families, as a continuous family of composable strings. -/
def ofMapStr {k : ℕ} (G : ComposableArrows (MapObj A D) k) : C(D, A.Level k) :=
  ⟨evalStr G, continuous_evalStr G⟩

variable (A D) in
/-- **Continuous families of strings are strings of continuous families.** -/
def rowEquiv (k : ℕ) : C(D, A.Level k) ≃ ComposableArrows (MapObj A D) k where
  toFun := toMapStr
  invFun := ofMapStr
  left_inv σ := ContinuousMap.ext fun t => CategoryTheory.Functor.ext (fun _ => rfl) fun i j g =>
    ArrowCat.hom_ext (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
  right_inv G := CategoryTheory.Functor.ext (fun _ => rfl) fun i j g =>
    mapHom_ext fun t => (mapEqToHom_comp_comp_val _ _ _ t).symm

/-! ### Functoriality -/

variable {B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

/-- The functor of mapping categories induced by a continuous internal functor. -/
def mapFun : MapObj A D ⥤ MapObj B D where
  obj a := ⟨⟨fun t => Φ.obMap (a.f t), Φ.continuous_obMap.comp a.f.continuous⟩⟩
  map {a b} g := ⟨⟨fun t => Φ.morMap ((g : MapHom A D a b).val t), Φ.continuous_morMap.comp (g : MapHom A D a b).val.continuous⟩,
    fun t => (Φ.src_morMap _).trans (congrArg _ ((g : MapHom A D a b).src_eq t)),
    fun t => (Φ.tgt_morMap _).trans (congrArg _ ((g : MapHom A D a b).tgt_eq t))⟩
  map_id a := mapHom_ext fun t => Φ.morMap_ident _
  map_comp g h := mapHom_ext fun t => Φ.morMap_comp _ _ _

end MapCat

/-! ### The row isomorphism -/

section Row

variable (A : ContArrowCat.{0}) (m : ℕ)

/-- The simplex `Δᵐ`. -/
abbrev Dm (m : ℕ) : Type := stdSimplex ℝ (Fin (m + 1))

/-- Mathlib's structure model of the standard simplex is homeomorphic to `Dm m`. -/
def dmHomeo (m : ℕ) : Convexity.StdSimplex ℝ (Fin (m + 1)) ≃ₜ Dm m where
  toFun w := ⟨w.weights, fun i => w.weights_nonneg i, w.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := fun i => by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv w := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    exact continuous_subtype_val.congr fun x => by ext; simp

/-- The row `k ↦ Sing_m(N_k A)` of the singular bisimplicial set. -/
abbrev row : SSet.{0} := ((flipFunctor _ _ _).obj A.singBisimplicial).obj (op ⦋m⦌)

/-- The level equivalence of the row with the nerve of the mapping category. -/
def rowLevelEquiv (k : SimplexCategoryᵒᵖ) : (row A m).obj k ≃ (nerve (MapObj A (Dm m))).obj k :=
  ((TopCat.toSSetObjEquiv (A.internalNerve.obj k) (op ⦋m⦌)).trans
    ((dmHomeo m).continuousMapCongr (Homeomorph.refl _))).trans (rowEquiv A (Dm m) k.unop.len)

/-- **The row of the singular bisimplicial set is the nerve of the mapping category.** -/
def rowIso : row A m ≅ nerve (MapObj A (Dm m)) :=
  NatIso.ofComponents (fun k => (rowLevelEquiv A m k).toIso) fun {k k'} θ => by
    ext σ
    rfl

theorem rowIso_hom_app (k : SimplexCategoryᵒᵖ) (σ : (row A m).obj k) :
    (rowIso A m).hom.app k σ = toMapStr ((dmHomeo m).continuousMapCongr (Homeomorph.refl _)
      (TopCat.toSSetObjEquiv (A.internalNerve.obj k) (op ⦋m⦌) σ)) := rfl

variable {A} {B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

/-- The row of the singular nerve map of `Φ`. -/
abbrev rowMap : row A m ⟶ row B m :=
  ((flipFunctor _ _ _).map (Functor.whiskerRight Φ.nerveMap TopCat.toSSet)).app (op ⦋m⦌)

/-- **The row map is the nerve of the functor of mapping categories.** -/
theorem rowIso_naturality :
    rowMap m Φ ≫ (rowIso B m).hom = (rowIso A m).hom ≫ nerveMap (mapFun (D := Dm m) Φ) := by
  ext k σ
  rfl

end Row

end StableAdams.ConnectiveComplexKTheory.KGeom
