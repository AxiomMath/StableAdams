module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import StableAdams.CategoryTheory.Monoidal.Permutative.Continuous
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The continuous arrow-string nerve of an internal category in CGWH spaces

For a category `A` internal to compactly generated weak Hausdorff spaces (continuous source,
target, identity, and composition out of the k-ified pullback), the `n`-th level of its
nerve is the set of strings of `n` composable arrows, topologized as the k-ification of the
subspace of the finite product of vertex and arrow coordinates. Every simplicial operator is
continuous, because each arrow of a restricted string is an iterated composite (or an
identity) of the original arrows. This gives a simplicial CGWH space `internalNerve A`, and
continuous internal functors act on it.
-/

open CategoryTheory TopologicalSpace Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace ContArrowCat

variable (A : ContArrowCat.{u})

/-- Vertex and consecutive-arrow coordinates of a composable string. -/
def coords (n : ℕ) (F : ComposableArrows A.Obj n) : (Fin (n + 1) → A.Ob) × (Fin n → A.Mor) :=
  (fun i => F.obj i, fun i => ((F.map' i (i + 1) : _ ⟶ _) : ArrowCat.Hom _ _ _).val)

lemma coords_injective (n : ℕ) : Function.Injective (A.coords n) := by
  intro F G h
  have hobj : ∀ i, F.obj i = G.obj i := fun i => congrFun (congrArg Prod.fst h) i
  refine ComposableArrows.ext hobj (fun i hi => ArrowCat.hom_ext ?_)
  rw [ArrowCat.eqToHom_comp_comp_eqToHom_val]
  exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩

/-- The `n`-th level of the internal nerve. -/
abbrev Level (n : ℕ) : Type u := ComposableArrows A.Obj n

instance (n : ℕ) : TopologicalSpace (A.Level n) :=
  @compactlyGenerated.{u} (A.Level n) (induced (A.coords n) inferInstance)

instance (n : ℕ) : UCompactlyGeneratedSpace.{u} (A.Level n) :=
  @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (A.Level n) (induced (A.coords n) inferInstance)

variable {A}

lemma isWeakHausdorff_induced {X Y : Type u} [TopologicalSpace Y] (hY : IsWeakHausdorff Y)
    (f : X → Y) (hf : Function.Injective f) : @IsWeakHausdorff X (induced f inferInstance) := by
  let _ : TopologicalSpace X := induced f inferInstance
  intro K g
  have hc : Continuous f := continuous_induced_dom
  have h := hY K ⟨f ∘ g, hc.comp g.continuous⟩
  have : Set.range g = f ⁻¹' Set.range (f ∘ g) := by
    ext x
    simp only [Set.mem_range, Set.mem_preimage, Function.comp]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨k, hf hk⟩
  rw [this]
  exact h.preimage hc

variable (A)

/-- Each level of the internal nerve is weak Hausdorff. -/
theorem isWeakHausdorff_level (n : ℕ) : IsWeakHausdorff (A.Level n) := by
  have hprod : IsWeakHausdorff ((Fin (n + 1) → A.Ob) × (Fin n → A.Mor)) :=
    (isWeakHausdorff_pi₀ _ fun _ => A.whOb).prod (isWeakHausdorff_pi₀ _ fun _ => A.whMor)
  exact @IsWeakHausdorff.kification (A.Level n) (induced (A.coords n) inferInstance)
    (isWeakHausdorff_induced (X := A.Level n) hprod (A.coords n) (A.coords_injective n))

/-! ### Continuity on levels -/

variable {A}

lemma continuous_comp_fam {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {g h : T → A.Mor} (hg : Continuous g) (hh : Continuous h)
    (hgh : ∀ t, A.tgt (g t) = A.src (h t)) :
    Continuous fun t => A.comp (g t) (h t) (hgh t) := by
  let k : T → {p : A.Mor × A.Mor // A.tgt p.1 = A.src p.2} := fun t => ⟨(g t, h t), hgh t⟩
  have hk : Continuous k := (hg.prodMk hh).subtype_mk _
  have : @Continuous T _ _ (compactlyGenerated.{u} {p : A.Mor × A.Mor // A.tgt p.1 = A.src p.2}) k :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T _ _).1 hk
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} _) _ _ _ A.continuous_comp this

lemma continuous_coords (n : ℕ) : Continuous fun F : A.Level n => A.coords n F :=
  @Continuous.comp (A.Level n) (A.Level n) _ _ (induced (A.coords n) inferInstance) _ _ _
    continuous_induced_dom
    (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (A.Level n) (induced (A.coords n) inferInstance))

lemma continuous_obj {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun F : A.Level n => ((F : ComposableArrows A.Obj n).obj i : A.Ob) :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_coords n))

/-- The arrow `F_i → F_j` of a composable string, `i ≤ j`. -/
abbrev arr {n : ℕ} (F : A.Level n) (i j : Fin (n + 1)) (h : i ≤ j) : A.Mor :=
  ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val

lemma continuous_arr_succ {n : ℕ} (k : ℕ) (hk : k < n) :
    Continuous fun F : A.Level n => arr F ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp) :=
  (continuous_apply (⟨k, hk⟩ : Fin n)).comp (continuous_snd.comp (continuous_coords n))

/-- Every arrow of a composable string is a continuous function of the string: it is an
iterated composite of consecutive arrows, or an identity. -/
lemma continuous_arr {n : ℕ} : ∀ (d : ℕ) (i j : Fin (n + 1)) (h : i ≤ j), (j : ℕ) = i + d →
    Continuous fun F : A.Level n => arr F i j h
  | 0, i, j, h, hd => by
    obtain rfl : i = j := Fin.ext (by omega)
    have : (fun F : A.Level n => arr F i i h) = fun F => A.ident (F.obj i : A.Ob) := by
      funext F
      unfold arr
      rw [show (homOfLE h : i ⟶ i) = 𝟙 i from Subsingleton.elim _ _, F.map_id]; rfl
    rw [this]
    exact A.continuous_ident.comp (continuous_obj i)
  | d + 1, i, j, h, hd => by
    let k : Fin (n + 1) := ⟨i + d, by omega⟩
    have hik : i ≤ k := by simp [k, Fin.le_def]
    have hkj : k ≤ j := by simp [k, Fin.le_def]; omega
    have ih := continuous_arr d i k hik rfl
    have hc : Continuous fun F : A.Level n => arr F k j hkj := by
      have := continuous_arr_succ (A := A) (n := n) (i + d) (by omega)
      convert this using 3
      exact Fin.ext (by simp; omega)
    have : (fun F : A.Level n => arr F i j h) = fun F => A.comp (arr F i k hik) (arr F k j hkj)
        (((F.map (homOfLE hik) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq.trans
          ((F.map (homOfLE hkj) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq.symm) := by
      funext F
      unfold arr
      rw [show (homOfLE h : i ⟶ j) = homOfLE hik ≫ homOfLE hkj from Subsingleton.elim _ _,
        F.map_comp]; rfl
    rw [this]
    exact continuous_comp_fam ih hc _

/-- A map from a compactly generated space into a level is continuous iff all vertex and
consecutive-arrow coordinates are. -/
lemma continuous_toLevel_iff {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {n : ℕ} (g : T → A.Level n) :
    Continuous g ↔ Continuous fun t => A.coords n (g t) := by
  exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (A.Level n) _
    (induced (A.coords n) inferInstance) _ g).symm.trans continuous_induced_rng

/-! ### The simplicial structure -/

/-- The simplicial operator `θ^*` on composable strings. -/
def levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    A.Level n → A.Level m :=
  fun F => (F : ComposableArrows A.Obj n).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor

theorem continuous_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    Continuous (A.levelMap θ) := by
  rw [continuous_toLevel_iff]
  refine (continuous_pi fun i => continuous_obj _).prodMk (continuous_pi fun i => ?_)
  have hle := θ.toOrderHom.monotone
    (show (⟨i, by omega⟩ : Fin (m + 1)) ≤ ⟨i + 1, by omega⟩ by simp [Fin.le_def])
  have := continuous_arr (A := A) (n := n) _ _ _ hle (Nat.add_sub_cancel' hle).symm
  convert this using 2 with F
  exact congrArg (fun φ => ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (Subsingleton.elim _ _)

variable (A)

/-- **The internal nerve** as a simplicial CGWH space: levels `A.Level n`, operators `θ^*`. -/
def internalNerve : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj Δ := TopCat.of (A.Level Δ.unop.len)
  map θ := TopCat.ofHom ⟨A.levelMap θ.unop, A.continuous_levelMap θ.unop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each level of the internal nerve is compactly generated weak Hausdorff. -/
theorem internalNerve_cgwh (Δ : SimplexCategoryᵒᵖ) :
    UCompactlyGeneratedSpace.{u} ((A.internalNerve).obj Δ) ∧
      IsWeakHausdorff ((A.internalNerve).obj Δ) :=
  ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (A.Level Δ.unop.len)),
    A.isWeakHausdorff_level Δ.unop.len⟩

/-- The underlying simplicial set of the internal nerve is the ordinary nerve of the
underlying category. -/
theorem internalNerve_forget : A.internalNerve ⋙ forget TopCat = nerve A.Obj := rfl

/-- The constant string at an object, the basepoint in each level. -/
def constString (a : A.Ob) (n : ℕ) : A.Level n := (Functor.const _).obj (a : A.Obj)

lemma levelMap_constString (a : A.Ob) {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    A.levelMap θ (A.constString a n) = A.constString a m := rfl

end ContArrowCat

/-- A continuous internal functor between internal categories in CGWH spaces. -/
structure ContArrowFunctor (A B : ContArrowCat.{u}) where
  obMap : A.Ob → B.Ob
  morMap : A.Mor → B.Mor
  continuous_obMap : Continuous obMap
  continuous_morMap : Continuous morMap
  src_morMap : ∀ f, B.src (morMap f) = obMap (A.src f)
  tgt_morMap : ∀ f, B.tgt (morMap f) = obMap (A.tgt f)
  morMap_ident : ∀ a, morMap (A.ident a) = B.ident (obMap a)
  morMap_comp : ∀ f g h, morMap (A.comp f g h) =
    B.comp (morMap f) (morMap g) (by rw [tgt_morMap, src_morMap, h])

namespace ContArrowFunctor

variable {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B)

/-- The underlying functor of a continuous internal functor. -/
def toFunctor : A.Obj ⥤ B.Obj where
  obj a := Φ.obMap a
  map f := ⟨Φ.morMap (f : ArrowCat.Hom _ _ _).val, by rw [Φ.src_morMap, f.src_eq],
    by rw [Φ.tgt_morMap, f.tgt_eq]⟩
  map_id a := ArrowCat.hom_ext (Φ.morMap_ident a)
  map_comp f g := ArrowCat.hom_ext (Φ.morMap_comp _ _ _)

/-- The action on a level of the internal nerve. -/
def levelMap (n : ℕ) : A.Level n → B.Level n := fun F => F ⋙ Φ.toFunctor

theorem continuous_levelMap (n : ℕ) : Continuous (Φ.levelMap n) := by
  rw [ContArrowCat.continuous_toLevel_iff]
  refine (continuous_pi fun i => Φ.continuous_obMap.comp (ContArrowCat.continuous_obj i)).prodMk
    (continuous_pi fun i => Φ.continuous_morMap.comp ?_)
  exact ContArrowCat.continuous_arr (A := A) 1 _ _ _ rfl

/-- A continuous internal functor induces a map of simplicial CGWH spaces. -/
def nerveMap : A.internalNerve ⟶ B.internalNerve where
  app Δ := TopCat.ofHom ⟨Φ.levelMap Δ.unop.len, Φ.continuous_levelMap _⟩
  naturality _ _ _ := rfl

end ContArrowFunctor

end StableAdams.SectionedFibrationClassification
