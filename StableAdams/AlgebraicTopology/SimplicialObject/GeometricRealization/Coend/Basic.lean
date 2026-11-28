module

public import StableAdams.Topology.Homotopy.Telescope.Collapse
public import Mathlib.Topology.Category.CompactlyGenerated
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.TopologicalSimplexModels

@[expose] public section

/-!
# Ordinary and compactly generated simplicial coends (`proper-simplicial-space-coend-model`)

For a simplicial space `Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}`:

* `Q Z` is the **ordinary topological quotient**
  `∐ₙ Zₙ × Δⁿ / ((Z(α) z, t) ∼ (z, α_* t))`, `α : [m] → [n]`, where `Δⁿ = SimplexCategory.toTop.obj n`
  is the finite coordinate simplex and `α_*` sums barycentric coordinates over the fibres
  (`Gen`, `Rel`, `Q`): ordinary disjoint union, ordinary products, ordinary quotient;
* `Qk Z = k Q(Z)` is its kification (`StableAdams.ArithmeticFractureSquare.CompactTest.kify`), with **no weak-Hausdorff
  reflection**;
* `QT Z N` is the coend restricted to degrees `≤ N` (`N : ℤ`, so `QT Z (-1) = ∅`);
* the latching diagram at `n` (`LatchIdx n`, `latchDiag`), the ordinary latching colimit `L_n Z` and
  `ℓ_n : L_n Z → Z_n` (`latchObj`, `latchMap`), and `IsProperSimplicialSpace`;
* for a bisimplicial set `K`, `T K = k(∫^{[p],[q]} K_{p,q} · (Δᵖ × Δ^q))` (`BiGen`, `BiRel`, `T`).

No weak-Hausdorff or product-preservation claim is part of these definitions.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- The coordinate simplex `Δⁿ` (Mathlib's `SimplexCategory.toTop`, `ULift` of the standard
simplex). -/
abbrev Δ (n : SimplexCategory) : Type u := SimplexCategory.toTop.{u}.obj n

/-- Barycentric coordinates. -/
def coord {n : SimplexCategory} (t : Δ.{u} n) : Fin (n.len + 1) → ℝ :=
  SimplexCategory.toTopSet n t

/-- The barycentric action `α_*`. -/
abbrev simplexMap {m n : SimplexCategory} (α : m ⟶ n) : Δ.{u} m → Δ.{u} n :=
  SimplexCategory.toTop.{u}.map α

theorem coord_simplexMap {m n : SimplexCategory} (α : m ⟶ n) (t : Δ.{u} m) (j : Fin (n.len + 1)) :
    coord (simplexMap α t) j = ∑ i with α i = j, coord t i := by
  exact (congrArg (fun w : stdSimplex ℝ (Fin (n.len + 1)) => (w : Fin (n.len + 1) → ℝ) j)
    (SimplexCategory.toTopSet_map α t)).trans (StableAdams.GammaSpaceHomotopyTheory.Models.coord_formula _ _ j)

instance (n : SimplexCategory) : CompactSpace (Δ.{u} n) := by
  haveI : CompactSpace (stdSimplex ℝ (Fin (n.len + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  exact (SimplexCategory.toTopSet.{u} n).symm.compactSpace

instance (n : SimplexCategory) : T2Space (Δ.{u} n) :=
  (SimplexCategory.toTopSet.{u} n).isEmbedding.t2Space

instance (n : SimplexCategory) : LocallyCompactSpace (Δ.{u} n) := inferInstance

theorem continuous_coord {n : SimplexCategory} (j : Fin (n.len + 1)) :
    Continuous fun t : Δ.{u} n => coord t j :=
  (continuous_apply j).comp
    ((continuous_subtype_val (p := fun f : Fin (n.len + 1) → ℝ => f ∈ stdSimplex ℝ _)).comp
      (SimplexCategory.toTopSet.{u} n).continuous)

section Coend

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- Generators: the ordinary disjoint union `∐ₙ Zₙ × Δⁿ`. -/
abbrev Gen : Type u := Σ n : SimplexCategory, Z.obj (op n) × Δ.{u} n

/-- The face/degeneracy relation `(Z(α) z, t) ∼ (z, α_* t)`. -/
inductive Rel : Gen Z → Gen Z → Prop
  | mk {m n : SimplexCategory} (α : m ⟶ n) (z : Z.obj (op n)) (t : Δ.{u} m) :
      Rel ⟨m, Z.map α.op z, t⟩ ⟨n, z, simplexMap α t⟩

/-- **`Q(Z)`**: the ordinary topological face/degeneracy quotient. -/
def Q : Type u := Quot (Rel Z)

instance : TopologicalSpace (Q Z) := inferInstanceAs (TopologicalSpace (Quot (Rel Z)))

/-- **`Q_k(Z) = k Q(Z)`**, without weak-Hausdorff reflection. -/
abbrev Qk : Type u := kify.{u} (Q Z)

variable {Z}

/-- The class of a generator. -/
def mk (n : SimplexCategory) (z : Z.obj (op n)) (t : Δ.{u} n) : Q Z := Quot.mk _ ⟨n, z, t⟩

theorem mk_rel {m n : SimplexCategory} (α : m ⟶ n) (z : Z.obj (op n)) (t : Δ.{u} m) :
    mk m (Z.map α.op z) t = mk n z (simplexMap α t) :=
  Quot.sound (Rel.mk α z t)

theorem isQuotientMap_quotMk : IsQuotientMap (Quot.mk (Rel Z)) := isQuotientMap_quot_mk

theorem continuous_mk (n : SimplexCategory) :
    Continuous fun p : Z.obj (op n) × Δ.{u} n => mk n p.1 p.2 :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun n => Z.obj (op n) × Δ.{u} n))

theorem mk_surjective (x : Q Z) : ∃ n z t, mk n z t = x := by
  obtain ⟨⟨n, z, t⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨n, z, t, rfl⟩

/-- **Continuity criterion out of `Q(Z)`**: a family of continuous maps `Zₙ × Δⁿ → Y` compatible
with the relation descends to a continuous map. -/
def lift {Y : Type*} [TopologicalSpace Y] (F : ∀ n : SimplexCategory, C(Z.obj (op n) × Δ.{u} n, Y))
    (hF : ∀ {m n : SimplexCategory} (α : m ⟶ n) (z : Z.obj (op n)) (t : Δ.{u} m),
      F m (Z.map α.op z, t) = F n (z, simplexMap α t)) : C(Q Z, Y) where
  toFun := Quot.lift (fun g : Gen Z => F g.1 g.2) fun _ _ h => by
    cases h with
    | mk α z t => exact hF α z t
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact continuous_sigma fun n => (F n).continuous

@[simp] theorem lift_mk {Y : Type*} [TopologicalSpace Y]
    (F : ∀ n : SimplexCategory, C(Z.obj (op n) × Δ.{u} n, Y)) (hF) (n : SimplexCategory)
    (z : Z.obj (op n)) (t : Δ.{u} n) : lift F hF (mk n z t) = F n (z, t) := rfl

variable {Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

/-- Functoriality of `Q` in simplicial maps. -/
def map (φ : Z ⟶ Z') : C(Q Z, Q Z') :=
  lift (fun n => ⟨fun p => mk n (φ.app (op n) p.1) p.2,
      (continuous_mk n).comp (((φ.app (op n)).hom.continuous.comp continuous_fst).prodMk
        continuous_snd)⟩)
    fun α z t => by
      change mk _ (φ.app _ (Z.map α.op z)) t = mk _ (φ.app _ z) (simplexMap α t)
      rw [← mk_rel]
      congr 1
      exact (ConcreteCategory.congr_hom (φ.naturality α.op) z)

@[simp] theorem map_mk (φ : Z ⟶ Z') (n : SimplexCategory) (z : Z.obj (op n)) (t : Δ.{u} n) :
    map φ (mk n z t) = mk n (φ.app (op n) z) t := rfl

theorem map_id : map (𝟙 Z) = ContinuousMap.id (Q Z) :=
  ContinuousMap.ext fun x => by
    obtain ⟨n, z, t, rfl⟩ := mk_surjective x
    rfl

theorem map_comp {Z'' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'') :
    map (φ ≫ ψ) = (map ψ).comp (map φ) :=
  ContinuousMap.ext fun x => by
    obtain ⟨n, z, t, rfl⟩ := mk_surjective x
    rfl

variable (Z) in
/-- The functor `Q` into `TopCat`. -/
def qFunctor : (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) ⥤ TopCat.{u} where
  obj Z := TopCat.of (Q Z)
  map φ := TopCat.ofHom (map φ)
  map_id Z := by ext x; exact congrArg (fun f : C(Q Z, Q Z) => f x) map_id
  map_comp φ ψ := by ext x; exact congrArg (fun f => f x) (map_comp φ ψ)

/-- `Qk(Z)` is compact-test generated. -/
instance (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : IsGeneratedBy tests.{u} (Qk Z) := inferInstance

instance (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : UCompactlyGeneratedSpace.{u} (Qk Z) :=
  inferInstance

/-- The `k`-ified map. -/
def kmap (φ : Z ⟶ Z') : C(Qk Z, Qk Z') := kifyMap (map φ)

/-- **The realization functor `Q_k : (Δᵒᵖ ⥤ TopCat) ⥤ CompactlyGenerated`.** -/
def qkFunctor : (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) ⥤ CompactlyGenerated.{u, u} where
  obj Z := CompactlyGenerated.of (Qk Z)
  map φ := CompactlyGenerated.ofHom (kmap φ)
  map_id Z := by
    apply ConcreteCategory.hom_ext; intro x
    change WithGeneratedByTopology.equiv.symm (map (𝟙 Z) (WithGeneratedByTopology.equiv x)) = x
    rw [map_id]; rfl
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext; intro x
    change WithGeneratedByTopology.equiv.symm (map (φ ≫ ψ) (WithGeneratedByTopology.equiv x)) = _
    rw [map_comp]; rfl

end Coend

/-! ### Truncations -/

section Trunc

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) (N : ℤ)

/-- Generators of degree at most `N`. -/
abbrev GenT : Type u := Σ n : {n : SimplexCategory // (n.len : ℤ) ≤ N}, Z.obj (op n.1) × Δ.{u} n.1

/-- The relation restricted to objects of degree at most `N`. -/
inductive RelT : GenT Z N → GenT Z N → Prop
  | mk {m n : {n : SimplexCategory // (n.len : ℤ) ≤ N}} (α : m.1 ⟶ n.1) (z : Z.obj (op n.1))
      (t : Δ.{u} m.1) : RelT ⟨m, Z.map α.op z, t⟩ ⟨n, z, simplexMap α t⟩

/-- **`Q_N(Z)`**, the coend restricted to degrees `≤ N`; `Q_{-1}(Z) = ∅`. -/
def QT : Type u := Quot (RelT Z N)

instance : TopologicalSpace (QT Z N) := inferInstanceAs (TopologicalSpace (Quot (RelT Z N)))

/-- The canonical map `Q_N(Z) → Q(Z)`. -/
def truncToQ : C(QT Z N, Q Z) where
  toFun := Quot.lift (fun g : GenT Z N => mk g.1.1 g.2.1 g.2.2) fun _ _ h => by
    cases h with
    | mk α z t => exact mk_rel α z t
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun n => continuous_mk n.1)

end Trunc

/-! ### The latching diagram -/

section Latching

/-- Objects of the latching diagram at `n`: proper surjections `[n] ↠ [k]`, `k < n`. -/
structure LatchIdx (n : ℕ) where
  k : ℕ
  lt : k < n
  hom : SimplexCategory.mk n ⟶ SimplexCategory.mk k
  epi : Epi hom

/-- Morphisms `β → α`: surjections `γ : [k] ↠ [l]` with `β = γ ∘ α`. -/
@[ext] structure LatchHom {n : ℕ} (β α : LatchIdx n) where
  hom : SimplexCategory.mk α.k ⟶ SimplexCategory.mk β.k
  epi : Epi hom
  w : α.hom ≫ hom = β.hom

instance (n : ℕ) : SmallCategory (LatchIdx n) where
  Hom := LatchHom
  id α := ⟨𝟙 _, inferInstance, Category.comp_id _⟩
  comp {a b c} f g := ⟨g.hom ≫ f.hom, by haveI := f.epi; haveI := g.epi; infer_instance, by
    rw [← Category.assoc, g.w, f.w]⟩
  id_comp f := LatchHom.ext (Category.comp_id _)
  comp_id f := LatchHom.ext (Category.id_comp _)
  assoc f g h := LatchHom.ext (Category.assoc _ _ _).symm

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) (n : ℕ)

/-- The latching diagram: `α ↦ Z_k`, a morphism `γ` acts by `Z(γ) : Z_l → Z_k`. -/
def latchDiag : LatchIdx n ⥤ TopCat.{u} where
  obj α := Z.obj (op (SimplexCategory.mk α.k))
  map f := Z.map f.hom.op
  map_id α := Z.map_id _
  map_comp f g := by
    change Z.map (g.hom ≫ f.hom).op = Z.map f.hom.op ≫ Z.map g.hom.op
    rw [op_comp, Z.map_comp]

/-- The ordinary latching object `L_n Z = colim` (in `TopCat`). -/
abbrev latchObj : TopCat.{u} := Limits.colimit (latchDiag Z n)

/-- The latching cocone `Z(α) : Z_k → Z_n`. -/
def latchCocone : Limits.Cocone (latchDiag Z n) where
  pt := Z.obj (op (SimplexCategory.mk n))
  ι := { app := fun α => Z.map α.hom.op
         naturality := fun β α f => by
           change Z.map f.hom.op ≫ Z.map α.hom.op = Z.map β.hom.op ≫ 𝟙 _
           rw [Category.comp_id, ← Z.map_comp, ← op_comp, f.w] }

/-- The latching map `ℓ_n : L_n Z → Z_n`. -/
abbrev latchMap : latchObj Z n ⟶ Z.obj (op (SimplexCategory.mk n)) :=
  Limits.colimit.desc _ (latchCocone Z n)

/-- **Proper simplicial spaces**: every latching map is a closed embedding with ordinary HEP. -/
def IsProperSimplicialSpace : Prop :=
  ∀ n : ℕ, IsClosedEmbedding (latchMap Z n).hom ∧
    StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (latchMap Z n).hom

end Latching

/-! ### Bisimplicial sets -/

section Bisimplicial

variable (K : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type u)

/-- Generators `∐_{p,q} K_{p,q} · (Δᵖ × Δ^q)` with discrete coefficient sets. -/
abbrev BiGen : Type u :=
  Σ pq : SimplexCategory × SimplexCategory, Σ _k : (K.obj (op pq.1)).obj (op pq.2),
    Δ.{u} pq.1 × Δ.{u} pq.2

/-- The two simultaneous face/degeneracy relations. -/
inductive BiRel : BiGen K → BiGen K → Prop
  | left {p p' q : SimplexCategory} (α : p ⟶ p') (k : (K.obj (op p')).obj (op q)) (s : Δ.{u} p)
      (t : Δ.{u} q) :
      BiRel ⟨(p, q), (K.map α.op).app (op q) k, s, t⟩ ⟨(p', q), k, simplexMap α s, t⟩
  | right {p q q' : SimplexCategory} (β : q ⟶ q') (k : (K.obj (op p)).obj (op q')) (s : Δ.{u} p)
      (t : Δ.{u} q) :
      BiRel ⟨(p, q), (K.obj (op p)).map β.op k, s, t⟩ ⟨(p, q'), k, s, simplexMap β t⟩

/-- **`T(K)`**: the bisimplicial coend, kified. -/
abbrev T : Type u := kify.{u} (Quot (BiRel K))

end Bisimplicial

/-! ### Constant simplicial spaces -/

section Constant

variable (X : TopCat.{u})

/-- `Q` of a constant simplicial space is the space itself. -/
def constHomeo : Q ((Functor.const SimplexCategoryᵒᵖ).obj X) ≃ₜ X where
  toFun := lift (Z := (Functor.const SimplexCategoryᵒᵖ).obj X)
    (fun n => ⟨fun p => p.1, continuous_fst⟩) fun _ _ _ => rfl
  invFun x := mk (Z := (Functor.const SimplexCategoryᵒᵖ).obj X) (SimplexCategory.mk 0) x
    (Classical.arbitrary _)
  left_inv y := by
    obtain ⟨n, z, t, rfl⟩ := mk_surjective y
    change mk (SimplexCategory.mk 0) z (Classical.arbitrary _) = mk n z t
    have := mk_rel (Z := (Functor.const SimplexCategoryᵒᵖ).obj X)
      (SimplexCategory.const n (SimplexCategory.mk 0) 0) z t
    rw [show simplexMap (SimplexCategory.const n (SimplexCategory.mk 0) 0) t =
      Classical.arbitrary _ from Subsingleton.elim _ _] at this
    exact this.symm
  right_inv x := rfl
  continuous_toFun := (lift _ _).continuous
  continuous_invFun := (continuous_mk (Z := (Functor.const SimplexCategoryᵒᵖ).obj X)
    (SimplexCategory.mk 0)).comp (continuous_id.prodMk continuous_const)

end Constant

end StableAdams.SimplicialSpaceRealization
