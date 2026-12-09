module

public import StableAdams.AlgebraicTopology.SimplicialSet.Join.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Suffix slices

For a face complex `K ⊆ Δ[m]` and `τ : K → C`, the suffix slice `C_{/τ}` has as `q`-simplices the maps
`J_q(K) = Δ[q] ⋆ K → C` restricting to `τ` on the suffix, with operators given by precomposition
with `α ⋆ id`. Prefix restriction is a map `C_{/τ} → C`; restriction along `K ⊆ L` and
postcomposition in `C` are simplicial and commute.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex Finset

variable {p q r m : ℕ}

lemma objEquiv_map_app {n n' : SimplexCategory} (g : n ⟶ n') {U : SimplexCategoryᵒᵖ}
    (x : (stdSimplex.{u}.obj n).obj U) :
    objEquiv ((stdSimplex.map g).app U x) = objEquiv x ≫ g := rfl

/-! ### The suffix inclusion and the maps `α ⋆ id` -/

lemma range_sufIncl_le (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) :
    Subcomplex.range (K.ι ≫ stdSimplex.map (sufHom r)) ≤ join A K := by
  rintro U _ ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · change face (preSet (objEquiv x.1 ≫ sufHom r)) ≤ A
    rw [preSet_sufHom, face_empty]; exact bot_le
  · change face (sufSet (objEquiv x.1 ≫ sufHom r)) ≤ K
    rw [sufSet_sufHom]
    exact face_image_le (d := U.unop.len) x.2

/-- The suffix inclusion `K → A ⋆ K`. -/
def sufIncl (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) :
    (K : SSet.{u}) ⟶ (join A K : SSet.{u}) :=
  Subcomplex.lift _ (range_sufIncl_le A K)

@[reassoc (attr := simp)]
lemma sufIncl_ι (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) :
    sufIncl A K ≫ (join A K).ι = K.ι ≫ stdSimplex.map (sufHom r) := rfl

/-- `a ⋆ id` carries `Δ[p] ⋆ K` into `A ⋆ K` when `a` is a simplex of `A`. -/
lemma range_joinMap_le {A : (Δ[r] : SSet.{u}).Subcomplex} (K : (Δ[m] : SSet.{u}).Subcomplex)
    (a : ⦋p⦌ ⟶ ⦋r⦌) (ha : (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _) :
    Subcomplex.range ((join (⊤ : (Δ[p] : SSet.{u}).Subcomplex) K).ι ≫ stdSimplex.map (joinHom m a)) ≤
      join A K := by
  rintro U _ ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · change face (preSet (objEquiv x.1 ≫ joinHom m a)) ≤ A
    rw [preSet_joinHom]
    refine le_trans ((face_le_face_iff _ _).2 ?_) (face_image_le ha)
    exact Finset.image_subset_image (Finset.subset_univ _)
  · change face (sufSet (objEquiv x.1 ≫ joinHom m a)) ≤ K
    rw [sufSet_joinHom]
    exact x.2.2

/-- `a ⋆ id : Δ[p] ⋆ K → A ⋆ K` for a `p`-simplex `a` of `A`. -/
def joinMap {A : (Δ[r] : SSet.{u}).Subcomplex} (K : (Δ[m] : SSet.{u}).Subcomplex)
    (a : ⦋p⦌ ⟶ ⦋r⦌) (ha : (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _) :
    (join (⊤ : (Δ[p] : SSet.{u}).Subcomplex) K : SSet.{u}) ⟶ (join A K : SSet.{u}) :=
  Subcomplex.lift _ (range_joinMap_le K a ha)

@[reassoc (attr := simp)]
lemma joinMap_ι {A : (Δ[r] : SSet.{u}).Subcomplex} (K : (Δ[m] : SSet.{u}).Subcomplex)
    (a : ⦋p⦌ ⟶ ⦋r⦌) (ha : (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _) :
    joinMap K a ha ≫ (join A K).ι = (join ⊤ K).ι ≫ stdSimplex.map (joinHom m a) := rfl

lemma sufIncl_joinMap {A : (Δ[r] : SSet.{u}).Subcomplex} (K : (Δ[m] : SSet.{u}).Subcomplex)
    (a : ⦋p⦌ ⟶ ⦋r⦌) (ha : (objEquiv.symm a : Δ[r] _⦋p⦌) ∈ A.obj _) :
    sufIncl ⊤ K ≫ joinMap K a ha = sufIncl A K := by
  rw [← cancel_mono (join A K).ι, Category.assoc, joinMap_ι, sufIncl_ι_assoc, sufIncl_ι,
    ← Functor.map_comp, sufHom_joinHom]

/-- `J_q(K) = Δ[q] ⋆ K`. -/
abbrev J (q : ℕ) (K : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u} :=
  (join (⊤ : (Δ[q] : SSet.{u}).Subcomplex) K : SSet.{u})

/-- `α ⋆ id : J_p(K) → J_q(K)`. -/
def jMap (K : (Δ[m] : SSet.{u}).Subcomplex) (α : ⦋p⦌ ⟶ ⦋q⦌) : J p K ⟶ J q K :=
  joinMap K α (by simp)

@[reassoc (attr := simp)]
lemma jMap_ι (K : (Δ[m] : SSet.{u}).Subcomplex) (α : ⦋p⦌ ⟶ ⦋q⦌) :
    jMap K α ≫ (join ⊤ K).ι = (join ⊤ K).ι ≫ stdSimplex.map (joinHom m α) := rfl

lemma jMap_id (K : (Δ[m] : SSet.{u}).Subcomplex) : jMap K (𝟙 ⦋p⦌) = 𝟙 _ := by
  rw [← cancel_mono (join ⊤ K).ι, jMap_ι, joinHom_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

lemma jMap_comp (K : (Δ[m] : SSet.{u}).Subcomplex) (α : ⦋p⦌ ⟶ ⦋q⦌) (β : ⦋q⦌ ⟶ ⦋r⦌) :
    jMap K (α ≫ β) = jMap K α ≫ jMap K β := by
  rw [← cancel_mono (join ⊤ K).ι, jMap_ι, Category.assoc, jMap_ι, jMap_ι_assoc, ← Functor.map_comp,
    joinHom_comp]

lemma sufIncl_jMap (K : (Δ[m] : SSet.{u}).Subcomplex) (α : ⦋p⦌ ⟶ ⦋q⦌) :
    sufIncl ⊤ K ≫ jMap K α = sufIncl ⊤ K :=
  sufIncl_joinMap K α _

/-! ### The suffix slice -/

variable {C D : SSet.{u}}

/-- **The suffix slice `C_{/τ}`**: `q`-simplices are maps `J_q(K) → C` restricting to `τ` on `K`;
operators precompose with `α ⋆ id`. -/
def slice (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C) : SSet.{u} where
  obj U := {f : J U.unop.len K ⟶ C // sufIncl ⊤ K ≫ f = τ}
  map {U V} φ := ↾fun f => ⟨jMap K φ.unop ≫ f.1, by rw [← Category.assoc, sufIncl_jMap, f.2]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    apply Subtype.ext
    change jMap K (𝟙 _) ≫ f.1 = f.1
    rw [jMap_id, Category.id_comp]
  map_comp {U V W} φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    apply Subtype.ext
    change jMap K (ψ.unop ≫ φ.unop) ≫ f.1 = jMap K ψ.unop ≫ jMap K φ.unop ≫ f.1
    rw [jMap_comp, Category.assoc]

lemma slice_map_val (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C)
    {U V : SimplexCategoryᵒᵖ} (φ : U ⟶ V) (f : (slice K τ).obj U) :
    ((slice K τ).map φ f).1 = jMap K φ.unop ≫ f.1 := rfl

@[ext]
lemma slice_ext {K : (Δ[m] : SSet.{u}).Subcomplex} {τ : (K : SSet.{u}) ⟶ C} {U : SimplexCategoryᵒᵖ}
    {f g : (slice K τ).obj U} (h : f.1 = g.1) : f = g := Subtype.ext h

/-! ### Prefix restriction -/

lemma range_preIncl_le (K : (Δ[m] : SSet.{u}).Subcomplex) :
    Subcomplex.range (stdSimplex.map (preHom (r := q) m)) ≤ join (⊤ : (Δ[q] : SSet.{u}).Subcomplex) K := by
  rintro U _ ⟨x, rfl⟩
  refine ⟨le_top, ?_⟩
  change face (sufSet (objEquiv x ≫ preHom m)) ≤ K
  rw [sufSet_preHom, face_empty]; exact bot_le

/-- The prefix face `Δ[q] → J_q(K)`. -/
def preIncl (K : (Δ[m] : SSet.{u}).Subcomplex) : (Δ[q] : SSet.{u}) ⟶ J q K :=
  Subcomplex.lift _ (range_preIncl_le K)

@[reassoc (attr := simp)]
lemma preIncl_ι (K : (Δ[m] : SSet.{u}).Subcomplex) :
    preIncl (q := q) K ≫ (join ⊤ K).ι = stdSimplex.map (preHom m) := rfl

lemma map_preIncl (K : (Δ[m] : SSet.{u}).Subcomplex) (α : ⦋p⦌ ⟶ ⦋q⦌) :
    stdSimplex.map α ≫ preIncl K = preIncl K ≫ jMap K α := by
  rw [← cancel_mono (join ⊤ K).ι, Category.assoc, preIncl_ι, Category.assoc, jMap_ι, preIncl_ι_assoc,
    ← Functor.map_comp, ← Functor.map_comp, preHom_joinHom]

/-- **Prefix restriction `C_{/τ} → C`.** -/
def sliceProj (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C) : slice K τ ⟶ C where
  app U := ↾fun f => yonedaEquiv (preIncl K ≫ f.1)
  naturality {U V} φ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    change yonedaEquiv (preIncl K ≫ jMap K φ.unop ≫ f.1) = C.map φ (yonedaEquiv (preIncl K ≫ f.1))
    rw [← Category.assoc, ← map_preIncl, Category.assoc, ← yonedaEquiv_naturality]
    rfl

lemma sliceProj_app (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C) {U : SimplexCategoryᵒᵖ}
    (f : (slice K τ).obj U) : (sliceProj K τ).app U f = yonedaEquiv (preIncl K ≫ f.1) := rfl

/-! ### Restriction along `K ⊆ L` and postcomposition -/

lemma sufIncl_homOfLE {A : (Δ[r] : SSet.{u}).Subcomplex} {K L : (Δ[m] : SSet.{u}).Subcomplex}
    (h : K ≤ L) :
    sufIncl A K ≫ Subcomplex.homOfLE (join_mono le_rfl h) = Subcomplex.homOfLE h ≫ sufIncl A L := rfl

lemma jMap_homOfLE {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L) (α : ⦋p⦌ ⟶ ⦋q⦌) :
    jMap K α ≫ Subcomplex.homOfLE (join_mono le_rfl h) =
      Subcomplex.homOfLE (join_mono le_rfl h) ≫ jMap L α := rfl

/-- **Restriction along `K ⊆ L`**: `C_{/τ} → C_{/τ|K}`. -/
def sliceRestrict {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L) (τ : (L : SSet.{u}) ⟶ C) :
    slice L τ ⟶ slice K (Subcomplex.homOfLE h ≫ τ) where
  app U := ↾fun f => ⟨Subcomplex.homOfLE (join_mono le_rfl h) ≫ f.1, by
    rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, f.2]⟩
  naturality {U V} φ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    apply Subtype.ext
    change jMap K φ.unop ≫ Subcomplex.homOfLE (join_mono le_rfl h) ≫ f.1 =
      Subcomplex.homOfLE (join_mono le_rfl h) ≫ jMap L φ.unop ≫ f.1
    rw [← Category.assoc, jMap_homOfLE h, Category.assoc]

/-- **Postcomposition** `C_{/τ} → D_{/τ ≫ g}`. -/
def slicePost (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C) (g : C ⟶ D) :
    slice K τ ⟶ slice K (τ ≫ g) where
  app U := ↾fun f => ⟨f.1 ≫ g, by rw [← Category.assoc, f.2]⟩
  naturality {U V} φ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    apply Subtype.ext
    change (jMap K φ.unop ≫ f.1) ≫ g = jMap K φ.unop ≫ f.1 ≫ g
    exact Category.assoc _ _ _

lemma sliceRestrict_val {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L) (τ : (L : SSet.{u}) ⟶ C)
    {U : SimplexCategoryᵒᵖ} (f : (slice L τ).obj U) :
    ((sliceRestrict h τ).app U f).1 = Subcomplex.homOfLE (join_mono le_rfl h) ≫ f.1 := rfl

lemma slicePost_val (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C) (g : C ⟶ D)
    {U : SimplexCategoryᵒᵖ} (f : (slice K τ).obj U) : ((slicePost K τ g).app U f).1 = f.1 ≫ g := rfl

/-- Restriction and postcomposition commute. -/
lemma sliceRestrict_slicePost {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L) (τ : (L : SSet.{u}) ⟶ C)
    (g : C ⟶ D) {U : SimplexCategoryᵒᵖ} (f : (slice L τ).obj U) :
    ((slicePost K _ g).app U ((sliceRestrict h τ).app U f)).1 =
      ((sliceRestrict h (τ ≫ g)).app U ((slicePost L τ g).app U f)).1 :=
  Category.assoc _ _ _

/-- Prefix restriction is compatible with restriction along `K ⊆ L`. -/
lemma sliceRestrict_sliceProj {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L) (τ : (L : SSet.{u}) ⟶ C) :
    sliceRestrict h τ ≫ sliceProj K _ = sliceProj L τ := rfl

/-- Prefix restriction is compatible with postcomposition. -/
lemma slicePost_sliceProj (K : (Δ[m] : SSet.{u}).Subcomplex) (τ : (K : SSet.{u}) ⟶ C) (g : C ⟶ D) :
    slicePost K τ g ≫ sliceProj K _ = sliceProj K τ ≫ g := rfl

end OrdJoin

end StableAdams.SectionedFibrationClassification
