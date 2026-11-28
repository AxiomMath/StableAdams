module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism
import Aesop.Main
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Riou's edges of a simplicial set

Adapted from the first half of `TopCatModelCategory/SSet/FundamentalGroupoid.lean` in J. Riou's
`topcat-model-category`, revision `6c0c356`: the boundary `∂Δ[1]` as two points
(`boundary₁`), Riou's `FundamentalGroupoid` objects, edges `Edge x₀ x₁` (relative
morphisms `(Δ[1], ∂Δ[1]) ⟶ (X, ⊤)` restricting to `x₀, x₁` on the boundary), their homotopy
classes `Hom x₀ x₁`, the composition witnesses `CompStruct`, and in a Kan complex the existence of
composites and inverses and the associativity moves.

Implementation notes.  `boundary₁.ι₀ = boundary.ι 1`, `boundary₁.ι₁ = boundary.ι 0` (Riou proves these
equalities, `ι₀_eq_ι_one`, `ι₁_eq_ι_zero`); `boundary₁.desc x₀ x₁` is defined by an explicit
formula and characterized by `ι₀_desc`, `ι₁_desc` and `hom_ext`, which determine it uniquely
(Riou defines it through the binary-coproduct presentation of `∂Δ[1]`).  Horn fillers are obtained
from Mathlib's `horn.IsCompatible.exists_lift_of_kanComplex` instead of Riou's explicit horn
pushouts; this only affects proofs.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.Riou

open SSet

variable {X : SSet.{u}}

/-! ### The boundary of `Δ[1]` -/

namespace boundary₁

/-- The vertex `0` of `∂Δ[1]`. -/
noncomputable def ι₀ : Δ[0] ⟶ (∂Δ[1] : SSet.{u}) := boundary.ι 1

/-- The vertex `1` of `∂Δ[1]`. -/
noncomputable def ι₁ : Δ[0] ⟶ (∂Δ[1] : SSet.{u}) := boundary.ι 0

@[reassoc (attr := simp)]
lemma ι₀_ι : ι₀.{u} ≫ (∂Δ[1]).ι = stdSimplex.δ 1 := rfl

@[reassoc (attr := simp)]
lemma ι₁_ι : ι₁.{u} ≫ (∂Δ[1]).ι = stdSimplex.δ 0 := rfl

lemma hom_ext {Y : SSet.{u}} {f g : (∂Δ[1] : SSet) ⟶ Y}
    (h₀ : ι₀ ≫ f = ι₀ ≫ g) (h₁ : ι₁ ≫ f = ι₁ ≫ g) : f = g := by
  apply boundary.hom_ext
  intro i
  fin_cases i
  · exact h₁
  · exact h₀

/-- A simplex of `∂Δ[1]` is constant. -/
lemma boundary_simplex_const {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m)
    (a b : Fin (m.unop.len + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom a = (stdSimplex.objEquiv s.1).toOrderHom b := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
  have hj' : ∀ c, (stdSimplex.objEquiv s.1).toOrderHom c ≠ j := fun c hc => hj ⟨c, hc⟩
  have key : ∀ c, (stdSimplex.objEquiv s.1).toOrderHom c = 1 - j := by
    intro c
    have := hj' c
    revert this
    generalize (stdSimplex.objEquiv s.1).toOrderHom c = v
    fin_cases j <;> fin_cases v <;> simp
  rw [key a, key b]

/-- The value of a simplex of `∂Δ[1]`. -/
noncomputable def val {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m) : Fin 2 :=
  (stdSimplex.objEquiv s.1).toOrderHom 0

lemma val_map {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (s : (∂Δ[1] : SSet.{u}).obj m) :
    val ((∂Δ[1] : SSet.{u}).map f s) = val s := by
  exact boundary_simplex_const s _ _

/-- The morphism `∂Δ[1] ⟶ X` sending the vertex `0` to `x₀` and `1` to `x₁`. -/
noncomputable def desc (x₀ x₁ : X _⦋0⦌) : (∂Δ[1] : SSet) ⟶ X where
  app m := ↾fun s => X.map (m.unop.const _ 0).op (if val s = 0 then x₀ else x₁)
  naturality m m' f := by
    ext s
    change X.map (m'.unop.const _ 0).op (if val ((∂Δ[1] : SSet.{u}).map f s) = 0 then x₀ else x₁) =
      X.map f (X.map (m.unop.const _ 0).op (if val s = 0 then x₀ else x₁))
    rw [val_map, ← Functor.map_comp_apply]
    rfl

lemma desc_app {m : SimplexCategoryᵒᵖ} (x₀ x₁ : X _⦋0⦌) (s : (∂Δ[1] : SSet.{u}).obj m) :
    (desc x₀ x₁).app m s = X.map (m.unop.const _ 0).op (if val s = 0 then x₀ else x₁) := rfl

lemma val_ι₀ {m : SimplexCategoryᵒᵖ} (s : (Δ[0] : SSet.{u}).obj m) : val (ι₀.app m s) = 0 := by
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom 0) = 0
  generalize (stdSimplex.objEquiv s).toOrderHom 0 = y
  have hy : y = 0 := Fin.ext (by have := y.isLt; simp at this ⊢)
  subst hy
  rfl

lemma val_ι₁ {m : SimplexCategoryᵒᵖ} (s : (Δ[0] : SSet.{u}).obj m) : val (ι₁.app m s) = 1 := by
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv s).toOrderHom 0) = 1
  generalize (stdSimplex.objEquiv s).toOrderHom 0 = y
  have hy : y = 0 := Fin.ext (by have := y.isLt; simp at this ⊢)
  subst hy
  rfl

@[reassoc (attr := simp)]
lemma ι₀_desc (x₀ x₁ : X _⦋0⦌) : ι₀ ≫ desc x₀ x₁ = SSet.const x₀ := by
  ext m s
  change X.map (m.unop.const _ 0).op (if val (ι₀.app m s) = 0 then x₀ else x₁) = _
  rw [val_ι₀, ite_eq_left rfl]
  rfl

@[reassoc (attr := simp)]
lemma ι₁_desc (x₀ x₁ : X _⦋0⦌) : ι₁ ≫ desc x₀ x₁ = SSet.const x₁ := by
  ext m s
  change X.map (m.unop.const _ 0).op (if val (ι₁.app m s) = 0 then x₀ else x₁) = _
  rw [val_ι₁, ite_eq_right (by decide)]
  rfl

lemma desc_self (x : X _⦋0⦌) : desc x x = SSet.const x := by
  apply hom_ext <;> simp

/-- Extensionality for maps out of `∂Δ[1] ⊗ Y`. -/
lemma hom_ext_rightTensor {Y Z : SSet.{u}} {f g : (∂Δ[1] : SSet) ⊗ Y ⟶ Z}
    (h₀ : ι₀ ▷ Y ≫ f = ι₀ ▷ Y ≫ g) (h₁ : ι₁ ▷ Y ≫ f = ι₁ ▷ Y ≫ g) : f = g := by
  ext m ⟨s, y⟩
  let t : (Δ[0] : SSet.{u}).obj m := stdSimplex.objEquiv.symm (m.unop.const _ 0)
  have hs : s = ι₀.app m t ∨ s = ι₁.app m t := by
    have hv : val s = 0 ∨ val s = 1 := by
      generalize val s = v; fin_cases v <;> simp
    rcases hv with hv | hv
    · left
      refine Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun a => ?_))))
      rw [boundary_simplex_const s a 0]
      exact hv.trans (val_ι₀ t).symm |>.trans (boundary_simplex_const _ 0 a)
    · right
      refine Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun a => ?_))))
      rw [boundary_simplex_const s a 0]
      exact hv.trans (val_ι₁ t).symm |>.trans (boundary_simplex_const _ 0 a)
  rcases hs with rfl | rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m)
      (show ((Δ[0] : SSet.{u}) ⊗ Y).obj m from (t, y))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m)
      (show ((Δ[0] : SSet.{u}) ⊗ Y).obj m from (t, y))

end boundary₁

/-! ### Riou's fundamental groupoid: objects and edges -/

variable (X) in
/-- Riou's `SSet.KanComplex.FundamentalGroupoid`: the objects. -/
structure FundamentalGroupoid where
  /-- the underlying vertex -/
  pt : X _⦋0⦌

namespace FundamentalGroupoid

/-- Riou's `FundamentalGroupoid.objEquiv`. -/
@[simps apply]
def objEquiv : FundamentalGroupoid X ≃ X _⦋0⦌ where
  toFun x := x.pt
  invFun x := { pt := x }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Riou's `FundamentalGroupoid.map`. -/
@[simps! pt]
def map {Y : SSet.{u}} (f : X ⟶ Y) (x : FundamentalGroupoid X) : FundamentalGroupoid Y :=
  objEquiv.symm (f.app _ (objEquiv x))

/-- Riou's `FundamentalGroupoid.Hom`: homotopy classes of edges relative to the boundary. -/
def Hom (x₀ x₁ : FundamentalGroupoid X) :=
  RelativeMorphism.HomotopyClass.{u} _ _
    (boundary₁.desc x₀.pt x₁.pt ≫ (Subcomplex.topIso X).inv)

/-- Riou's `FundamentalGroupoid.Edge`. -/
abbrev Edge (x₀ x₁ : FundamentalGroupoid X) :=
  RelativeMorphism.{u} _ _
    (boundary₁.desc x₀.pt x₁.pt ≫ (Subcomplex.topIso X).inv)

@[ext]
lemma Edge.ext {x₀ x₁ : FundamentalGroupoid X} {p q : Edge x₀ x₁} (h : p.map = q.map) : p = q :=
  RelativeMorphism.ext h

lemma Edge.comm_iff {x₀ x₁ : FundamentalGroupoid X} (f : Δ[1] ⟶ X) :
    (∂Δ[1]).ι ≫ f = (boundary₁.desc x₀.pt x₁.pt ≫ (Subcomplex.topIso X).inv) ≫ Subfunctor.ι _ ↔
      stdSimplex.δ 1 ≫ f = SSet.const x₀.pt ∧ stdSimplex.δ 0 ≫ f = SSet.const x₁.pt := by
  rw [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := boundary₁.ι₀ ≫= h
      rwa [boundary₁.ι₀_ι_assoc, boundary₁.ι₀_desc] at this
    · have := boundary₁.ι₁ ≫= h
      rwa [boundary₁.ι₁_ι_assoc, boundary₁.ι₁_desc] at this
  · rintro ⟨h₀, h₁⟩
    apply boundary₁.hom_ext
    · rw [boundary₁.ι₀_ι_assoc, boundary₁.ι₀_desc, h₀]
    · rw [boundary₁.ι₁_ι_assoc, boundary₁.ι₁_desc, h₁]

/-- Riou's `FundamentalGroupoid.Edge.mk`. -/
@[simps]
def Edge.mk {x₀ x₁ : FundamentalGroupoid X} (f : Δ[1] ⟶ X)
    (h₀ : stdSimplex.δ 1 ≫ f = SSet.const x₀.pt := by simp)
    (h₁ : stdSimplex.δ 0 ≫ f = SSet.const x₁.pt := by simp) : Edge x₀ x₁ where
  map := f
  comm := (Edge.comm_iff f).2 ⟨h₀, h₁⟩

@[reassoc]
lemma Edge.comm₀ {x₀ x₁ : FundamentalGroupoid X} (p : Edge x₀ x₁) :
    stdSimplex.δ 1 ≫ p.map = SSet.const x₀.pt :=
  ((Edge.comm_iff p.map).1 p.comm).1

@[reassoc]
lemma Edge.comm₁ {x₀ x₁ : FundamentalGroupoid X} (p : Edge x₀ x₁) :
    stdSimplex.δ 0 ≫ p.map = SSet.const x₁.pt :=
  ((Edge.comm_iff p.map).1 p.comm).2

/-- Riou's `FundamentalGroupoid.Edge.id`. -/
@[simps! map]
def Edge.id (x : FundamentalGroupoid X) : Edge x x :=
  Edge.mk (SSet.const x.pt)

namespace Edge

variable {x₀ x₁ x₂ x₃ : FundamentalGroupoid X}

/-- Riou's `FundamentalGroupoid.Edge.pushforward`. -/
@[simps! map]
def pushforward (p : Edge x₀ x₁) {Y : SSet.{u}} (f : X ⟶ Y) :
    Edge (x₀.map f) (x₁.map f) :=
  Edge.mk (p.map ≫ f) (by rw [p.comm₀_assoc, const_comp]; rfl)
    (by rw [p.comm₁_assoc, const_comp]; rfl)

@[simp]
lemma id_pushforward (x : FundamentalGroupoid X) {Y : SSet.{u}} (f : X ⟶ Y) :
    (Edge.id x).pushforward f = Edge.id (x.map f) := by
  ext : 1
  simp

/-- Riou's `FundamentalGroupoid.Edge.CompStruct`: a `2`-simplex with faces `p₀₁`, `p₁₂`,
`p₀₂`. -/
structure CompStruct (p₀₁ : Edge x₀ x₁) (p₁₂ : Edge x₁ x₂) (p₀₂ : Edge x₀ x₂) where
  /-- the `2`-simplex -/
  map : Δ[2] ⟶ X
  h₀₁ : stdSimplex.δ 2 ≫ map = p₀₁.map := by cat_disch
  h₁₂ : stdSimplex.δ 0 ≫ map = p₁₂.map := by cat_disch
  h₀₂ : stdSimplex.δ 1 ≫ map = p₀₂.map := by cat_disch

namespace CompStruct

attribute [reassoc (attr := simp)] h₀₁ h₁₂ h₀₂

/-- Riou's `CompStruct.pushforward`. -/
@[simps]
def pushforward {p₀₁ : Edge x₀ x₁} {p₁₂ : Edge x₁ x₂} {p₀₂ : Edge x₀ x₂}
    (h : CompStruct p₀₁ p₁₂ p₀₂) {Y : SSet.{u}} (f : X ⟶ Y) :
    CompStruct (p₀₁.pushforward f) (p₁₂.pushforward f) (p₀₂.pushforward f) where
  map := h.map ≫ f

/-- Riou's `CompStruct.idComp`. -/
def idComp (p : Edge x₀ x₁) : CompStruct (Edge.id x₀) p p where
  map := stdSimplex.σ 0 ≫ p.map
  h₀₁ := by
    have := stdSimplex.{u}.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by simp)
    dsimp at this
    rw [reassoc_of% this, p.comm₀, comp_const, id_map]
  h₁₂ := stdSimplex.{u}.δ_comp_σ_self_assoc (n := 1) (i := 0) _
  h₀₂ := stdSimplex.{u}.δ_comp_σ_succ_assoc (n := 1) (i := 0) _

/-- Riou's `CompStruct.compId`. -/
def compId (p : Edge x₀ x₁) : CompStruct p (Edge.id x₁) p where
  map := stdSimplex.σ 1 ≫ p.map
  h₀₁ := stdSimplex.δ_comp_σ_succ_assoc (n := 1) (i := 1) _
  h₁₂ := by
    have := stdSimplex.{u}.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) (by simp)
    dsimp at this
    rw [reassoc_of% this, p.comm₁, comp_const, id_map]
  h₀₂ := stdSimplex.δ_comp_σ_self_assoc (n := 1) (i := 1) _

end CompStruct

end Edge

end FundamentalGroupoid

end StableAdams.GammaSpaceHomotopyTheory.Models.Riou
