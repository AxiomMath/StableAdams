module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.TerminalWeaklyContractible
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite subcomplexes of the nerve of a cofiltered category are null-homotopic

For a cofiltered category `D` and a finite subcomplex `A` of the (lifted) nerve `N(D)`, there is an
object `c` and a simplicial homotopy `A ⊗ Δ[1] ⟶ N(D)` from the constant map at `c` to the
inclusion (`coneHomotopy`). The cone `c ⟶ x` over the finitely many vertices of `A`, compatible
with its finitely many edges, is given by `IsCofiltered.inf_exists`.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace CofNerve

variable {D : Type u₁} [Category.{v₁} D]

variable (A : (LN.{w} D).Subcomplex)

/-- The object of a vertex. -/
abbrev vobj (v : (A : SSet).obj (op ⦋0⦌)) : D := v.1.down.obj 0

/-- The edge of a simplex between two of its vertices. -/
def edgeOf {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) {i j : Fin (m + 1)} (h : i ≤ j) :
    (A : SSet).obj (op ⦋1⦌) :=
  (A : SSet).map (SimplexCategory.mkOfLe i j h).op τ

/-- The vertex of a simplex. -/
def vertOf {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) (i : Fin (m + 1)) : (A : SSet).obj (op ⦋0⦌) :=
  (A : SSet).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op τ

lemma vertOf_obj {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) (i : Fin (m + 1)) :
    vobj A (vertOf A τ i) = τ.1.down.obj i := rfl

variable [hA : (A : SSet).Finite]

/-- The finite set of vertex objects. -/
def objs : Finset D :=
  @Finset.image _ _ (Classical.decEq _) (vobj A) (@Finset.univ _ (Fintype.ofFinite ((A : SSet).obj (op ⦋0⦌))))

lemma mem_objs (v : (A : SSet).obj (op ⦋0⦌)) : vobj A v ∈ objs A := by
  exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).2
    ⟨v, @Finset.mem_univ _ (Fintype.ofFinite _) _, rfl⟩

lemma mem_objs' {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) (i : Fin (m + 1)) :
    τ.1.down.obj i ∈ objs A :=
  mem_objs A (vertOf A τ i)

/-- The finite set of edges. -/
def homs : Finset (Σ' (X Y : D) (_ : X ∈ objs A) (_ : Y ∈ objs A), X ⟶ Y) :=
  @Finset.image _ _ (Classical.decEq _) (fun e : (A : SSet).obj (op ⦋1⦌) =>
    (⟨e.1.down.obj 0, e.1.down.obj 1, mem_objs' A e 0, mem_objs' A e 1,
      e.1.down.map (homOfLE (Fin.zero_le 1))⟩ :
      Σ' (X Y : D) (_ : X ∈ objs A) (_ : Y ∈ objs A), X ⟶ Y))
    (@Finset.univ _ (Fintype.ofFinite ((A : SSet).obj (op ⦋1⦌))))

lemma mem_homs {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) {i j : Fin (m + 1)} (h : i ≤ j) :
    (⟨τ.1.down.obj i, τ.1.down.obj j, mem_objs' A τ i, mem_objs' A τ j,
      τ.1.down.map (homOfLE h)⟩ : Σ' (X Y : D) (_ : X ∈ objs A) (_ : Y ∈ objs A), X ⟶ Y) ∈
        homs A := by
  refine (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).2
    ⟨edgeOf A τ h, @Finset.mem_univ _ (Fintype.ofFinite _) _, ?_⟩
  rfl

variable [IsCofiltered D]

/-- The cone point. -/
def apex : D := (IsCofiltered.inf_exists (objs A) (homs A)).choose

/-- The cone maps. -/
def coneMap {X : D} (h : X ∈ objs A) : apex A ⟶ X :=
  (IsCofiltered.inf_exists (objs A) (homs A)).choose_spec.choose h

lemma coneMap_comp {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) {i j : Fin (m + 1)} (h : i ≤ j) :
    coneMap A (mem_objs' A τ i) ≫ τ.1.down.map (homOfLE h) = coneMap A (mem_objs' A τ j) :=
  (IsCofiltered.inf_exists (objs A) (homs A)).choose_spec.choose_spec _ _ (mem_homs A τ h)

/-- Objects of the cone-compatible subcategory. -/
structure EObj where
  /-- The object. -/
  X : D
  hX : X ∈ objs A

/-- **The cone-compatible subcategory**: arrows commuting with the cone maps. -/
instance : Category (EObj A) where
  Hom a b := {f : a.X ⟶ b.X // coneMap A a.hX ≫ f = coneMap A b.hX}
  id a := ⟨𝟙 _, Category.comp_id _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [← Category.assoc, f.2, g.2]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The inclusion `E ⥤ D`. -/
def eι : EObj A ⥤ D where
  obj a := a.X
  map f := f.1

/-- The cone over the inclusion. -/
def eCone : (Functor.const (EObj A)).obj (apex A) ⟶ eι A where
  app a := coneMap A a.hX
  naturality a b f := by
    exact (Category.id_comp _).trans f.2.symm

/-- The functor `Fin 2 × E ⥤ D` of the cone homotopy. -/
def coneM : Fin 2 × EObj A ⥤ D := Functor.uncurry.obj (ComposableArrows.mk₁ (eCone A))

/-- The lift of a simplex of `A` to `E`. -/
def liftE {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) : ComposableArrows (EObj A) m where
  obj i := ⟨τ.1.down.obj i, mem_objs' A τ i⟩
  map {i j} φ := ⟨τ.1.down.map φ, coneMap_comp A τ (leOfHom φ)⟩
  map_id i := Subtype.ext (τ.1.down.map_id i)
  map_comp f g := Subtype.ext (τ.1.down.map_comp f g)

/-- The chain of the cone homotopy at a simplex `τ` and a path parameter `s`. -/
def coneChain {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) (s : Fin (m + 1) →o Fin 2) :
    ComposableArrows D m :=
  (s.monotone.functor.prod' (liftE A τ)) ⋙ coneM A

/-- **The cone homotopy** `A ⊗ Δ[1] ⟶ N(D)`. -/
def coneHom : (A : SSet) ⊗ Δ[1] ⟶ LN.{w} D where
  app n := TypeCat.ofHom fun q =>
    ULift.up (coneChain (m := n.unop.len) A q.1 (stdSimplex.objEquiv q.2).toOrderHom)
  naturality n n' f := ConcreteCategory.hom_ext _ _ fun q => rfl

lemma mk₁_map_id (k : Fin 2) (f : k ⟶ k) :
    (ComposableArrows.mk₁ (eCone A)).map f = 𝟙 _ := by
  rw [Subsingleton.elim f (𝟙 k), CategoryTheory.Functor.map_id]

lemma coneChain_zero {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) :
    coneChain A τ (OrderHom.const _ 0) = (Functor.const _).obj (apex A) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i i' φ => ?_)
  have h : (coneChain A τ (OrderHom.const _ 0)).map φ = 𝟙 (apex A) := by
    change ((ComposableArrows.mk₁ (eCone A)).map
      ((OrderHom.const (Fin (m + 1)) (0 : Fin 2)).monotone.functor.map φ)).app _ ≫
        ((ComposableArrows.mk₁ (eCone A)).obj 0).map ((liftE A τ).map φ) = _
    erw [mk₁_map_id, NatTrans.id_app, Category.id_comp]
    rfl
  rw [h]
  change 𝟙 (apex A) = 𝟙 (apex A) ≫ 𝟙 (apex A) ≫ 𝟙 (apex A)
  simp

lemma coneChain_one {m : ℕ} (τ : (A : SSet).obj (op ⦋m⦌)) :
    coneChain A τ (OrderHom.const _ 1) = τ.1.down := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i i' φ => ?_)
  have h : (coneChain A τ (OrderHom.const _ 1)).map φ = τ.1.down.map φ := by
    change ((ComposableArrows.mk₁ (eCone A)).map
      ((OrderHom.const (Fin (m + 1)) (1 : Fin 2)).monotone.functor.map φ)).app _ ≫
        ((ComposableArrows.mk₁ (eCone A)).obj 1).map ((liftE A τ).map φ) = _
    erw [mk₁_map_id, NatTrans.id_app, Category.id_comp]
    rfl
  rw [h]
  change τ.1.down.map φ = 𝟙 _ ≫ τ.1.down.map φ ≫ 𝟙 _
  simp

lemma ι₀_coneHom : ι₀ ≫ coneHom.{w} A = stdSimplex.isTerminalObj₀.from _ ≫ ptAt.{w} (apex A) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun τ => ?_)
  obtain ⟨⟨d⟩⟩ := n
  have e : (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet) ⟶ Δ[1]).app (op ⦋d⦌) τ)).toOrderHom =
      OrderHom.const _ 0 := by
    rw [objEquiv_const_app]; rfl
  change ULift.up (coneChain A τ (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (A : SSet) ⟶ Δ[1]).app (op ⦋d⦌) τ)).toOrderHom) = _
  rw [e]
  exact ULift.ext ((coneChain_zero A τ).trans rfl)

lemma ι₁_coneHom : ι₁ ≫ coneHom.{w} A = A.ι := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun τ => ?_)
  obtain ⟨⟨d⟩⟩ := n
  have e : (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (A : SSet) ⟶ Δ[1]).app (op ⦋d⦌) τ)).toOrderHom =
      OrderHom.const _ 1 := by
    rw [objEquiv_const_app]; rfl
  change ULift.up (coneChain A τ (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (A : SSet) ⟶ Δ[1]).app (op ⦋d⦌) τ)).toOrderHom) = _
  rw [e]
  exact ULift.ext (coneChain_one A τ)

/-- **The cone homotopy** from the constant map at the apex to the inclusion of `A`. -/
def coneHomotopy :
    SSet.Homotopy (stdSimplex.isTerminalObj₀.from _ ≫ ptAt.{w} (apex A)) A.ι :=
  mkHomotopy (coneHom.{w} A) (ι₀_coneHom A) (ι₁_coneHom A)

end CofNerve

end HoLim

end StableAdams.EtaleHomotopyType
