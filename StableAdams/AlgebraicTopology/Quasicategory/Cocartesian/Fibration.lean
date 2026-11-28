module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverse
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.PrefixSlice
public import StableAdams.CategoryTheory.Monoidal.Permutative.Topological
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# CoCartesian fibrations, symmetric monoidal presentations and tagged enriched homs

The remaining conventions of the coCartesian package (the prefix slices `E_{a/}`, the comparison
`c_e` and the coCartesian edges are `StableAdams.SectionedFibrationClassification.PrefixSlice`):

* a **coCartesian fibration** is an inner fibration with a coCartesian lift of every base edge
  from every prescribed source vertex;
* a **symmetric monoidal `∞`-category** is presented by a coCartesian fibration `p : C → N(Fin_*)`
  whose inert projections `ρ^i : ⟨n⟩ → ⟨1⟩` give the fiber Segal equivalences: actual
  coCartesian transports `h_i : C_⟨n⟩ × Δ[1] → C` over `ρ^i` starting at the inclusion, whose
  ends `C_⟨n⟩ → C_⟨1⟩` assemble to a categorical equivalence `C_⟨n⟩ → ∏_{i} C_⟨1⟩` (for `n = 0`
  this says the fiber at `⟨0⟩` is equivalent to the point);
* for an enriched functor `p : D → B` to an ordinary category with constant enrichment, the
  **tagged homs** `D(u, v)_α` are the degreewise inverse images of `α : pu → pv`, and composition
  respects tags.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace CoCart

universe v u

open SSet PrefixSlice

/-! ### CoCartesian fibrations -/

/-- **A coCartesian fibration**: an inner fibration with a coCartesian lift of every base edge from
every prescribed source vertex. -/
def IsCoCartesianFibration {E S : SSet.{u}} (p : E ⟶ S) : Prop :=
  InnerFibration p ∧ ∀ (e₀ : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ E), x ≫ p = SSet.stdSimplex.δ 1 ≫ e₀ →
    ∃ e : (Δ[1] : SSet.{u}) ⟶ E, SSet.stdSimplex.δ 1 ≫ e = x ∧ e ≫ p = e₀ ∧ IsCoCartesian p e

/-! ### Strict fibers -/

/-- **The strict fiber** of `p : E → S` at a vertex `s`. -/
def fib {E S : SSet.{u}} (p : E ⟶ S) (s : S _⦋0⦌) : E.Subcomplex where
  obj U := {σ | p.app U σ = S.map (SimplexCategory.const U.unop ⦋0⦌ 0).op s}
  map {U V} θ σ hσ := by
    change p.app V (E.map θ σ) = _
    have hσ' : p.app U σ = S.map (SimplexCategory.const U.unop ⦋0⦌ 0).op s := hσ
    rw [NatTrans.naturality_apply, hσ', ← Functor.map_comp_apply]
    exact congrArg (fun φ => S.map φ s) (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-! ### `N(Fin_*)` and the inert projections -/

/-- `Fin_*`, made small in universe `u`. -/
abbrev FinS : Type u := AsSmall.{u} FinPt

/-- `N(Fin_*)`. -/
abbrev NFin : SSet.{u} := nerve FinS.{u}

/-- The object `⟨n⟩`. -/
abbrev pt (n : ℕ) : FinS.{u} := AsSmall.up.obj ⟨n⟩

/-- The vertex `⟨n⟩` of `N(Fin_*)`. -/
def vtx (n : ℕ) : NFin.{u} _⦋0⦌ := nerveEquiv.symm (pt n)

/-- **The inert projection** `ρ^i : ⟨n⟩ → ⟨1⟩`, sending `i + 1` to `1` and everything else to the
base point. -/
def ρ {n : ℕ} (i : Fin n) : (⟨n⟩ : FinPt) ⟶ ⟨1⟩ :=
  ⟨fun j => if j = i.succ then 1 else 0, by simp [Fin.ext_iff]⟩

/-- The edge `ρ^i` of `N(Fin_*)`, as a map `Δ[1] → N(Fin_*)`. -/
def ρEdge {n : ℕ} (i : Fin n) : (Δ[1] : SSet.{u}) ⟶ NFin.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map (ρ i)))

/-- The vertex `t` of `Δ[1]`, constant on `K`. -/
abbrev vI (K : SSet.{u}) (t : Fin 2) : K ⟶ K ⊗ Δ[1] := lift (𝟙 K) (SSet.const (SSet.yonedaEquiv
  (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ t))))

/-- **Segal transport data** at `⟨n⟩`: coCartesian transports `h_i : C_⟨n⟩ × Δ[1] → C` over `ρ^i`,
starting at the inclusion of the fiber and ending at maps `t_i : C_⟨n⟩ → C_⟨1⟩`. -/
structure SegalTransport {C : SSet.{u}} (p : C ⟶ NFin.{u}) (n : ℕ) where
  /-- the transports -/
  h : Fin n → ((fib p (vtx n) : SSet.{u}) ⊗ Δ[1] ⟶ C)
  /-- their ends -/
  t : Fin n → ((fib p (vtx n) : SSet.{u}) ⟶ (fib p (vtx 1) : SSet.{u}))
  h_zero : ∀ i, vI _ 0 ≫ h i = (fib p (vtx n)).ι
  h_one : ∀ i, vI _ 1 ≫ h i = t i ≫ (fib p (vtx 1)).ι
  h_over : ∀ i, h i ≫ p = snd _ _ ≫ ρEdge i
  h_coCart : ∀ i (x : (Δ[0] : SSet.{u}) ⟶ (fib p (vtx n) : SSet.{u})),
    IsCoCartesian p (lift (SSet.const (SSet.yonedaEquiv x)) (𝟙 _) ≫ h i)

/-- **A symmetric monoidal `∞`-category**, presented by a coCartesian fibration over `N(Fin_*)`
whose inert projections give the fiber Segal equivalences `C_⟨n⟩ → ∏_{i<n} C_⟨1⟩` (including the
terminal fiber at `⟨0⟩`). -/
def IsSymMonPresentation {C : SSet.{u}} (p : C ⟶ NFin.{u}) : Prop :=
  IsCoCartesianFibration p ∧ ∀ n : ℕ, ∃ T : SegalTransport p n,
    JInv.IsCatEquivJ (Pi.lift T.t : (fib p (vtx n) : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin n => (fib p (vtx 1) : SSet.{u}))

/-! ### Constant enrichment and tagged homs -/

/-- An ordinary category `B`, regarded with constant enrichment. -/
def ConstEnr (B : Type u) : Type u := B

/-- The underlying object. -/
abbrev toB {B : Type u} (a : ConstEnr B) : B := a

/-- The constant simplicial set on a type. -/
abbrev cst (X : Type v) : SSet.{v} := (Functor.const SimplexCategoryᵒᵖ).obj X

instance (B : Type u) [Category.{v} B] : EnrichedCategory SSet.{v} (ConstEnr B) where
  Hom a b := cst (toB a ⟶ toB b)
  id a := { app := fun _ => ↾fun _ => 𝟙 (toB a), naturality := fun _ _ _ => rfl }
  comp a b c := { app := fun _ => ↾fun fg => fg.1 ≫ fg.2, naturality := fun _ _ _ => rfl }
  id_comp a b := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => by
    change 𝟙 _ ≫ (show toB a ⟶ toB b from f) = f
    exact Category.id_comp _)
  comp_id a b := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => by
    change (show toB a ⟶ toB b from f) ≫ 𝟙 _ = f
    exact Category.comp_id _)
  assoc a b c d := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun fgh => by
    change ((show toB a ⟶ toB b from fgh.1) ≫ (show toB b ⟶ toB c from fgh.2.1)) ≫ (show toB c ⟶ toB d from fgh.2.2) =
      (show toB a ⟶ toB b from fgh.1) ≫ ((show toB b ⟶ toB c from fgh.2.1) ≫ (show toB c ⟶ toB d from fgh.2.2))
    exact Category.assoc _ _ _)

variable {O : Type u} [EnrichedCategory SSet.{v} O] {B : Type u} [Category.{v} B]

end CoCart

end StableAdams.SectionedFibrationClassification
