module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Slice.ConeCollapse

@[expose] public section

/-!
# Quasicategories: triangles, the edge-quotient category, equivalence edges, `EqArr`, `J`

For a quasicategory `X` (inner horn condition): triangles `T(f, g, h)` with `(d₂, d₀, d₁) = (f, g, h)`;
`L(f, g) = ∃ T(f, 1, g)`, `R(f, g) = ∃ T(1, f, g)`; the category `h₂X` of edges modulo `L`, composed by
inner `2`-horn fillers; equivalence edges (invertible classes); `EqArr(X) ⊆ X^I` the full simplicial
subset on equivalence-edge vertices with evaluations `e₀, e₁`; the codiscrete category `𝒥` on `{0, 1}`
and `J = N𝒥`; `J`-homotopies `K × J → X`; the functor `∞`-category `D^K`; and the right mapping space
`Map^R_X(x, y)` already fixed.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace QCat

universe u

open SSet FunComplex

variable (X : SSet.{u})

/-- **A triangle** `T(f, g, h)`: a `2`-simplex with `(d₂, d₀, d₁) = (f, g, h)`. -/
abbrev Tri {x y z : X _⦋0⦌} (f : X.Edge x y) (g : X.Edge y z) (h : X.Edge x z) : Type u :=
  SSet.Edge.CompStruct f g h

variable {X}

/-- `L(f, g) = ∃ T(f, 1, g)`. -/
def L {x y : X _⦋0⦌} (f g : X.Edge x y) : Prop := Nonempty (Tri X f (SSet.Edge.id y) g)

/-- `R(f, g) = ∃ T(1, f, g)`. -/
def R {x y : X _⦋0⦌} (f g : X.Edge x y) : Prop := Nonempty (Tri X (SSet.Edge.id x) f g)

variable (X)

/-- **The category `h₂X`**: edges modulo `L`, composition by an inner `2`-horn filler. -/
abbrev h2 [X.Quasicategory] : Type u := Truncated.HomotopyCategory₂ ((truncation 2).obj X)

variable {X}

/-- The class of an edge in `h₂X`. -/
noncomputable def cls [X.Quasicategory] {x y : X _⦋0⦌} (f : X.Edge x y) :
    (Truncated.HomotopyCategory₂.mk x : h2 X) ⟶ Truncated.HomotopyCategory₂.mk y :=
  Truncated.HomotopyCategory₂.homMk f.toTruncated

/-- The quotient relation of `h₂X` is `L`. -/
lemma cls_eq_iff [X.Quasicategory] {x y : X _⦋0⦌} (f g : X.Edge x y) : cls f = cls g ↔ L f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **An equivalence edge**: its class in `h₂X` is invertible. -/
def IsEquivEdge [X.Quasicategory] {x y : X _⦋0⦌} (f : X.Edge x y) : Prop := IsIso (cls f)

/-! ### `EqArr(X) ⊆ X^I` -/

/-- The section `Δ[1] → Δ[1] × Δ[0]`. -/
def edgeSec : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] := lift (𝟙 _) (ProductCone.toPt _)

/-- The `1`-simplex of `X` underlying a vertex of `X^I`. -/
def vertexEdgeSimplex (p : (pathObj X) _⦋0⦌) : X _⦋1⦌ := SSet.yonedaEquiv (edgeSec ≫ p)

/-- The `k`-th vertex of a simplex of `X^I`. -/
def vertexOf {U : SimplexCategoryᵒᵖ} (σ : (pathObj X).obj U) (k : Fin (U.unop.len + 1)) : (pathObj X) _⦋0⦌ :=
  (pathObj X).map (SimplexCategory.const ⦋0⦌ U.unop k).op σ

lemma vertexOf_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : (pathObj X).obj U) (k : Fin (V.unop.len + 1)) :
    vertexOf ((pathObj X).map θ σ) k = vertexOf σ (θ.unop.toOrderHom k) := by
  unfold vertexOf
  rw [← Functor.map_comp_apply]
  congr 2

/-- **`EqArr(X)`**: the full simplicial subset of `X^I` on the vertices which are equivalence edges. -/
noncomputable def EqArr [X.Quasicategory] : (pathObj X).Subcomplex where
  obj U := {σ | ∀ k, IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex (vertexOf σ k)))}
  map θ σ hσ k := by
    change IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex (vertexOf ((pathObj X).map θ σ) k)))
    rw [vertexOf_map]
    exact hσ _

/-- The evaluations `e₀, e₁ : EqArr(X) → X`. -/
noncomputable def eqArrEval [X.Quasicategory] (i : Fin 2) : (EqArr (X := X) : SSet.{u}) ⟶ X :=
  (EqArr (X := X)).ι ≫ eval X i

/-! ### `𝒥`, `J` and `J`-homotopies -/

/-- `𝒥`: objects `0, 1`, exactly one arrow between any two objects (in universe `u`). -/
abbrev 𝒥 : Type u := Codiscrete (ULift.{u} (Fin 2))

/-- `J = N𝒥`. -/
abbrev J : SSet.{u} := nerve 𝒥.{u}

/-- The vertex `i` of `J`. -/
def jVertex (i : Fin 2) : J.{u} _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk (ULift.up i))

/-- **A `J`-homotopy from `a` to `b`**: a map `K × J → X` restricting to `a` and `b` at the two
vertices. -/
structure JHomotopy {K X : SSet.{u}} (a b : K ⟶ X) where
  /-- the homotopy -/
  H : K ⊗ J.{u} ⟶ X
  h₀ : lift (𝟙 K) (SSet.const (jVertex 0)) ≫ H = a
  h₁ : lift (𝟙 K) (SSet.const (jVertex 1)) ≫ H = b

/-- **The functor `∞`-category** `D^K`, the actual exponential. -/
abbrev Fun (K D : SSet.{u}) : SSet.{u} := mapObj K D

/-- Maps out of the empty subcomplex. -/
def fromBot {K D : SSet.{u}} (q : SimplexCategory) :
    ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ stdSimplex.obj q ⟶ D where
  app U := ↾fun z => absurd z.1.2 (Set.notMem_empty _)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => absurd z.1.2 (Set.notMem_empty _)

lemma fromBot_ext {K D : SSet.{u}} {q : SimplexCategory}
    (f g : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ stdSimplex.obj q ⟶ D) : f = g :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => absurd z.1.2 (Set.notMem_empty _))

/-- A simplicial set with exactly one simplex in each degree maps to the point by an inner fibration. -/
lemma innerFibration_of_unique {M : SSet.{u}} (hM : ∀ U, Subsingleton (M.obj U)) (pt : ∀ U, M.obj U)
    (hpt : ∀ {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V), M.map θ (pt U) = pt V) :
    InnerFibration (Limits.terminal.from M) := by
  constructor
  intro A B j _
  constructor
  intro t b sq
  let l : B ⟶ M :=
    { app := fun U => ↾fun _ => pt U
      naturality := fun U V θ => ConcreteCategory.hom_ext _ _ (fun _ => (hpt θ).symm) }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := Limits.terminal.hom_ext _ _ }⟩⟩
  exact NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)

/-- **`D^K` is a quasicategory when `D` is**: restriction to the empty subcomplex is an inner
fibration onto a point. -/
instance (K D : SSet.{u}) [D.Quasicategory] : (Fun K D).Quasicategory := by
  rw [quasicategory_iff_innerFibration]
  have hr : innerFibrations (ProductCone.restr (X := D) ((⊥ : K.Subcomplex).ι)) :=
    (ConeCollapse.restr_innerFibration ((⊥ : K.Subcomplex).ι)).mem
  have ht : InnerFibration (Limits.terminal.from (mapObj ((⊥ : K.Subcomplex) : SSet.{u}) D)) :=
    innerFibration_of_unique (fun U => ⟨fun f g => fromBot_ext f g⟩) (fun U => fromBot U.unop)
      (fun θ => fromBot_ext _ _)
  have : Limits.terminal.from (Fun K D) = ProductCone.restr ((⊥ : K.Subcomplex).ι) ≫ Limits.terminal.from _ :=
    Limits.terminal.hom_ext _ _
  rw [this]
  exact ⟨innerFibrations.comp_mem _ _ hr ht.mem⟩

/-- **The right mapping space** `Map^R_X(x, y)`, as already fixed. -/
abbrev MapR (x y : X _⦋0⦌) : SSet.{u} := MappingSpace.RMap x y

end QCat

end StableAdams.SectionedFibrationClassification
