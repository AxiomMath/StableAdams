module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplicial model categories: function complexes and replacement conventions

The generic convention:

* `SimplicialModelData M`: for a model category `M` which is a simplicial category (Mathlib's
  `SimplicialCategory`, i.e. an ordinary category enriched over `SSet` with the enriched laws),
  chosen functorial factorizations for both model pairs, tensors `A ⊗ K` and cotensors `B^K`
  with natural adjunctions `(A ⊗ K ⟶ B) ≃ (K ⟶ Map(A, B)) ≃ (A ⟶ B^K)`, tensor associativity
  and unit comparisons, and the SM7 hypothesis (the Leibniz map of mapping complexes of a
  cofibration and a fibration is a Kan fibration, trivial if either map is weak). These are
  hypotheses of the convention, not a claim that every model category admits them.
* `mapping_simplices`: `Map(A, B)_n ≃ Hom(A ⊗ Δ[n], B) ≃ Hom(A, B^{Δ[n]})`.
* `Mcf`, the full ordinary subcategory of cofibrant-fibrant objects, and `McfS`, the full
  *simplicial* subcategory (the ordinary category `Mcf` keeps only vertices as arrows).
* `Q`, `q`: the functorial cofibrant replacement from `∅ → A`; `R`, `j`: the functorial
  trivial-cofibration/fibration factorization of `X → *`; `C = R ∘ Q`, valued in `Mcf`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

/-- Kan fibrations of simplicial sets (right lifting against all horn inclusions `J`). -/
def IsKanFibration {X Y : SSet.{v}} (f : X ⟶ Y) : Prop := SSet.modelCategoryQuillen.J.rlp f

variable (M : Type u) [Category.{v} M]

/-- **The simplicial model convention.** -/
structure SimplicialModelData [ModelCategory M] [SimplicialCategory M] where
  /-- chosen functorial (cofibration, trivial fibration) factorizations -/
  factCof : FunctorialFactorizationData (cofibrations M) (trivialFibrations M)
  /-- chosen functorial (trivial cofibration, fibration) factorizations -/
  factTrivCof : FunctorialFactorizationData (trivialCofibrations M) (fibrations M)
  /-- tensors `A ⊗ K` -/
  tensor : M ⥤ SSet.{v} ⥤ M
  /-- cotensors `B^K` -/
  cotensor : SSet.{v}ᵒᵖ ⥤ M ⥤ M
  /-- the tensor adjunction `(A ⊗ K ⟶ B) ≃ (K ⟶ Map(A, B))` -/
  tensorEquiv (A B : M) (K : SSet.{v}) : ((tensor.obj A).obj K ⟶ B) ≃ (K ⟶ sHom A B)
  tensorEquiv_naturality_K (A B : M) {K K' : SSet.{v}} (k : K' ⟶ K)
    (f : (tensor.obj A).obj K ⟶ B) :
    tensorEquiv A B K' ((tensor.obj A).map k ≫ f) = k ≫ tensorEquiv A B K f
  tensorEquiv_naturality_B (A : M) {B B' : M} (K : SSet.{v}) (g : B ⟶ B')
    (f : (tensor.obj A).obj K ⟶ B) :
    tensorEquiv A B' K (f ≫ g) = tensorEquiv A B K f ≫ ((sHomFunctor M).obj (op A)).map g
  tensorEquiv_naturality_A {A A' : M} (B : M) (K : SSet.{v}) (a : A' ⟶ A)
    (f : (tensor.obj A).obj K ⟶ B) :
    tensorEquiv A' B K ((tensor.map a).app K ≫ f) =
      tensorEquiv A B K f ≫ ((sHomFunctor M).map a.op).app B
  /-- the cotensor adjunction `(A ⟶ B^K) ≃ (K ⟶ Map(A, B))` -/
  cotensorEquiv (A B : M) (K : SSet.{v}) : (A ⟶ (cotensor.obj (op K)).obj B) ≃ (K ⟶ sHom A B)
  cotensorEquiv_naturality_K (A B : M) {K K' : SSet.{v}} (k : K' ⟶ K)
    (f : A ⟶ (cotensor.obj (op K)).obj B) :
    cotensorEquiv A B K' (f ≫ (cotensor.map k.op).app B) = k ≫ cotensorEquiv A B K f
  cotensorEquiv_naturality_B (A : M) {B B' : M} (K : SSet.{v}) (g : B ⟶ B')
    (f : A ⟶ (cotensor.obj (op K)).obj B) :
    cotensorEquiv A B' K (f ≫ (cotensor.obj (op K)).map g) =
      cotensorEquiv A B K f ≫ ((sHomFunctor M).obj (op A)).map g
  cotensorEquiv_naturality_A {A A' : M} (B : M) (K : SSet.{v}) (a : A' ⟶ A)
    (f : A ⟶ (cotensor.obj (op K)).obj B) :
    cotensorEquiv A' B K (a ≫ f) = cotensorEquiv A B K f ≫ ((sHomFunctor M).map a.op).app B
  /-- tensor associativity comparison `A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L` -/
  tensorAssoc (A : M) (K L : SSet.{v}) :
    (tensor.obj A).obj (K ⊗ L) ≅ (tensor.obj ((tensor.obj A).obj K)).obj L
  /-- tensor unit comparison `A ⊗ Δ[0] ≅ A` -/
  tensorUnit (A : M) : (tensor.obj A).obj (𝟙_ SSet.{v}) ≅ A
  tensorAssoc_naturality {A A' : M} (a : A ⟶ A') (K L : SSet.{v}) :
    (tensor.map a).app (K ⊗ L) ≫ (tensorAssoc A' K L).hom =
      (tensorAssoc A K L).hom ≫ (tensor.map ((tensor.map a).app K)).app L
  tensorUnit_naturality {A A' : M} (a : A ⟶ A') :
    (tensor.map a).app (𝟙_ SSet.{v}) ≫ (tensorUnit A').hom = (tensorUnit A).hom ≫ a
  /-- **SM7**: for a cofibration `i` and a fibration `p`, the Leibniz map
  `Map(A', B) → Map(A, B) ×_{Map(A, B')} Map(A', B')` is a Kan fibration, trivial if `i` or `p`
  is a weak equivalence. -/
  sm7 : ∀ {A A' B B' : M} (i : A ⟶ A') (p : B ⟶ B') [Cofibration i] [Fibration p]
    (sq : (sHomFunctor M).PullbackObjObj i p),
    IsKanFibration sq.π ∧ (WeakEquivalence i ∨ WeakEquivalence p → SSetW.IsWeakEquivalence sq.π)

variable {M}

namespace SimplicialModelData

variable [ModelCategory M] [SimplicialCategory M] (D : SimplicialModelData M)

/-- **The `n`-simplices of the function complex**:
`Map(A, B)_n ≃ Hom(A ⊗ Δ[n], B) ≃ Hom(A, B^{Δ[n]})`. -/
noncomputable def mapping_simplices (A B : M) (n : ℕ) :
    ((D.tensor.obj A).obj Δ[n] ⟶ B) ≃ (sHom A B) _⦋n⦌ :=
  (D.tensorEquiv A B Δ[n]).trans SSet.yonedaEquiv

/-- The cotensor form of the `n`-simplices of the function complex. -/
noncomputable def mapping_simplices' (A B : M) (n : ℕ) :
    (A ⟶ (D.cotensor.obj (op Δ[n])).obj B) ≃ (sHom A B) _⦋n⦌ :=
  (D.cotensorEquiv A B Δ[n]).trans SSet.yonedaEquiv

end SimplicialModelData

/-! ### Cofibrant-fibrant objects -/

section Cf

variable (M) [ModelCategory M]

/-- Cofibrant and fibrant objects. -/
def cfProperty : ObjectProperty M := fun X => IsCofibrant X ∧ IsFibrant X

/-- `M_cf`: the full **ordinary** subcategory of cofibrant-fibrant objects (arrows are the
vertices of the mapping complexes). -/
abbrev Mcf := (cfProperty M).FullSubcategory

/-- The full simplicial subcategory on a property of objects: same mapping complexes. -/
def SimplicialFull (P : ObjectProperty M) : Type u :=
  InducedCategory M (ObjectProperty.FullSubcategory.obj (P := P))

variable {M}

instance (P : ObjectProperty M) : Category.{v} (SimplicialFull M P) :=
  inferInstanceAs (Category (InducedCategory M (ObjectProperty.FullSubcategory.obj (P := P))))

variable [SimplicialCategory M]

instance (P : ObjectProperty M) : EnrichedCategory SSet.{v} (SimplicialFull M P) where
  Hom X Y := sHom (C := M) X.obj Y.obj
  id X := eId SSet.{v} (C := M) X.obj
  comp X Y Z := eComp SSet.{v} (C := M) X.obj Y.obj Z.obj
  id_comp X Y := e_id_comp SSet.{v} (C := M) X.obj Y.obj
  comp_id X Y := e_comp_id SSet.{v} (C := M) X.obj Y.obj
  assoc W X Y Z := e_assoc SSet.{v} (C := M) W.obj X.obj Y.obj Z.obj

instance (P : ObjectProperty M) : SimplicialCategory (SimplicialFull M P) where
  homEquiv {X Y} := (InducedCategory.homEquiv (F := ObjectProperty.FullSubcategory.obj (P := P))
    (X := X) (Y := Y)).trans (eHomEquiv SSet.{v} (C := M) (X := X.obj) (Y := Y.obj))
  homEquiv_id X := eHomEquiv_id SSet.{v} (C := M) X.obj
  homEquiv_comp f g := eHomEquiv_comp SSet.{v} (C := M) (InducedCategory.homEquiv f)
    (InducedCategory.homEquiv g)

variable (M)

/-- `𝓜_cf`: the full simplicial subcategory of cofibrant-fibrant objects. -/
abbrev McfS := SimplicialFull M (cfProperty M)

end Cf

/-! ### Functorial replacements -/

section Replacement

variable [ModelCategory M]

/-- `A ↦ (∅ → A)`. -/
noncomputable def fromInitial : M ⥤ Arrow M where
  obj A := Arrow.mk (initial.to A)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)

/-- `X ↦ (X → *)`. -/
noncomputable def toTerminal : M ⥤ Arrow M where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _)

variable (F₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (F₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))

/-- **Functorial cofibrant replacement** `Q A`, from the factorization of `∅ → A`. -/
noncomputable def Q : M ⥤ M := fromInitial ⋙ F₁.Z

/-- `q_A : Q A → A`. -/
noncomputable def q (A : M) : (Q F₁).obj A ⟶ A := F₁.p.app (fromInitial.obj A)

lemma q_naturality {A B : M} (f : A ⟶ B) : (Q F₁).map f ≫ q F₁ B = q F₁ A ≫ f :=
  F₁.p.naturality (fromInitial.map f)

instance isCofibrant_Q (A : M) : IsCofibrant ((Q F₁).obj A) := by
  rw [isCofibrant_iff]
  have h : initial.to ((Q F₁).obj A) = F₁.i.app (fromInitial.obj A) := initial.hom_ext _ _
  have := (cofibration_iff (F₁.i.app (fromInitial.obj A))).2 (F₁.hi _)
  rw [h]
  exact this

lemma q_trivialFibration (A : M) : trivialFibrations M (q F₁ A) := F₁.hp _

/-- **Functorial fibrant replacement** `R X`, from the factorization of `X → *`. -/
noncomputable def R : M ⥤ M := toTerminal ⋙ F₂.Z

/-- `j_X : X → R X`. -/
noncomputable def j (X : M) : X ⟶ (R F₂).obj X := F₂.i.app (toTerminal.obj X)

lemma j_naturality {X Y : M} (f : X ⟶ Y) : f ≫ j F₂ Y = j F₂ X ≫ (R F₂).map f :=
  F₂.i.naturality (toTerminal.map f)

lemma j_trivialCofibration (X : M) : trivialCofibrations M (j F₂ X) := F₂.hi _

instance isFibrant_R (X : M) : IsFibrant ((R F₂).obj X) := by
  rw [isFibrant_iff]
  have h : terminal.from ((R F₂).obj X) = F₂.p.app (toTerminal.obj X) := terminal.hom_ext _ _
  have := (fibration_iff (F₂.p.app (toTerminal.obj X))).2 (F₂.hp _)
  rw [h]
  exact this

instance isCofibrant_R (X : M) [IsCofibrant X] : IsCofibrant ((R F₂).obj X) := by
  have : Cofibration (j F₂ X) := (cofibration_iff _).2 (j_trivialCofibration F₂ X).1
  exact isCofibrant_of_cofibration (j F₂ X)

/-- `C = R Q`. -/
noncomputable def Crep : M ⥤ M := Q F₁ ⋙ R F₂

/-- `C A` is cofibrant and fibrant, so `C` lands in `M_cf`. -/
noncomputable def CrepCf : M ⥤ Mcf M :=
  (cfProperty M).lift (Crep F₁ F₂) fun A =>
    ⟨isCofibrant_R F₂ ((Q F₁).obj A), isFibrant_R F₂ ((Q F₁).obj A)⟩

end Replacement

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
