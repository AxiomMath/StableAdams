module

public import Aesop.BuiltinRules
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.TensorPushoutProduct
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Completions of parameter squares

For the stipulated simplicial model
category `D : SimplicialModelFunctionComplex.SimplicialModelData M` and `C = M_cf` (objects cofibrant and fibrant, marked
arrows the ordinary weak equivalences), `K = Δ[q]` (any simplicial set works):

* `tensorTrivCof`: `i ⊗ K` is a trivial cofibration for a trivial cofibration `i`
  (pushout-product axiom `HammockColumnNormalization.tensorPushoutProduct` with `∅ ⟶ K`);
* `cotensorTrivFib`: `p^K` is a trivial fibration for a trivial fibration `p` (adjunction
  `- ⊗ K ⊣ (-)^K`, `tensorCotensorAdj`);
* `TensorInput`/`tensorCompletion`: for a trivial cofibration `i : A ⟶ A'` in `C` and
  `f : A ⊗ K ⟶ B`, the bifibrant `B' = R(B ⊔_{A ⊗ K} A' ⊗ K)`, the trivial cofibration
  `v : B ⟶ B'` and `g : A' ⊗ K ⟶ B'` with `v f = g (i ⊗ 1)`; functorial for maps of inputs whose
  vertical maps are weak and whose squares commute (`tensorCompletionMap`, weak, compatible with
  `v` and `g`, preserving identities and composition);
* dually `CotensorInput`/`cotensorCompletion`: for a trivial fibration `p : B' ⟶ B` and
  `f : A ⊗ K ⟶ B`, the bifibrant `A' = Q(A ×_{B^K} B'^K)`, the trivial fibration `u : A' ⟶ A` and
  `g : A' ⊗ K ⟶ B'` with `p g = f (u ⊗ 1)`; functorial likewise.

No constancy of the new parameter arrow is asserted.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M)

/-- `A ⊗ K` -/
abbrev tens (A : M) (K : SSet.{v}) : M := (D.tensor.obj A).obj K

/-- `i ⊗ K` -/
abbrev tensMap {A A' : M} (i : A ⟶ A') (K : SSet.{v}) : tens D A K ⟶ tens D A' K :=
  (D.tensor.map i).app K

/-! ### `- ⊗ K ⊣ (-)^K` -/

/-- The adjunction `- ⊗ K ⊣ (-)^K`: `Hom(A ⊗ K, B) ≃ Hom(K, Map(A, B)) ≃ Hom(A, B^K)`. -/
noncomputable def tensorCotensorAdj (K : SSet.{v}) :
    D.tensor.flip.obj K ⊣ D.cotensor.obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B => (D.tensorEquiv A B K).trans (D.cotensorEquiv A B K).symm
      homEquiv_naturality_left_symm := fun {A' A B} a g => by
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
        rw [Equiv.symm_apply_eq, D.cotensorEquiv_naturality_A]
        erw [D.tensorEquiv_naturality_A, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {A B B'} f b => by
        simp only [Equiv.trans_apply]
        rw [Equiv.symm_apply_eq, D.cotensorEquiv_naturality_B, Equiv.apply_symm_apply,
          D.tensorEquiv_naturality_B] }

/-- `A ⊗ ∅` is initial (`A ⊗ -` is a left adjoint). -/
noncomputable def isInitial_tens_initial (A : M) : IsInitial (tens D A (⊥_ SSet.{v})) :=
  have := (SimplicialModelData.tensorAdj D A).leftAdjoint_preservesColimits
  IsInitial.isInitialObj (D.tensor.obj A) _ initialIsInitial

/-- The pushout-product structure of `i` and `∅ ⟶ K` whose `ι` is `i ⊗ K`. -/
noncomputable def ppInitial {A A' : M} (i : A ⟶ A') (K : SSet.{v}) :
    D.tensor.PushoutObjObj i (initial.to K) where
  pt := tens D A K
  inl := (isInitial_tens_initial D A').to _
  inr := 𝟙 _
  isPushout := IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    ((isInitial_tens_initial D A).hom_ext _ _) (fun s => s.inr)
    (fun s => (isInitial_tens_initial D A').hom_ext _ _) (fun s => Category.id_comp _)
    (fun s m _ h => by rw [← h, Category.id_comp]))
  ι := tensMap D i K
  inl_ι := (isInitial_tens_initial D A').hom_ext _ _
  inr_ι := Category.id_comp _

/-- **The tensor of a trivial cofibration with any `K` is a trivial cofibration.** -/
theorem tensorTrivCof {A A' : M} (i : A ⟶ A') (hi : trivialCofibrations M i) (K : SSet.{v}) :
    trivialCofibrations M (tensMap D i K) := by
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff i).1 hi
  obtain ⟨h1, h2⟩ := HammockColumnNormalization.tensorPushoutProduct D i (initial.to K) (ppInitial D i K)
  exact (mem_trivialCofibrations_iff _).2 ⟨h1, h2 (Or.inl hw)⟩

/-- The tensor of a cofibration with any `K` is a cofibration. -/
theorem tensorCof {A A' : M} (i : A ⟶ A') [Cofibration i] (K : SSet.{v}) :
    Cofibration (tensMap D i K) :=
  (HammockColumnNormalization.tensorPushoutProduct D i (initial.to K) (ppInitial D i K)).1

/-- **The cotensor of a trivial fibration with any `K` is a trivial fibration.** -/
theorem cotensorTrivFib {B B' : M} (p : B' ⟶ B) (hp : trivialFibrations M p) (K : SSet.{v}) :
    trivialFibrations M ((D.cotensor.obj (op K)).map p) := by
  rw [← cofibrations_rlp]
  intro A A' i hi
  have : Cofibration i := (HomotopicalAlgebra.cofibration_iff i).2 hi
  rw [← (tensorCotensorAdj D K).hasLiftingProperty_iff]
  have : Cofibration ((D.tensor.flip.obj K).map i) := tensorCof D i K
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).1 hp
  infer_instance

/-! ### The tensor completion -/

section Tensor

variable (K : SSet.{v})

/-- The input of the tensor completion: a trivial cofibration `i : A ⟶ A'` in `C = M_cf` and a
parameter map `f : A ⊗ K ⟶ B` with `B ∈ C`. -/
structure TensorInput where
  A : M
  A' : M
  B : M
  hA : cfProperty M A
  hA' : cfProperty M A'
  hB : cfProperty M B
  i : A ⟶ A'
  hi : trivialCofibrations M i
  f : tens D A K ⟶ B

variable {D K}

/-- A map of inputs: weak (marked) vertical maps and commuting parameter squares. -/
structure TensorInput.Hom (X Y : TensorInput D K) where
  αA : X.A ⟶ Y.A
  αA' : X.A' ⟶ Y.A'
  αB : X.B ⟶ Y.B
  wA : weakEquivalences M αA
  wA' : weakEquivalences M αA'
  wB : weakEquivalences M αB
  sq_i : X.i ≫ αA' = αA ≫ Y.i
  sq_f : X.f ≫ αB = tensMap D αA K ≫ Y.f

/-- The identity map of inputs. -/
def TensorInput.Hom.id (X : TensorInput D K) : X.Hom X where
  αA := 𝟙 _
  αA' := 𝟙 _
  αB := 𝟙 _
  wA := (weakEquivalences M).id_mem _
  wA' := (weakEquivalences M).id_mem _
  wB := (weakEquivalences M).id_mem _
  sq_i := by simp
  sq_f := by simp [tensMap]

/-- Composition of maps of inputs. -/
def TensorInput.Hom.comp {X Y Z : TensorInput D K} (φ : X.Hom Y) (ψ : Y.Hom Z) : X.Hom Z where
  αA := φ.αA ≫ ψ.αA
  αA' := φ.αA' ≫ ψ.αA'
  αB := φ.αB ≫ ψ.αB
  wA := (weakEquivalences M).comp_mem _ _ φ.wA ψ.wA
  wA' := (weakEquivalences M).comp_mem _ _ φ.wA' ψ.wA'
  wB := (weakEquivalences M).comp_mem _ _ φ.wB ψ.wB
  sq_i := by rw [reassoc_of% φ.sq_i, ψ.sq_i, Category.assoc]
  sq_f := by
    rw [reassoc_of% φ.sq_f, ψ.sq_f, tensMap, tensMap, tensMap, D.tensor.map_comp]
    simp

variable (D K)

/-- `P = B ⊔_{A ⊗ K} (A' ⊗ K)`. -/
noncomputable abbrev TensorInput.P (X : TensorInput D K) : M := pushout X.f (tensMap D X.i K)

/-- **The completed object** `B' = R P`. -/
noncomputable abbrev TensorInput.B' (X : TensorInput D K) : M := (SimplicialModelFunctionComplex.R D.factTrivCof).obj X.P

/-- **The trivial cofibration** `v : B ⟶ B'`. -/
noncomputable def TensorInput.v (X : TensorInput D K) : X.B ⟶ X.B' :=
  pushout.inl _ _ ≫ SimplicialModelFunctionComplex.j D.factTrivCof X.P

/-- **The completed parameter map** `g : A' ⊗ K ⟶ B'`. -/
noncomputable def TensorInput.g (X : TensorInput D K) : tens D X.A' K ⟶ X.B' :=
  pushout.inr _ _ ≫ SimplicialModelFunctionComplex.j D.factTrivCof X.P

variable {D K}

lemma TensorInput.inl_trivCof (X : TensorInput D K) :
    trivialCofibrations M (pushout.inl X.f (tensMap D X.i K)) :=
  MorphismProperty.of_isPushout (IsPushout.of_hasPushout _ _) (tensorTrivCof D X.i X.hi K)

/-- **The tensor completion**: `B'` is bifibrant, `v` is a trivial cofibration, and
`v f = g (i ⊗ 1)`. -/
theorem tensorCompletion (X : TensorInput D K) :
    cfProperty M (X.B' D K) ∧ trivialCofibrations M (X.v D K) ∧
      X.f ≫ X.v D K = tensMap D X.i K ≫ X.g D K := by
  have hv : trivialCofibrations M (X.v D K) :=
    (trivialCofibrations M).comp_mem _ _ X.inl_trivCof (SimplicialModelFunctionComplex.j_trivialCofibration _ _)
  refine ⟨⟨?_, SimplicialModelFunctionComplex.isFibrant_R _ _⟩, hv, ?_⟩
  · have : IsCofibrant X.B := X.hB.1
    have : Cofibration (X.v D K) := (mem_trivialCofibrations_iff _).1 hv |>.1
    exact isCofibrant_of_cofibration (X.v D K)
  · exact pushout.condition_assoc _

/-- The induced map of pushouts. -/
noncomputable def TensorInput.Hom.Pmap {X Y : TensorInput D K} (φ : X.Hom Y) :
    X.P ⟶ Y.P :=
  pushout.map _ _ _ _ φ.αB (tensMap D φ.αA' K) (tensMap D φ.αA K) φ.sq_f (by
    rw [tensMap, tensMap, tensMap, tensMap, ← NatTrans.comp_app, ← D.tensor.map_comp, φ.sq_i,
      D.tensor.map_comp, NatTrans.comp_app])

@[reassoc (attr := simp)]
lemma TensorInput.Hom.inl_Pmap {X Y : TensorInput D K} (φ : X.Hom Y) :
    pushout.inl X.f (tensMap D X.i K) ≫ φ.Pmap = φ.αB ≫ pushout.inl Y.f (tensMap D Y.i K) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma TensorInput.Hom.inr_Pmap {X Y : TensorInput D K} (φ : X.Hom Y) :
    pushout.inr X.f (tensMap D X.i K) ≫ φ.Pmap =
      tensMap D φ.αA' K ≫ pushout.inr Y.f (tensMap D Y.i K) :=
  pushout.inr_desc _ _ _

/-- **The functorial completion map** `B'_X ⟶ B'_Y`. -/
noncomputable def tensorCompletionMap {X Y : TensorInput D K} (φ : X.Hom Y) :
    X.B' D K ⟶ Y.B' D K :=
  (SimplicialModelFunctionComplex.R D.factTrivCof).map φ.Pmap

lemma TensorInput.Hom.Pmap_id (X : TensorInput D K) : (TensorInput.Hom.id X).Pmap = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [TensorInput.Hom.inl_Pmap, Category.comp_id]; exact Category.id_comp _
  · rw [TensorInput.Hom.inr_Pmap, Category.comp_id]
    change (D.tensor.map (𝟙 _)).app K ≫ _ = _
    rw [D.tensor.map_id]; exact Category.id_comp _

lemma TensorInput.Hom.Pmap_comp {X Y Z : TensorInput D K} (φ : X.Hom Y) (ψ : Y.Hom Z) :
    (φ.comp ψ).Pmap = φ.Pmap ≫ ψ.Pmap := by
  apply pushout.hom_ext
  · rw [TensorInput.Hom.inl_Pmap, TensorInput.Hom.inl_Pmap_assoc, TensorInput.Hom.inl_Pmap]
    exact Category.assoc _ _ _
  · rw [TensorInput.Hom.inr_Pmap, TensorInput.Hom.inr_Pmap_assoc, TensorInput.Hom.inr_Pmap]
    change (D.tensor.map (φ.αA' ≫ ψ.αA')).app K ≫ _ = _
    rw [D.tensor.map_comp, NatTrans.comp_app, Category.assoc]

/-- **Functoriality of the tensor completion.** The completion map is weak (marked), compatible
with `v` and `g`, and preserves identities and composition. -/
theorem tensorCompletionMap_spec {X Y : TensorInput D K} (φ : X.Hom Y) :
    weakEquivalences M (tensorCompletionMap φ) ∧
      X.v D K ≫ tensorCompletionMap φ = φ.αB ≫ Y.v D K ∧
      X.g D K ≫ tensorCompletionMap φ = tensMap D φ.αA' K ≫ Y.g D K := by
  have hP : weakEquivalences M φ.Pmap := by
    have h1 := φ.inl_Pmap
    have h2 : weakEquivalences M (pushout.inl X.f (tensMap D X.i K) ≫ φ.Pmap) := by
      rw [h1]; exact (weakEquivalences M).comp_mem _ _ φ.wB Y.inl_trivCof.2
    exact (weakEquivalences M).of_precomp _ _ X.inl_trivCof.2 h2
  have hj := SimplicialModelFunctionComplex.j_naturality D.factTrivCof φ.Pmap
  refine ⟨?_, ?_, ?_⟩
  · have h3 : weakEquivalences M (φ.Pmap ≫ SimplicialModelFunctionComplex.j D.factTrivCof Y.P) :=
      (weakEquivalences M).comp_mem _ _ hP (SimplicialModelFunctionComplex.j_trivialCofibration _ _).2
    rw [hj] at h3
    exact (weakEquivalences M).of_precomp _ _ (SimplicialModelFunctionComplex.j_trivialCofibration _ _).2 h3
  · simp only [TensorInput.v, tensorCompletionMap, Category.assoc, ← hj]
    rw [φ.inl_Pmap_assoc]
  · simp only [TensorInput.g, tensorCompletionMap, Category.assoc, ← hj]
    rw [φ.inr_Pmap_assoc]

theorem tensorCompletionMap_id (X : TensorInput D K) :
    tensorCompletionMap (TensorInput.Hom.id X) = 𝟙 _ := by
  rw [tensorCompletionMap, TensorInput.Hom.Pmap_id, CategoryTheory.Functor.map_id]

theorem tensorCompletionMap_comp {X Y Z : TensorInput D K} (φ : X.Hom Y) (ψ : Y.Hom Z) :
    tensorCompletionMap (φ.comp ψ) = tensorCompletionMap φ ≫ tensorCompletionMap ψ := by
  rw [tensorCompletionMap, TensorInput.Hom.Pmap_comp, CategoryTheory.Functor.map_comp]; rfl

end Tensor

/-! ### The cotensor completion -/

section Cotensor

variable (K : SSet.{v})

/-- `B^K` -/
abbrev cot (B : M) : M := (D.cotensor.obj (op K)).obj B

/-- `p^K` -/
abbrev cotMap {B B' : M} (p : B' ⟶ B) : cot D K B' ⟶ cot D K B := (D.cotensor.obj (op K)).map p

/-- The adjoint `f̄ : A ⟶ B^K` of `f : A ⊗ K ⟶ B`. -/
noncomputable abbrev adj {A B : M} (f : tens D A K ⟶ B) : A ⟶ cot D K B :=
  ((tensorCotensorAdj D K).homEquiv A B) f

/-- The input of the dual completion: a trivial fibration `p : B' ⟶ B` in `C` and a parameter
map `f : A ⊗ K ⟶ B` with `A ∈ C`. -/
structure CotensorInput where
  A : M
  B : M
  B' : M
  hA : cfProperty M A
  hB : cfProperty M B
  hB' : cfProperty M B'
  p : B' ⟶ B
  hp : trivialFibrations M p
  f : tens D A K ⟶ B

variable {D K}

/-- A map of dual inputs: weak vertical maps and commuting squares. -/
structure CotensorInput.Hom (X Y : CotensorInput D K) where
  αA : X.A ⟶ Y.A
  αB : X.B ⟶ Y.B
  αB' : X.B' ⟶ Y.B'
  wA : weakEquivalences M αA
  wB : weakEquivalences M αB
  wB' : weakEquivalences M αB'
  sq_p : X.p ≫ αB = αB' ≫ Y.p
  sq_f : X.f ≫ αB = tensMap D αA K ≫ Y.f

/-- The identity map of dual inputs. -/
def CotensorInput.Hom.id (X : CotensorInput D K) : X.Hom X where
  αA := 𝟙 _
  αB := 𝟙 _
  αB' := 𝟙 _
  wA := (weakEquivalences M).id_mem _
  wB := (weakEquivalences M).id_mem _
  wB' := (weakEquivalences M).id_mem _
  sq_p := by simp
  sq_f := by simp [tensMap]

/-- Composition of maps of dual inputs. -/
def CotensorInput.Hom.comp {X Y Z : CotensorInput D K} (φ : X.Hom Y) (ψ : Y.Hom Z) :
    X.Hom Z where
  αA := φ.αA ≫ ψ.αA
  αB := φ.αB ≫ ψ.αB
  αB' := φ.αB' ≫ ψ.αB'
  wA := (weakEquivalences M).comp_mem _ _ φ.wA ψ.wA
  wB := (weakEquivalences M).comp_mem _ _ φ.wB ψ.wB
  wB' := (weakEquivalences M).comp_mem _ _ φ.wB' ψ.wB'
  sq_p := by rw [reassoc_of% φ.sq_p, ψ.sq_p, Category.assoc]
  sq_f := by
    rw [reassoc_of% φ.sq_f, ψ.sq_f, tensMap, tensMap, tensMap, D.tensor.map_comp]
    simp

variable (D K)

/-- `P = A ×_{B^K} B'^K`. -/
noncomputable abbrev CotensorInput.P (X : CotensorInput D K) : M :=
  pullback (adj D K X.f) (cotMap D K X.p)

/-- **The completed object** `A' = Q P`. -/
noncomputable abbrev CotensorInput.A' (X : CotensorInput D K) : M :=
  (SimplicialModelFunctionComplex.Q D.factCof).obj X.P

/-- **The trivial fibration** `u : A' ⟶ A`. -/
noncomputable def CotensorInput.u (X : CotensorInput D K) : X.A' ⟶ X.A :=
  SimplicialModelFunctionComplex.q D.factCof X.P ≫ pullback.fst _ _

/-- **The completed parameter map** `g : A' ⊗ K ⟶ B'`, adjoint to `A' ⟶ P ⟶ B'^K`. -/
noncomputable def CotensorInput.g (X : CotensorInput D K) : tens D X.A' K ⟶ X.B' :=
  ((tensorCotensorAdj D K).homEquiv _ _).symm (SimplicialModelFunctionComplex.q D.factCof X.P ≫ pullback.snd _ _)

variable {D K}

lemma CotensorInput.fst_trivFib (X : CotensorInput D K) :
    trivialFibrations M (pullback.fst (adj D K X.f) (cotMap D K X.p)) :=
  (trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _).flip
    (cotensorTrivFib D X.p X.hp K)

lemma adj_comp {A B B₂ : M} (f : tens D A K ⟶ B) (b : B ⟶ B₂) :
    adj D K (f ≫ b) = adj D K f ≫ cotMap D K b :=
  (tensorCotensorAdj D K).homEquiv_naturality_right f b

lemma adj_tens {A₁ A₂ B : M} (a : A₁ ⟶ A₂) (f : tens D A₂ K ⟶ B) :
    adj D K (tensMap D a K ≫ f) = a ≫ adj D K f :=
  (tensorCotensorAdj D K).homEquiv_naturality_left a f

lemma adj_injective {A B : M} : Function.Injective (adj D K (A := A) (B := B)) :=
  ((tensorCotensorAdj D K).homEquiv A B).injective

lemma CotensorInput.adj_g (X : CotensorInput D K) :
    adj D K (X.g D K) = SimplicialModelFunctionComplex.q D.factCof X.P ≫ pullback.snd _ _ :=
  Equiv.apply_symm_apply _ _

lemma adj_naturality {A₁ A₂ B₁ B₂ : M} (a : A₁ ⟶ A₂) (f₁ : tens D A₁ K ⟶ B₁)
    (f₂ : tens D A₂ K ⟶ B₂) (b : B₁ ⟶ B₂) (h : f₁ ≫ b = tensMap D a K ≫ f₂) :
    adj D K f₁ ≫ cotMap D K b = a ≫ adj D K f₂ := by
  have e1 := (tensorCotensorAdj D K).homEquiv_naturality_right f₁ b
  have e2 := (tensorCotensorAdj D K).homEquiv_naturality_left a f₂
  change adj D K (f₁ ≫ b) = _ at e1
  rw [← e1, h]
  exact e2

/-- **The cotensor completion**: `A'` is bifibrant, `u` is a trivial fibration, and
`p g = f (u ⊗ 1)`. -/
theorem cotensorCompletion (X : CotensorInput D K) :
    cfProperty M (X.A' D K) ∧ trivialFibrations M (X.u D K) ∧
      X.g D K ≫ X.p = tensMap D (X.u D K) K ≫ X.f := by
  have hu : trivialFibrations M (X.u D K) :=
    (trivialFibrations M).comp_mem _ _ (SimplicialModelFunctionComplex.q_trivialFibration _ _) X.fst_trivFib
  refine ⟨⟨SimplicialModelFunctionComplex.isCofibrant_Q _ _, ?_⟩, hu, ?_⟩
  · have : IsFibrant X.A := X.hA.2
    have : Fibration (X.u D K) := (mem_trivialFibrations_iff _).1 hu |>.1
    exact isFibrant_of_fibration (X.u D K)
  · apply adj_injective
    rw [adj_comp, adj_tens, X.adj_g, CotensorInput.u, Category.assoc, Category.assoc,
      pullback.condition]

/-- The induced map of pullbacks. -/
noncomputable def CotensorInput.Hom.Pmap {X Y : CotensorInput D K} (φ : X.Hom Y) :
    X.P ⟶ Y.P :=
  pullback.map _ _ _ _ φ.αA (cotMap D K φ.αB') (cotMap D K φ.αB)
    (adj_naturality φ.αA X.f Y.f φ.αB φ.sq_f) (by
      rw [cotMap, cotMap, cotMap, cotMap, ← Functor.map_comp, ← Functor.map_comp, φ.sq_p])

@[reassoc (attr := simp)]
lemma CotensorInput.Hom.Pmap_fst {X Y : CotensorInput D K} (φ : X.Hom Y) :
    φ.Pmap ≫ pullback.fst (adj D K Y.f) (cotMap D K Y.p) =
      pullback.fst (adj D K X.f) (cotMap D K X.p) ≫ φ.αA :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma CotensorInput.Hom.Pmap_snd {X Y : CotensorInput D K} (φ : X.Hom Y) :
    φ.Pmap ≫ pullback.snd (adj D K Y.f) (cotMap D K Y.p) =
      pullback.snd (adj D K X.f) (cotMap D K X.p) ≫ cotMap D K φ.αB' :=
  pullback.lift_snd _ _ _

/-- **The functorial dual completion map** `A'_X ⟶ A'_Y`. -/
noncomputable def cotensorCompletionMap {X Y : CotensorInput D K} (φ : X.Hom Y) :
    X.A' D K ⟶ Y.A' D K :=
  (SimplicialModelFunctionComplex.Q D.factCof).map φ.Pmap

lemma CotensorInput.Hom.Pmap_id (X : CotensorInput D K) :
    (CotensorInput.Hom.id X).Pmap = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [CotensorInput.Hom.Pmap_fst, Category.id_comp]; exact Category.comp_id _
  · rw [CotensorInput.Hom.Pmap_snd, Category.id_comp]
    change _ ≫ (D.cotensor.obj (op K)).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _

lemma CotensorInput.Hom.Pmap_comp {X Y Z : CotensorInput D K} (φ : X.Hom Y) (ψ : Y.Hom Z) :
    (φ.comp ψ).Pmap = φ.Pmap ≫ ψ.Pmap := by
  apply pullback.hom_ext
  · rw [CotensorInput.Hom.Pmap_fst, Category.assoc, CotensorInput.Hom.Pmap_fst,
      CotensorInput.Hom.Pmap_fst_assoc]
    rfl
  · rw [CotensorInput.Hom.Pmap_snd, Category.assoc, CotensorInput.Hom.Pmap_snd,
      CotensorInput.Hom.Pmap_snd_assoc]
    change _ ≫ (D.cotensor.obj (op K)).map (φ.αB' ≫ ψ.αB') = _
    rw [Functor.map_comp]

/-- **Functoriality of the dual completion.** The completion map is weak (marked), compatible
with `u` and `g`, and preserves identities and composition. -/
theorem cotensorCompletionMap_spec {X Y : CotensorInput D K} (φ : X.Hom Y) :
    weakEquivalences M (cotensorCompletionMap φ) ∧
      cotensorCompletionMap φ ≫ Y.u D K = X.u D K ≫ φ.αA ∧
      X.g D K ≫ φ.αB' = tensMap D (cotensorCompletionMap φ) K ≫ Y.g D K := by
  have hP : weakEquivalences M φ.Pmap := by
    have h2 : weakEquivalences M (φ.Pmap ≫ pullback.fst (adj D K Y.f) (cotMap D K Y.p)) := by
      rw [φ.Pmap_fst]; exact (weakEquivalences M).comp_mem _ _ X.fst_trivFib.2 φ.wA
    exact (weakEquivalences M).of_postcomp _ _ Y.fst_trivFib.2 h2
  have hq := SimplicialModelFunctionComplex.q_naturality D.factCof φ.Pmap
  refine ⟨?_, ?_, ?_⟩
  · have h3 : weakEquivalences M ((SimplicialModelFunctionComplex.Q D.factCof).map φ.Pmap ≫ SimplicialModelFunctionComplex.q D.factCof Y.P) := by
      rw [hq]; exact (weakEquivalences M).comp_mem _ _ (SimplicialModelFunctionComplex.q_trivialFibration _ _).2 hP
    exact (weakEquivalences M).of_postcomp _ _ (SimplicialModelFunctionComplex.q_trivialFibration _ _).2 h3
  · simp only [CotensorInput.u, cotensorCompletionMap]
    rw [reassoc_of% hq, φ.Pmap_fst, Category.assoc]
  · apply adj_injective
    rw [adj_comp, adj_tens, X.adj_g, Y.adj_g, cotensorCompletionMap, reassoc_of% hq, φ.Pmap_snd,
      Category.assoc]

theorem cotensorCompletionMap_id (X : CotensorInput D K) :
    cotensorCompletionMap (CotensorInput.Hom.id X) = 𝟙 _ := by
  rw [cotensorCompletionMap, CotensorInput.Hom.Pmap_id, CategoryTheory.Functor.map_id]

theorem cotensorCompletionMap_comp {X Y Z : CotensorInput D K} (φ : X.Hom Y) (ψ : Y.Hom Z) :
    cotensorCompletionMap (φ.comp ψ) = cotensorCompletionMap φ ≫ cotensorCompletionMap ψ := by
  rw [cotensorCompletionMap, CotensorInput.Hom.Pmap_comp, CategoryTheory.Functor.map_comp]; rfl

end Cotensor

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq
