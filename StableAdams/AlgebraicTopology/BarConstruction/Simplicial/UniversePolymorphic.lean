module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe-general bar constructions `𝖡(I, F)`, `𝖻(I, F)`

The bar of `parameterized-roof-and-bar-conventions` (`StrictSequentialSpectrumModel.RoofConv.Bar`) is stated for
`I : Type w`, `Category.{w} I`, `F : I ⥤ SSet.{w}`, so the simplex-index bar `𝖻(Δᵒᵖ, L)` exists
there only for `L : SSet.{0}`. Here the index category is small in `Type` (as `Δᵒᵖ` and
`(Δᵒᵖ)²` are) while the values live in an arbitrary universe: `F : I ⥤ SSet.{u}`, with
`𝖡(I, F)_{n,m} = ∐_{i₀ → ⋯ → i_n} F(i₀)_m` and the same operators. At `u = 0` these are
definitionally the existing constructions (`bar_eq`, `real_eq`, `discrete_eq`).

* `barMap α`, `real_weak`: objectwise weak `α : F ⟶ G` gives a weak map of realizations
  (coproducts of weak maps, `SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap`, then diagonal invariance).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.BarU

variable {I : Type} [SmallCategory I]

/-- The arrow `i₀ ⟶ i_{θ(0)}` of a chain. -/
def head {n n' : ℕ} (σ : ComposableArrows I n) (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    σ.obj 0 ⟶ σ.obj (θ.toOrderHom 0) :=
  σ.map (homOfLE (Fin.zero_le _))

lemma head_id {n : ℕ} (σ : ComposableArrows I n) : head σ (𝟙 (SimplexCategory.mk n)) = 𝟙 _ :=
  σ.map_id _

lemma head_comp {n n' n'' : ℕ} (σ : ComposableArrows I n)
    (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (θ' : SimplexCategory.mk n'' ⟶ SimplexCategory.mk n') :
    head σ (θ' ≫ θ) = head σ θ ≫ head ((SimplexCategory.toCat.map θ).toFunctor ⋙ σ) θ' := by
  unfold head
  change σ.map _ = σ.map _ ≫ σ.map _
  erw [← σ.map_comp]
  rfl

variable (F : I ⥤ SSet.{u})

/-- The column `n` of `𝖡(I, F)`: `m ↦ ∐_{i₀ → ⋯ → i_n} F(i₀)_m`. -/
def col (n : ℕ) : SSet.{u} where
  obj m := Σ σ : ComposableArrows I n, (F.obj (σ.obj 0)).obj m
  map {m m'} φ := TypeCat.ofHom fun x => ⟨x.1, (F.obj (x.1.obj 0)).map φ x.2⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (F.obj (x.1.obj 0)).map (𝟙 m) x.2⟩ :
      Σ σ : ComposableArrows I n, (F.obj (σ.obj 0)).obj m) = x
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply (F.obj (x.1.obj 0)) _ x.2))
  map_comp φ φ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (F.obj (x.1.obj 0)).map (φ ≫ φ') x.2⟩ :
      Σ σ : ComposableArrows I n, (F.obj (σ.obj 0)).obj _) =
        ⟨x.1, (F.obj (x.1.obj 0)).map φ' ((F.obj (x.1.obj 0)).map φ x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply (F.obj (x.1.obj 0)) φ φ' x.2))

/-- The operator of `𝖡(I, F)` along `θ : [n'] → [n]`. -/
def colMap {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) : col F n ⟶ col F n' where
  app m := TypeCat.ofHom fun x =>
    ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1, (F.map (head x.1 θ)).app m x.2⟩
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1,
        (F.map (head x.1 θ)).app m' ((F.obj (x.1.obj 0)).map φ x.2)⟩ :
        Σ σ : ComposableArrows I n', (F.obj (σ.obj 0)).obj m') =
      ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ x.1,
        (F.obj (x.1.obj (θ.toOrderHom 0))).map φ ((F.map (head x.1 θ)).app m x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply (F.map (head x.1 θ)) φ x.2))

/-- **`𝖡(I, F)`**, `𝖡(I, F)_{n,m} = ∐_{i₀ → ⋯ → i_n} F(i₀)_m`. -/
def bar : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := col F n.unop.len
  map θ := colMap F θ.unop
  map_id n := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.map (head x.1 (𝟙 (SimplexCategory.mk n.unop.len)))).app m x.2 = x.2
    rw [head_id]
    erw [F.map_id]
    rfl
  map_comp θ θ' := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.map (head x.1 (θ'.unop ≫ θ.unop))).app m x.2 =
      (F.map (head ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ x.1) θ'.unop)).app m
        ((F.map (head x.1 θ.unop)).app m x.2)
    rw [head_comp]
    erw [F.map_comp]
    rfl

/-- **`𝖻(I, F)`**, the diagonal of `𝖡(I, F)`. -/
def real : SSet.{u} := StableAdams.GammaSpaceHomotopyTheory.diagonal (bar F)

/-- Discrete values: a set-valued diagram as a diagram of constant simplicial sets. -/
def discrete (G : I ⥤ Type u) : I ⥤ SSet.{u} :=
  G ⋙ Functor.const SimplexCategoryᵒᵖ

/-! ### Agreement with the existing equal-universe bar -/

section Compat

variable (F₀ : I ⥤ SSet.{0})

theorem bar_eq : bar F₀ = StrictSequentialSpectrumModel.RoofConv.Bar.bar F₀ := rfl

theorem real_eq : real F₀ = StrictSequentialSpectrumModel.RoofConv.Bar.real F₀ := rfl

theorem discrete_eq (G : I ⥤ Type) : discrete G = StrictSequentialSpectrumModel.RoofConv.Bar.discrete G := rfl

end Compat

/-! ### Functoriality and weak invariance in the coefficients -/

/-- The column map induced by `α : F ⟶ G`. -/
def colNat {F G : I ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) : col F n ⟶ col G n where
  app m := TypeCat.ofHom fun x => ⟨x.1, (α.app (x.1.obj 0)).app m x.2⟩
  naturality m m' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (⟨x.1, (α.app (x.1.obj 0)).app m' ((F.obj (x.1.obj 0)).map φ x.2)⟩ :
        Σ σ : ComposableArrows I n, (G.obj (σ.obj 0)).obj m') =
      ⟨x.1, (G.obj (x.1.obj 0)).map φ ((α.app (x.1.obj 0)).app m x.2)⟩
    exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply (α.app (x.1.obj 0)) φ x.2))

/-- **The bar is functorial in the coefficient diagram.** -/
def barMap {F G : I ⥤ SSet.{u}} (α : F ⟶ G) : bar F ⟶ bar G where
  app n := colNat α n.unop.len
  naturality n n' θ := by
    ext m x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (α.app _).app m ((F.map (head x.1 θ.unop)).app m x.2) =
      (G.map (head x.1 θ.unop)).app m ((α.app (x.1.obj 0)).app m x.2)
    exact congrArg (fun φ : F.obj (x.1.obj 0) ⟶ G.obj _ => (φ.app m) x.2)
      (α.naturality (head x.1 θ.unop))

/-- The inclusion of the summand `σ`. -/
def colι {n : ℕ} (σ : ComposableArrows I n) : F.obj (σ.obj 0) ⟶ col F n where
  app _ := TypeCat.ofHom fun x => ⟨σ, x⟩
  naturality _ _ _ := rfl

/-- `col F n` is the coproduct `∐_σ F(σ₀)`. -/
def colIsColimit (n : ℕ) :
    IsColimit (Cofan.mk (col F n) (fun σ : ComposableArrows I n => colι F σ)) :=
  Cofan.IsColimit.mk _
    (fun s =>
      { app := fun m => TypeCat.ofHom fun x => (s.inj x.1).app m x.2
        naturality := fun m m' φ => by
          refine ConcreteCategory.hom_ext _ _ fun x => ?_
          exact NatTrans.naturality_apply (s.inj x.1) φ x.2 })
    (fun s σ => rfl)
    (fun s m hm => by
      ext k x
      exact congrArg (fun φ => φ.app k x.2) (hm x.1))

attribute [local instance] KanQuillen.modelCategory

instance : HasColimitsOfSize.{0, 0} SSet.{u} := hasColimitsOfSizeShrink.{0, 0, u, u} _

instance : HasLimitsOfSize.{0, 0} SSet.{u} := hasLimitsOfSizeShrink.{0, 0, u, u} _

/-- The column map is a coproduct of the components of `α`, hence weak. -/
theorem colNat_weak {F G : I ⥤ SSet.{u}} (α : F ⟶ G)
    (hα : ∀ i, SSetW.IsWeakEquivalence (α.app i)) (n : ℕ) :
    SSetW.IsWeakEquivalence (colNat α n) := by
  have hs := SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap.{0, u}
    (fun σ : ComposableArrows I n => α.app (σ.obj 0)) (fun σ => hα _)
  let eF := (colIsColimit F n).coconePointUniqueUpToIso (colimit.isColimit _)
  let eG := (colIsColimit G n).coconePointUniqueUpToIso (colimit.isColimit _)
  have hsq : colNat α n ≫ eG.hom =
      eF.hom ≫ Limits.Sigma.map (fun σ : ComposableArrows I n => α.app (σ.obj 0)) := by
    apply (colIsColimit F n).hom_ext
    intro j
    rcases j with ⟨σ⟩
    have h1 := (colIsColimit F n).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨σ⟩
    have h2 := (colIsColimit G n).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) ⟨σ⟩
    have h1' : colι F σ ≫ eF.hom = Sigma.ι (fun σ : ComposableArrows I n => F.obj (σ.obj 0)) σ :=
      h1
    have h2' : colι G σ ≫ eG.hom = Sigma.ι (fun σ : ComposableArrows I n => G.obj (σ.obj 0)) σ :=
      h2
    have h3 : colι F σ ≫ colNat α n = α.app (σ.obj 0) ≫ colι G σ := rfl
    change colι F σ ≫ colNat α n ≫ eG.hom = colι F σ ≫ eF.hom ≫ _
    rw [reassoc_of% h3, h2', reassoc_of% h1', Sigma.ι_map]
  rw [← KanQuillen.weakEquivalence_iff] at hs ⊢
  have : WeakEquivalence (colNat α n ≫ eG.hom) := by rw [hsq]; infer_instance
  exact weakEquivalence_of_postcomp _ eG.hom

/-- **Objectwise weak invariance of the bar.** -/
theorem real_weak {F G : I ⥤ SSet.{u}} (α : F ⟶ G)
    (hα : ∀ i, SSetW.IsWeakEquivalence (α.app i)) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (barMap α)) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ fun n => colNat_weak α hα n.unop.len

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.BarU
